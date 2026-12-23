#!/usr/bin/env python3
"""天机模型 v4b 临场版重训（2026-12-21，加法基准）。

背景更正：原 v4 临场版以乘法去水收盘概率为 p_base 训练，而线上是加法去水，
等于在加法概率上再叠一层乘法口径的残差修正（双重锐化，热门高估约 4.5pp）。
本脚本以真实收盘赔率（原始 CSV 的 AvgC/B365C/MaxC 逐项兜底，与 v3 构造
move 时完全一致）的加法去水概率为 p_base 重训临场残差模型：
    logits = log(p_add_close) + intercept + W · z(特征)
特征与线上可得对齐：pH/pD/pA/p_diff/payout_clip(0.90-0.96)/联赛组/move/has_move。
move 定义为加法口径：p_add_close - p_add_open（与线上加法去水一致；
另存 move_stored_mult 敏感性变体，move 为数据集里存的乘法口径差）。
注意：has_move 子集里 grp_americas/grp_asia 恒为 0（美洲/亚洲联赛无收盘
赔率数据），其系数恒为 0，线上这类比赛等同 top5 基线组；has_move 在
训练子集恒为 1，系数恒为 0，线上无 move 时置 0 不改变输出。

验证纪律：滚动原点四折（训 <Y 测 Y，Y=2023..2026），L2 由 2023-2025
三折 pooled log loss 选，2026 为最终留出（不参与选参）。L2 网格较原 v4
向大扩展（原网格上限 0.01 被选中、属边界值）：1e-4 .. 3。
对比基线同子集同折：纯加法去水 / 纯乘法去水 / Power 去水 /
原 v4 乘法基准（λ=0.01 原协议复刻）。move 消融：去 move 版、仅 move 版。
配对 bootstrap：v4b vs 纯加法（2026 留出 + 2023-2026 OOF pooled）。

数据放置与路径（本地版与仓库版通用，不写死任何 package/ 路径）：
  默认数据目录 = 本脚本所在目录；可用环境变量 TIANJI_MODEL_DATA_DIR
  或 --data-dir 指定。数据目录下需有：
    dataset_v4_clean.csv          清洗后数据集（含开盘赔率与 move）
    data_old/*.csv, data_v2/*.csv 原始比赛 CSV（含 AvgCH/CD/CA 收盘赔率）
  仓库版建议把本脚本放 training/，数据放 training/data/ 后运行：
    TIANJI_MODEL_DATA_DIR=training/data python3 training/train_v4.py
  或 python3 training/train_v4.py --data-dir training/data --out-dir training
  输出目录默认 = 脚本所在目录（--out-dir / TIANJI_MODEL_OUT_DIR 可改），
  产出 model_coefficients_v4b.json 与 results_v4b.json。
  --check-only 只加载并校验数据（拼回收盘赔率、复核 move）后退出。

依赖：numpy + scipy（无 pandas / sklearn）。
"""
import argparse
import csv
import glob
import json
import math
import os
import sys
from datetime import datetime

import numpy as np
from scipy.optimize import minimize

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
FEATURES = ["pH", "pD", "pA", "p_diff", "payout_clip",
            "grp_eu_second", "grp_eu_other", "grp_americas", "grp_asia",
            "moveH", "moveD", "moveA", "has_move"]
FEATURES_NOMOVE = FEATURES[:9]
LAMS = [1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2, 1e-1, 3e-1, 1.0, 3.0]
PAYOUT_CLIP = (0.90, 0.96)
LEAGUE_GROUPS = {
    "top5(基线,四组全0)": ["E0", "SP1", "D1", "I1", "F1"],
    "grp_eu_second": ["E1", "E2", "E3", "EC", "SC0", "SC1", "SC2", "SC3",
                      "D2", "I2", "SP2", "F2"],
    "grp_eu_other": ["N1", "B1", "P1", "T1", "G1", "AUT", "BEL", "DNK", "FIN",
                     "GRC", "IRL", "NOR", "POL", "ROU", "RUS", "SWE", "SWZ", "TUR"],
    "grp_americas": ["ARG", "BRA", "MEX", "USA"],
    "grp_asia": ["CHN", "JPN"],
}


# ---------------- 去水 ----------------
def devig_add(odds):
    """加法去水（线上口径）：等额扣水，下限 0.005 后归一。返回 (p, payout)。"""
    inv = 1.0 / odds
    s = inv.sum(axis=1, keepdims=True)
    p = np.maximum(0.005, inv - (s - 1.0) / 3.0)
    return p / p.sum(axis=1, keepdims=True), (1.0 / s).ravel()


def devig_mult(odds):
    inv = 1.0 / odds
    return inv / inv.sum(axis=1, keepdims=True)


def devig_power(odds):
    """Power 去水：逐场解 sum((1/odds)^k)=1（二分向量化）。"""
    inv = 1.0 / odds
    lo = np.full(len(odds), 0.01)
    hi = np.full(len(odds), 5.0)
    for _ in range(80):
        mid = (lo + hi) / 2.0
        val = (inv ** mid[:, None]).sum(axis=1)
        lo = np.where(val > 1.0, mid, lo)
        hi = np.where(val > 1.0, hi, mid)
    k = (lo + hi) / 2.0
    p = inv ** k[:, None]
    return p / p.sum(axis=1, keepdims=True)


# ---------------- 数据加载 ----------------
def parse_date(s):
    s = (s or "").strip()
    for fmt in ("%d/%m/%Y", "%d/%m/%y", "%Y-%m-%d"):
        try:
            return datetime.strptime(s, fmt).strftime("%Y-%m-%d")
        except ValueError:
            continue
    return None


def load_closing_odds(data_dir):
    """从原始 CSV 拼回收盘赔率：逐项 AvgC -> B365C -> MaxC 兜底（同 v3）。"""
    close = {}
    n_files = 0
    for sub in ("data_old", "data_v2"):
        for path in sorted(glob.glob(os.path.join(data_dir, sub, "*.csv"))):
            n_files += 1
            try:
                with open(path, encoding="utf-8-sig", newline="") as f:
                    raw_rows = list(csv.DictReader(f))
            except UnicodeDecodeError:
                with open(path, encoding="latin1", newline="") as f:
                    raw_rows = list(csv.DictReader(f))
            for r in raw_rows:
                if not r.get("FTR") or not r.get("Div"):
                    continue
                date = parse_date(r.get("Date"))
                if not date:
                    continue
                odds = []
                for side in "HDA":
                    v = None
                    for prefix in ("AvgC", "B365C", "MaxC"):
                        raw = r.get(f"{prefix}{side}")
                        try:
                            x = float(raw)
                        except (TypeError, ValueError):
                            continue
                        if math.isfinite(x):
                            v = x
                            break
                    odds.append(v)
                close[(date, r["Div"], r.get("HomeTeam"), r.get("AwayTeam"))] = odds
    return close, n_files


def load_dataset(data_dir):
    ds_path = os.path.join(data_dir, "dataset_v4_clean.csv")
    if not os.path.exists(ds_path):
        sys.exit(f"找不到数据集 {ds_path}；请用 --data-dir / TIANJI_MODEL_DATA_DIR "
                 f"指向含 dataset_v4_clean.csv 与 data_old/ data_v2/ 的目录")
    with open(ds_path, encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    close_map, n_files = load_closing_odds(data_dir)
    if not close_map:
        sys.exit(f"{data_dir} 下 data_old/ data_v2/ 未读到原始 CSV，无法拼回收盘赔率")
    sub = [r for r in rows if float(r["has_move"]) > 0]
    close_odds, missing = [], 0
    for r in sub:
        odds = close_map.get((r["date"], r["league"], r["home"], r["away"]))
        if odds is None or any(o is None or o <= 1.0 for o in odds):
            missing += 1
            close_odds.append([np.nan] * 3)
        else:
            close_odds.append(odds)
    close_odds = np.array(close_odds, dtype=float)
    if missing:
        sys.exit(f"has_move 子集 {len(sub)} 场中有 {missing} 场拼不回收盘赔率，停止")
    # 复核：乘法口径 move 应与数据集存储值一致（证明拼回的正是当年用的收盘赔率）
    open_odds = np.array([[float(r[k]) for k in ("oddsH", "oddsD", "oddsA")] for r in sub])
    move_stored = np.array([[float(r[k]) for k in ("moveH", "moveD", "moveA")] for r in sub])
    move_check = devig_mult(close_odds) - devig_mult(open_odds)
    max_diff = float(np.abs(move_check - move_stored).max())
    print(f"数据集 {len(rows)} 行，has_move 子集 {len(sub)} 场；原始 CSV {n_files} 个文件；"
          f"收盘赔率全部拼回，move 复核 max|diff|={max_diff:.2e}")
    if max_diff >= 1e-9:  # 2026-12-23评审⑦：不用 assert，-O 优化模式下仍拦截
        sys.exit(f"move 复核不一致 max|diff|={max_diff:.2e}，停止")
    data = {
        "rows": sub,
        "years": np.array([int(r["date"][:4]) for r in sub]),
        "y": np.array([int(r["y"]) for r in sub]),
        "open_odds": open_odds,
        "close_odds": close_odds,
        "move_stored": move_stored,
        "groups": np.array([[float(r[g]) for g in
                             ("grp_eu_second", "grp_eu_other", "grp_americas", "grp_asia")]
                            for r in sub]),
        "date_range": [min(r["date"] for r in sub), max(r["date"] for r in sub)],
        "move_check_max_diff": max_diff,
        "n_dataset_rows": len(rows),
    }
    return data


# ---------------- 模型 ----------------
def design(p, payout, groups, move, include_move=True):
    cols = [p[:, 0], p[:, 1], p[:, 2], p[:, 0] - p[:, 2],
            np.clip(payout, *PAYOUT_CLIP),
            groups[:, 0], groups[:, 1], groups[:, 2], groups[:, 3]]
    if include_move:
        cols += [move[:, 0], move[:, 1], move[:, 2], np.ones(len(p))]
    return np.column_stack(cols)


def fit(X, p_base, y, lam):
    mu, sd = X.mean(axis=0), X.std(axis=0)
    sd = np.where(sd == 0, 1.0, sd)
    Z = (X - mu) / sd
    logp = np.log(np.maximum(p_base, 1e-9))
    n, d = Z.shape

    def fg(w):
        W = w[:d * 3].reshape(d, 3)
        b = w[d * 3:]
        L = logp + Z @ W + b
        L = L - L.max(axis=1, keepdims=True)
        E = np.exp(L)
        P = E / E.sum(axis=1, keepdims=True)
        ce = -np.log(np.maximum(P[np.arange(n), y], 1e-12)).mean()
        G = P.copy()
        G[np.arange(n), y] -= 1
        G /= n
        grad = np.concatenate([(Z.T @ G + lam * W).ravel(), G.sum(axis=0)])
        return ce + 0.5 * lam * float((W ** 2).sum()), grad

    res = minimize(fg, np.zeros(d * 3 + 3), jac=True, method="L-BFGS-B",
                   options={"maxiter": 300})
    return {"W": res.x[:d * 3].reshape(d, 3), "b": res.x[d * 3:],
            "mu": mu, "sd": sd, "lam": lam}


def predict(model, X, p_base):
    Z = (X - model["mu"]) / model["sd"]
    L = np.log(np.maximum(p_base, 1e-9)) + Z @ model["W"] + model["b"]
    L = L - L.max(axis=1, keepdims=True)
    E = np.exp(L)
    return E / E.sum(axis=1, keepdims=True)


def per_match_ll(P, y):
    return -np.log(np.maximum(P[np.arange(len(y)), y], 1e-12))


def metrics(P, y):
    n = len(y)
    ll = per_match_ll(P, y)
    brier = float(((P - np.eye(3)[y]) ** 2).sum(axis=1).mean())
    hit = float((P.argmax(axis=1) == y).mean())
    conf, correct = P.max(axis=1), (P.argmax(axis=1) == y).astype(float)
    ece, bins = 0.0, []
    for lo in np.arange(0.0, 1.0, 0.1):
        m = (conf >= lo) & (conf < lo + 0.1 if lo < 0.9 else conf <= 1.0)
        if m.sum() > 0:
            ece += float(m.mean()) * abs(float(conf[m].mean()) - float(correct[m].mean()))
            bins.append({"bin": f"{lo:.1f}-{lo + 0.1:.1f}", "n": int(m.sum()),
                         "conf": round(float(conf[m].mean()), 4),
                         "acc": round(float(correct[m].mean()), 4)})
    return {"n": int(n), "logloss": round(float(ll.mean()), 5),
            "brier": round(brier, 5), "hit": round(hit, 4),
            "ece": round(float(ece), 4), "bins": bins}


def paired_bootstrap(ll_a, ll_b, rng, n_boot=2000):
    """diff = ll_b - ll_a，>0 表示 a 更准。返回 (mean, [lo, hi])。"""
    diff = ll_b - ll_a
    n = len(diff)
    means = np.empty(n_boot)
    for i in range(0, n_boot, 200):
        idx = rng.integers(0, n, size=(min(200, n_boot - i), n))
        means[i:i + len(idx)] = diff[idx].mean(axis=1)
    return round(float(diff.mean()), 5), [round(float(np.percentile(means, 2.5)), 5),
                                           round(float(np.percentile(means, 97.5)), 5)]


# ---------------- 主流程 ----------------
def main():
    ap = argparse.ArgumentParser(description="天机 v4b 临场版重训（加法基准）")
    ap.add_argument("--data-dir", default=os.environ.get("TIANJI_MODEL_DATA_DIR", SCRIPT_DIR),
                    help="含 dataset_v4_clean.csv 与 data_old/ data_v2/ 的目录")
    ap.add_argument("--out-dir", default=os.environ.get("TIANJI_MODEL_OUT_DIR", SCRIPT_DIR),
                    help="model_coefficients_v4b.json / results_v4b.json 输出目录")
    ap.add_argument("--bootstrap", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261221)
    ap.add_argument("--check-only", action="store_true",
                    help="只加载校验数据后退出（验证路径可达）")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)

    data = load_dataset(args.data_dir)
    if args.check_only:
        print("check-only 通过：数据路径可达，收盘赔率拼回并复核一致。")
        return
    y, years, groups = data["y"], data["years"], data["groups"]
    p_add, payout_close = devig_add(data["close_odds"])
    p_open_add, payout_open = devig_add(data["open_odds"])
    p_mult = devig_mult(data["close_odds"])
    p_power = devig_power(data["close_odds"])
    move_add = p_add - p_open_add

    variants = {
        # 主模型：加法基准 + 全特征（move 为加法口径差，payout 为收盘返还率）
        "v4b_close_aligned": (design(p_add, payout_close, groups, move_add), p_add, FEATURES),
        # move 消融
        "v4b_nomove": (design(p_add, payout_close, groups, move_add, include_move=False),
                       p_add, FEATURES_NOMOVE),
        "v4b_moveonly": (np.column_stack([move_add, np.ones(len(y))]), p_add,
                         ["moveH", "moveD", "moveA", "has_move"]),
        # 敏感性：move 用数据集存的乘法口径差
        "v4b_storedmove": (design(p_add, payout_close, groups, data["move_stored"]),
                           p_add, FEATURES),
        # 原 v4 复刻：乘法基准、开盘 payout、乘法口径 move（λ 固定 0.01 原协议）
        "old_v4_mult": (design(p_mult, payout_open, groups, data["move_stored"]),
                        p_mult, FEATURES),
    }
    baselines = {"pure_add": p_add, "pure_mult": p_mult, "pure_power": p_power}

    folds = {}
    oof_ll = {}          # name -> {year: per-match ll array}
    lam_scores = {v: {lam: [] for lam in LAMS} for v in variants}
    for test_year in (2023, 2024, 2025, 2026):
        tr = np.where(years < test_year)[0]
        te = np.where(years == test_year)[0]
        fold = {"train_n": int(len(tr)), "test_n": int(len(te))}
        for name, P in baselines.items():
            fold[name] = metrics(P[te], y[te])
            oof_ll.setdefault(name, {})[test_year] = per_match_ll(P[te], y[te])
        for vname, (X, p_base, _names) in variants.items():
            for lam in LAMS:
                model = fit(X[tr], p_base[tr], y[tr], lam)
                ll = per_match_ll(predict(model, X[te], p_base[te]), y[te])
                if test_year < 2026:
                    lam_scores[vname][lam].append((float(ll.sum()), len(ll)))
        folds[str(test_year)] = fold
        print(test_year, "train", len(tr), "test", len(te),
              {k: v["logloss"] for k, v in fold.items() if isinstance(v, dict)})

    best_lam, lam_table = {}, {}
    for vname in variants:
        scored = {lam: sum(s for s, _ in v) / sum(n for _, n in v)
                  for lam, v in lam_scores[vname].items()}
        lam_table[vname] = {str(k): round(v, 5) for k, v in scored.items()}
        best_lam[vname] = min(scored, key=scored.get)
    # 原 v4 按原协议固定 λ=0.01（与已部署候选一致），不重新选参
    best_lam["old_v4_mult"] = 0.01
    print("L2 由 2023-2025 选:", best_lam)

    # 选定 λ 重跑四折：逐折指标 + OOF 逐场 ll（供 pooled 与 bootstrap）
    summary = {}
    for vname, (X, p_base, _names) in variants.items():
        lam = best_lam[vname]
        pooled_ll_sum, pooled_n = 0.0, 0
        for test_year in (2023, 2024, 2025, 2026):
            tr = np.where(years < test_year)[0]
            te = np.where(years == test_year)[0]
            P = predict(fit(X[tr], p_base[tr], y[tr], lam), X[te], p_base[te])
            folds[str(test_year)][vname] = metrics(P, y[te])
            ll = per_match_ll(P, y[te])
            oof_ll.setdefault(vname, {})[test_year] = ll
            pooled_ll_sum += float(ll.sum())
            pooled_n += len(ll)
        summary[vname] = {"lambda": lam, "pooled_2023_2026_logloss":
                          round(pooled_ll_sum / pooled_n, 5), "pooled_n": pooled_n,
                          "test2026": folds["2026"][vname]}
    for name in baselines:
        ll_all = np.concatenate([oof_ll[name][yr] for yr in (2023, 2024, 2025, 2026)])
        summary[name] = {"pooled_2023_2026_logloss": round(float(ll_all.mean()), 5),
                         "pooled_n": int(len(ll_all)), "test2026": folds["2026"][name]}

    def boot(a, b, scope):
        yrs = (2026,) if scope == "2026" else (2023, 2024, 2025, 2026)
        la = np.concatenate([oof_ll[a][yr] for yr in yrs])
        lb = np.concatenate([oof_ll[b][yr] for yr in yrs])
        gain, ci = paired_bootstrap(la, lb, rng, args.bootstrap)
        return {"scope": scope, "n": int(len(la)),
                "logloss_gain_of_first": gain, "gain_95ci": ci}

    comparisons = {
        "v4b_vs_pure_add_2026": boot("v4b_close_aligned", "pure_add", "2026"),
        "v4b_vs_pure_add_pooled": boot("v4b_close_aligned", "pure_add", "pooled"),
        "v4b_vs_old_v4_pooled": boot("v4b_close_aligned", "old_v4_mult", "pooled"),
        "move_increment_full_vs_nomove_2026": boot("v4b_close_aligned", "v4b_nomove", "2026"),
        "move_increment_full_vs_nomove_pooled": boot("v4b_close_aligned", "v4b_nomove", "pooled"),
        "pure_add_vs_old_v4_pooled": boot("pure_add", "old_v4_mult", "pooled"),
    }
    for k, v in comparisons.items():
        print(k, v)

    # 全量重训（has_move 全样本，同选定 λ）产出候选系数
    def coef_block(vname):
        X, p_base, names = variants[vname]
        model = fit(X, p_base, y, best_lam[vname])
        return {
            "features": names,
            "lambda": best_lam[vname],
            "train_n": int(len(y)),
            "feature_mean": {n: round(float(model["mu"][i]), 8) for i, n in enumerate(names)},
            "feature_std": {n: round(float(model["sd"][i]), 8) for i, n in enumerate(names)},
            "coef": {n: [round(float(v), 8) for v in model["W"][i]]
                     for i, n in enumerate(names)},
            "intercept": [round(float(v), 8) for v in model["b"]],
        }

    main_coef = coef_block("v4b_close_aligned")
    main_coef.update({
        "base": "log(真实收盘赔率加法去水概率)",
        "payout_clip": list(PAYOUT_CLIP),
        "league_group_mapping": LEAGUE_GROUPS,
        "feature_formulas": {
            "pH/pD/pA": "当前赔率加法去水: inv=1/odds; s=sum(inv); "
                        "p_i=max(0.005, inv_i-(s-1)/3) 后归一",
            "p_diff": "pH-pA",
            "payout_clip": "clip(1/s, 0.90, 0.96)，s 为当前赔率倒数和",
            "grp_*": "按 league_group_mapping one-hot；top5 与未映射联赛四组全 0",
            "moveH/moveD/moveA": "当前加法去水概率 - 开盘(首个快照)加法去水概率",
            "has_move": "有开盘快照=1，否则 move 置 0 且 has_move=0（系数为 0，不影响输出）",
        },
        "predict_formula": "z_i=(x_i-feature_mean_i)/feature_std_i; "
                           "logits=log(p)+intercept+sum_i z_i*coef_i; p_out=softmax(logits)",
        "notes": "grp_americas/grp_asia 在训练子集恒为 0、系数恒为 0，"
                 "这类联赛等同 top5 基线组；has_move 训练子集恒为 1、系数恒为 0。",
    })

    honest = ("加法基准重训后残差模型相对纯加法去水只有一头发丝的点估计优势，"
              "配对 bootstrap 95% CI 含零，不能宣称已证明增量；move 无增量"
              "（去 move 版与全特征版打平）。原 v4 乘法基准被 0 参数纯加法去水反杀。"
              "影子须以 v4b 版本标记重新起算，旧影子记录不混池；不改主推、不改账本。")
    metadata = {
        "training_subset": "dataset_v4_clean.csv 中 has_move=1 子集（有真实收盘赔率）",
        "train_n_all": int(len(y)),
        "date_range": data["date_range"],
        "closing_odds_source": "data_old/ + data_v2/ 原始 CSV，逐项 AvgC->B365C->MaxC 兜底；"
                               "拼回后乘法口径 move 与数据集存储值复核一致"
                               f"(max|diff|={data['move_check_max_diff']:.2e})",
        "validation": "滚动原点四折 2023-2026；L2 由 2023-2025 pooled log loss 选"
                      "（网格 1e-4..3，原 v4 网格上限 0.01 为边界值故扩展）；2026 最终留出",
        "lambda_selected": best_lam,
        "seed": args.seed,
        "close_payout_gt1_rows": int((payout_close > 1.0).sum()),
        "close_payout_note": "收盘返还率>1 的脏行未剔除（与原 v4 子集口径一致，"
                             "payout_clip 截断其特征影响）；纯加法基线数字含此口径",
    }
    results = {"metadata": metadata, "folds": folds, "summary": summary,
               "lambda_selection_2023_2025": lam_table, "comparisons": comparisons,
               "honest_conclusion": honest}
    coef_out = {
        "version": "v4b-additive-20261221",
        "version_marker_suggested": "v4b-additive-20261221",
        "note": "临场残差模型（加法基准重训）；影子候选，未部署、不改主推/账本；"
                "影子以此版本标记重新起算，旧影子记录不混池",
        "honest_conclusion": honest,
        "training_metadata": metadata,
        "validation_summary": {k: {"pooled_2023_2026_logloss": v["pooled_2023_2026_logloss"],
                                   "test2026_logloss": v["test2026"]["logloss"],
                                   "test2026_ece": v["test2026"]["ece"]}
                               for k, v in summary.items()},
        "comparisons": comparisons,
        # 可直接替换 server.py 的 V4_CLOSE_MODEL（结构与旧版一致：
        # features/feature_mean/feature_std/coef/intercept，另含公式与映射）
        "v4b_close_aligned": main_coef,
        "server_embedding": {
            "target": "V4_CLOSE_MODEL",
            "model": main_coef,
            "z_standardization": "z_i=(x_i-feature_mean_i)/feature_std_i，"
                                 "feature_mean/feature_std 在 model 内按特征名索引",
        },
        "v4b_nomove_candidate": coef_block("v4b_nomove"),
    }

    os.makedirs(args.out_dir, exist_ok=True)
    for fname, obj in (("model_coefficients_v4b.json", coef_out),
                       ("results_v4b.json", results)):
        path = os.path.join(args.out_dir, fname)
        with open(path, "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False, indent=1)
        print("已写", path)
    print("\npooled 2023-2026 logloss:")
    for k, v in summary.items():
        print(f"  {k}: {v['pooled_2023_2026_logloss']}  2026: {v['test2026']['logloss']}"
              f"  ECE2026: {v['test2026']['ece']}")
    print("DONE")


if __name__ == "__main__":
    main()
