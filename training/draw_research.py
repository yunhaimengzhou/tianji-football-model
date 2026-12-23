#!/usr/bin/env python3
"""天机足球平局专项离线研究（只研究，不部署、不改面板）。

问题：面板主推=加法去水最高概率方向，平局几乎永不排第一。
本脚本在时间留出集上比较四种平局概率来源，全部只用赛前可得信息：
  1. 基准        pD（竞彩SP口径的加法去水概率，数据集 odds 为历史赔率）
  2. Platt重校准  logit(p_draw)=a+b*logit(pD)（只修校准，不加信息）
  3. 平局二分类   logistic回归，特征见 FEATURES（赛前可得）
  4. 泊松/DC     lambda_h/lambda_a 比分矩阵，rho=0 为独立泊松，
                 Dixon-Coles 低比分修正 rho 在训练段网格搜索

数据口径（已核实）：
  - y 编码 OUTCOME={"H":0,"D":1,"A":2}（train_v1.py），即 0=主胜 1=平 2=客胜。
  - pH/pD/pA 为加法去水：p_i ∝ max(0.005, 1/odds_i - (sum(1/odds)-1)/3)
    （clean_dataset_v4.py，与线上 devig 同口径）。
  - lambda_h/lambda_a 不是真实赛前 xG：由双方近10场进球/失球均值向1.35收缩后
    lh=1.45*(h_att/1.35)*(a_def/1.35)、la=1.15*(a_att/1.35)*(h_def/1.35) 构造
    （train_v3.py），不含赔率信息。DC 结果只能说明"这套 lambda + DC 修正"
    的水平，不能外推为真实 xG 版 DC 的水平。
  - pClose* 约55%为空，本研究不用。

切分：时间留出，训练 date<2025-01-01，测试 date>=2025-01-01（约最后19%）。
不确定性：按比赛日聚类 bootstrap（重抽测试集日期，2000次，种子固定），
报告 Brier/logloss 增益（基准-模型，正=模型更好）的95%CI。

依赖：numpy（无 sklearn，logistic 用 IRLS/Newton 自实现）。
用法：python3 draw_research.py [--data dataset_v4_clean.csv] [--out draw_research_results.json]
"""
import argparse, csv, json, math, os
import numpy as np

TEST_START = "2025-01-01"
RHO_GRID = np.round(np.arange(-0.20, 0.1001, 0.01), 2)
MAX_GOALS = 10            # 比分矩阵 0..10，尾部概率归一化吸收
BOOT_REPS = 2000
SEED = 20261223
EPS = 1e-12
BIG5 = {"E0", "SP1", "I1", "D1", "F1"}   # 英超/西甲/意甲/德甲/法甲

FEATURES = ["pD", "pH_minus_pA", "abs_pH_minus_pA", "payout",
            "lambda_sum", "abs_lambda_diff", "poisD"]


def load(path):
    rows = list(csv.DictReader(open(path, encoding="utf-8")))
    g = lambda k: np.array([float(r[k]) for r in rows])
    d = {
        "date": np.array([r["date"] for r in rows]),
        "league": np.array([r["league"] for r in rows]),
        "y": np.array([int(float(r["y"])) for r in rows]),
        "pH": g("pH"), "pD": g("pD"), "pA": g("pA"),
        "payout": g("payout"), "poisD": g("poisD"),
        "lh": g("lambda_h"), "la": g("lambda_a"),
    }
    d["is_draw"] = (d["y"] == 1).astype(float)
    return d


def feature_matrix(d, idx):
    pH, pD, pA = d["pH"][idx], d["pD"][idx], d["pA"][idx]
    lh, la = d["lh"][idx], d["la"][idx]
    return np.column_stack([
        pD, pH - pA, np.abs(pH - pA), d["payout"][idx],
        lh + la, np.abs(lh - la), d["poisD"][idx],
    ])


def sigmoid(z):
    return 1.0 / (1.0 + np.exp(-np.clip(z, -35, 35)))


def fit_logistic(X, y, ridge=1.0, iters=50):
    """IRLS/Newton，特征标准化（用训练段均值/标准差），截距不惩罚。"""
    mu, sd = X.mean(0), X.std(0)
    sd[sd == 0] = 1.0
    Z = np.column_stack([np.ones(len(X)), (X - mu) / sd])
    beta = np.zeros(Z.shape[1])
    pen = np.diag([0.0] + [ridge] * (Z.shape[1] - 1))
    for _ in range(iters):
        p = sigmoid(Z @ beta)
        w = np.maximum(p * (1 - p), 1e-9)
        grad = Z.T @ (y - p) - pen @ beta
        hess = (Z * w[:, None]).T @ Z + pen
        step = np.linalg.solve(hess, grad)
        beta += step
        if np.max(np.abs(step)) < 1e-10:
            break
    return beta, mu, sd


def predict_logistic(model, X):
    beta, mu, sd = model
    Z = np.column_stack([np.ones(len(X)), (X - mu) / sd])
    return sigmoid(Z @ beta)


def poisson_probs(lh, la, rho):
    """比分矩阵 -> [P主, P平, P客]，含 Dixon-Coles tau 修正（rho=0 即独立泊松）。"""
    k = np.arange(MAX_GOALS + 1)
    log_fact = np.array([math.lgamma(i + 1) for i in k])
    ph = np.exp(-lh[:, None] + k[None, :] * np.log(lh)[:, None] - log_fact[None, :])
    pa = np.exp(-la[:, None] + k[None, :] * np.log(la)[:, None] - log_fact[None, :])
    joint = ph[:, :, None] * pa[:, None, :]          # [n, 主进球, 客进球]
    if rho != 0.0:
        tau = np.ones_like(joint[:, :2, :2])
        tau[:, 0, 0] = 1.0 - lh * la * rho
        tau[:, 0, 1] = 1.0 + lh * rho
        tau[:, 1, 0] = 1.0 + la * rho
        tau[:, 1, 1] = 1.0 - rho
        joint[:, :2, :2] *= np.maximum(tau, 0.0)     # rho>0 且 lambda 大时防负
    joint = joint / joint.sum(axis=(1, 2), keepdims=True)
    p_home = np.tril(joint, -1).sum(axis=(1, 2))
    p_draw = np.trace(joint, axis1=1, axis2=2)
    p_away = np.triu(joint, 1).sum(axis=(1, 2))
    return np.column_stack([p_home, p_draw, p_away])


def draw_brier(p, is_draw):
    return float(np.mean((p - is_draw) ** 2))


def draw_logloss(p, is_draw):
    p = np.clip(p, EPS, 1 - EPS)
    return float(-np.mean(is_draw * np.log(p) + (1 - is_draw) * np.log(1 - p)))


def overall_logloss(P, y):
    return float(-np.mean(np.log(np.maximum(P[np.arange(len(y)), y], EPS))))


def overall_brier(P, y):
    onehot = np.zeros_like(P); onehot[np.arange(len(y)), y] = 1.0
    return float(np.mean(np.sum((P - onehot) ** 2, axis=1)))


def auc(p, is_draw):
    order = np.argsort(p, kind="mergesort")
    ranks = np.empty(len(p), float)
    ranks[order] = np.arange(1, len(p) + 1)
    # 并列取平均秩
    sp = p[order]
    i = 0
    sorted_ranks = ranks[order]
    while i < len(sp):
        j = i
        while j + 1 < len(sp) and sp[j + 1] == sp[i]:
            j += 1
        if j > i:
            sorted_ranks[i:j + 1] = sorted_ranks[i:j + 1].mean()
        i = j + 1
    ranks[order] = sorted_ranks
    n1 = is_draw.sum(); n0 = len(p) - n1
    return float((ranks[is_draw == 1].sum() - n1 * (n1 + 1) / 2) / (n1 * n0))


def calibration_bins(p, is_draw):
    edges = [(0.0, 0.20, "<20%"), (0.20, 0.24, "20-24%"), (0.24, 0.28, "24-28%"),
             (0.28, 0.30, "28-30%"), (0.30, 1.01, ">=30%")]
    out = []
    for lo, hi, label in edges:
        m = (p >= lo) & (p < hi)
        out.append({"bin": label, "n": int(m.sum()),
                    "mean_pred": float(p[m].mean()) if m.sum() else None,
                    "actual": float(is_draw[m].mean()) if m.sum() else None})
    return out


def bootstrap_by_date(dates, diff_per_match, rng):
    """按比赛日聚类 bootstrap：diff=基准损失-模型损失，正=模型更好。"""
    uniq, inv = np.unique(dates, return_inverse=True)
    day_sum = np.bincount(inv, weights=diff_per_match, minlength=len(uniq))
    day_n = np.bincount(inv, minlength=len(uniq)).astype(float)
    idx = rng.integers(0, len(uniq), size=(BOOT_REPS, len(uniq)))
    gains = day_sum[idx].sum(1) / day_n[idx].sum(1)
    return {"gain": float(diff_per_match.mean()),
            "ci95": [float(np.percentile(gains, 2.5)), float(np.percentile(gains, 97.5))],
            "p_gain_gt_0": float(np.mean(gains > 0)),
            "n_days": int(len(uniq))}


def main():
    ap = argparse.ArgumentParser()
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--data", default=os.path.join(here, "dataset_v4_clean.csv"))
    ap.add_argument("--out", default=os.path.join(here, "draw_research_results.json"))
    args = ap.parse_args()

    d = load(args.data)
    n = len(d["y"])
    train = np.where(d["date"] < TEST_START)[0]
    test = np.where(d["date"] >= TEST_START)[0]
    ytr_draw, yte_draw = d["is_draw"][train], d["is_draw"][test]
    yte = d["y"][test]

    meta = {
        "n_total": n, "n_leagues": int(len(set(d["league"].tolist()))),
        "date_min": str(min(d["date"].tolist())), "date_max": str(max(d["date"].tolist())),
        "y_counts": {str(k): int((d["y"] == k).sum()) for k in (0, 1, 2)},
        "y_encoding": "0=主胜 1=平 2=客胜 (OUTCOME H/D/A)",
        "draw_rate_all": float(d["is_draw"].mean()),
        "mean_pD_all": float(d["pD"].mean()),
        "n_train": int(len(train)), "n_test": int(len(test)),
        "test_start": TEST_START,
        "train_date_max": str(max(d["date"][train].tolist())),
        "test_date_max": str(max(d["date"][test].tolist())),
        "draw_rate_train": float(ytr_draw.mean()),
        "draw_rate_test": float(yte_draw.mean()),
        "mean_pD_test": float(d["pD"][test].mean()),
    }

    # ---- 模型 ----
    # 基准
    base_draw = d["pD"][test]
    base_P = np.column_stack([d["pH"][test], d["pD"][test], d["pA"][test]])

    # Platt 重校准（只用 logit(pD)）
    logit = lambda p: np.log(np.clip(p, EPS, 1 - EPS) / (1 - np.clip(p, EPS, 1 - EPS)))
    platt_model = fit_logistic(logit(d["pD"][train]).reshape(-1, 1), ytr_draw)
    platt_draw = predict_logistic(platt_model, logit(d["pD"][test]).reshape(-1, 1))

    # 平局二分类
    Xtr, Xte = feature_matrix(d, train), feature_matrix(d, test)
    lr_model = fit_logistic(Xtr, ytr_draw)
    lr_draw = predict_logistic(lr_model, Xte)
    beta, mu, sd = lr_model
    coef = {"intercept": float(beta[0]),
            **{f: float(beta[i + 1]) for i, f in enumerate(FEATURES)}}
    feat_stats = {f: {"train_mean": float(mu[i]), "train_sd": float(sd[i])}
                  for i, f in enumerate(FEATURES)}

    # 泊松 / Dixon-Coles：rho 在训练段按整体三项 log loss 网格搜索
    rho_scan = []
    for rho in RHO_GRID:
        P_tr = poisson_probs(d["lh"][train], d["la"][train], float(rho))
        rho_scan.append({"rho": float(rho),
                         "train_overall_logloss": overall_logloss(P_tr, d["y"][train]),
                         "train_draw_logloss": draw_logloss(P_tr[:, 1], ytr_draw),
                         "train_draw_brier": draw_brier(P_tr[:, 1], ytr_draw)})
    best_rho = min(rho_scan, key=lambda r: r["train_overall_logloss"])["rho"]
    best_rho_draw = min(rho_scan, key=lambda r: r["train_draw_logloss"])["rho"]
    pois_P = poisson_probs(d["lh"][test], d["la"][test], 0.0)
    dc_P = poisson_probs(d["lh"][test], d["la"][test], best_rho)
    # 敏感性：rho 按训练段平局 log loss 选（经典 DC 应为负）
    dc_draw_P = poisson_probs(d["lh"][test], d["la"][test], best_rho_draw)
    # 敏感性：基准 pD 与 DC 平局概率线性混合，权重在训练段按平局 log loss 选
    dc_draw_tr = poisson_probs(d["lh"][train], d["la"][train], best_rho_draw)[:, 1]
    blend_scan = []
    for w in np.round(np.arange(0.0, 0.501, 0.05), 2):
        p_tr = (1 - w) * d["pD"][train] + w * dc_draw_tr
        blend_scan.append({"w_dc": float(w),
                           "train_draw_logloss": draw_logloss(p_tr, ytr_draw),
                           "train_draw_brier": draw_brier(p_tr, ytr_draw)})
    best_w = min(blend_scan, key=lambda r: r["train_draw_logloss"])["w_dc"]
    blend_draw = (1 - best_w) * base_draw + best_w * dc_draw_P[:, 1]

    models_draw = {"baseline_pD": base_draw, "platt_pD": platt_draw,
                   "logistic_draw": lr_draw, "poisson_rho0": pois_P[:, 1],
                   "dixon_coles": dc_P[:, 1], "dc_rho_by_draw": dc_draw_P[:, 1],
                   "blend_pD_dc": blend_draw}
    models_P = {"baseline_pD": base_P, "poisson_rho0": pois_P, "dixon_coles": dc_P,
                "dc_rho_by_draw": dc_draw_P}

    results = {"meta": meta, "features": FEATURES,
               "logistic_coef_standardized": coef, "feature_train_stats": feat_stats,
               "platt_coef_standardized": [float(x) for x in platt_model[0]],
               "rho_scan_train": rho_scan,
               "best_rho_by_overall_logloss": best_rho,
               "best_rho_by_draw_logloss": best_rho_draw,
               "blend_scan_train": blend_scan, "best_blend_w_dc": best_w,
               "test_metrics": {}, "calibration_test": {}, "bootstrap_test": {}}

    for name, p in models_draw.items():
        m = {"draw_brier": draw_brier(p, yte_draw),
             "draw_logloss": draw_logloss(p, yte_draw),
             "draw_auc": auc(p, yte_draw),
             "mean_pred_draw": float(p.mean())}
        if name in models_P:
            m["overall_logloss"] = overall_logloss(models_P[name], yte)
            m["overall_brier"] = overall_brier(models_P[name], yte)
        results["test_metrics"][name] = m
        results["calibration_test"][name] = calibration_bins(p, yte_draw)

    # ---- 按比赛日 bootstrap 增益（基准 - 模型）----
    rng = np.random.default_rng(SEED)
    base_brier_i = (base_draw - yte_draw) ** 2
    pc = np.clip(base_draw, EPS, 1 - EPS)
    base_ll_i = -(yte_draw * np.log(pc) + (1 - yte_draw) * np.log(1 - pc))
    base_overall_i = -np.log(np.maximum(base_P[np.arange(len(yte)), yte], EPS))
    for name, p in models_draw.items():
        if name == "baseline_pD":
            continue
        entry = {
            "draw_brier_gain": bootstrap_by_date(
                d["date"][test], base_brier_i - (p - yte_draw) ** 2, rng),
        }
        q = np.clip(p, EPS, 1 - EPS)
        ll_i = -(yte_draw * np.log(q) + (1 - yte_draw) * np.log(1 - q))
        entry["draw_logloss_gain"] = bootstrap_by_date(d["date"][test], base_ll_i - ll_i, rng)
        if name in models_P:
            ov_i = -np.log(np.maximum(models_P[name][np.arange(len(yte)), yte], EPS))
            entry["overall_logloss_gain"] = bootstrap_by_date(
                d["date"][test], base_overall_i - ov_i, rng)
        results["bootstrap_test"][name] = entry

    # ---- 防平组（基准 pD>=28%）与五大联赛切片（描述性）----
    fang = base_draw >= 0.28
    results["fangping_group_test"] = {
        "definition": "baseline pD>=0.28", "n": int(fang.sum()),
        "actual_draw_rate": float(yte_draw[fang].mean()),
        "mean_pred": {k: float(v[fang].mean()) for k, v in models_draw.items()},
    }
    big5 = np.array([lg in BIG5 for lg in d["league"][test]])
    results["big5_test"] = {
        "leagues": sorted(BIG5), "n": int(big5.sum()),
        "actual_draw_rate": float(yte_draw[big5].mean()),
        "mean_pred": {k: float(v[big5].mean()) for k, v in models_draw.items()},
        "draw_brier": {k: draw_brier(v[big5], yte_draw[big5])
                       for k, v in models_draw.items()},
        "draw_logloss": {k: draw_logloss(v[big5], yte_draw[big5])
                         for k, v in models_draw.items()},
    }
    # 主推视角：测试集里平局排第一的场次占比（基准 vs DC）
    results["draw_ranked_first_test"] = {
        "baseline": float(np.mean(np.argmax(base_P, axis=1) == 1)),
        "dixon_coles": float(np.mean(np.argmax(dc_P, axis=1) == 1)),
        "poisson_rho0": float(np.mean(np.argmax(pois_P, axis=1) == 1)),
    }

    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(results, f, ensure_ascii=False, indent=2)

    # ---- 控制台摘要 ----
    print(json.dumps(meta, ensure_ascii=False, indent=2))
    print(f"\nbest rho (overall LL) = {best_rho}, best rho (draw LL) = {best_rho_draw}")
    print(f"{'model':<16}{'drawBrier':>11}{'drawLL':>10}{'AUC':>8}{'meanPred':>10}"
          f"{'overallLL':>11}{'overallBrier':>13}")
    for name, m in results["test_metrics"].items():
        print(f"{name:<16}{m['draw_brier']:>11.6f}{m['draw_logloss']:>10.6f}"
              f"{m['draw_auc']:>8.4f}{m['mean_pred_draw']:>10.4f}"
              f"{m.get('overall_logloss', float('nan')):>11.6f}"
              f"{m.get('overall_brier', float('nan')):>13.6f}")
    print("\nbootstrap 增益（基准-模型，正=更好）:")
    for name, e in results["bootstrap_test"].items():
        for metric, b in e.items():
            print(f"  {name:<16}{metric:<22}gain={b['gain']:+.6f} "
                  f"95%CI[{b['ci95'][0]:+.6f},{b['ci95'][1]:+.6f}] P(>0)={b['p_gain_gt_0']:.3f}")
    print("\n校准分箱（测试集）:")
    for name, bins in results["calibration_test"].items():
        print(f"  {name}: " + " | ".join(
            f"{b['bin']} n={b['n']} pred={b['mean_pred']:.4f} actual={b['actual']:.4f}"
            if b["n"] else f"{b['bin']} n=0" for b in bins))
    print("\n防平组:", json.dumps(results["fangping_group_test"], ensure_ascii=False))
    print("五大联赛:", json.dumps(results["big5_test"], ensure_ascii=False))
    print("平局排第一占比:", results["draw_ranked_first_test"])
    print("logistic标准化系数:", json.dumps(coef, ensure_ascii=False))
    print(f"\n结果已写入 {args.out}")


if __name__ == "__main__":
    main()
