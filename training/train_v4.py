#!/usr/bin/env python3
"""天机模型 v4 训练（2026-12-19）。
口径对齐线上：3项盘加法去水；线上可得特征才进对齐版
(pH/pD/pA/p_diff/payout截断0.90-0.96/联赛组/move/has_move，其余线上均值填充=不进)。
残差参数化：logits = log(去水概率) + W·z(特征)，保证贴近去水基线。
时序纪律：
 - 开盘决策版：只用开盘赔率特征（move 在开盘时未知，置0），ROI 按开盘赔率结算。
 - 临场决策版：p=收盘去水概率(由存储的 move 还原，乘法口径)、move=open->close，
   只比校准；数据集未存收盘赔率，不报 ROI（严禁用收盘信息按开盘价结算）。
验证：滚动原点 2023/2024/2025/2026 四折；L2 由 2023-2025 三折选，2026 为最终留出。
运行：python3 train_v4.py（在 model 目录下）
"""
import csv, json, math, os
import numpy as np
from scipy.optimize import minimize

BASE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261219)

ALIGNED = ["pH", "pD", "pA", "p_diff", "payout_clip",
           "grp_eu_second", "grp_eu_other", "grp_americas", "grp_asia",
           "moveH", "moveD", "moveA", "has_move"]
FULL_EXTRA = ["elo_diff", "form_pts_diff", "form_gf_diff", "form_ga_diff",
              "venue_form_diff", "rest_diff", "sot_diff", "sot_against_diff",
              "has_shots", "ppg_diff", "gap_releg_diff", "gap_top4_diff",
              "games_diff", "consec_away"]
FULL = ALIGNED + FULL_EXTRA

def devig_add(odds):
    inv = 1.0 / odds
    s = inv.sum(axis=1, keepdims=True)
    adj = (s - 1.0) / 3.0
    p = np.maximum(0.005, inv - adj)
    return p / p.sum(axis=1, keepdims=True), (1.0 / s).ravel()

def devig_mult(odds):
    inv = 1.0 / odds
    return inv / inv.sum(axis=1, keepdims=True)

# ---------- 1. 清洗 ----------
rows = list(csv.DictReader(open(os.path.join(BASE, "dataset_v3.csv"), encoding="utf-8")))
n0 = len(rows)
reasons = {}
keep = []
seen = set()
for r in rows:
    why = None
    try:
        odds = [float(r[k]) for k in ("oddsH", "oddsD", "oddsA")]
        payout = float(r["payout"]); y = int(r["y"])
        nums = [float(r[k]) for k in ("pH", "pD", "pA")]
    except Exception:
        why = "数值解析失败"
    if why is None:
        if y not in (0, 1, 2): why = "标签非法"
        elif any(o <= 1.0 or not math.isfinite(o) for o in odds): why = "赔率<=1或非有限"
        elif payout > 1.0: why = "payout>1（返还率超100%，脏数据）"
        elif payout < 0.70: why = "payout<0.70（异常低返还率）"
        elif abs(sum(nums) - 1.0) > 1e-6: why = "概率和不为1"
        elif any(p <= 0 or p >= 1 for p in nums): why = "概率越界"
        elif (r["date"], r["league"], r["home"], r["away"]) in seen: why = "重复场次"
    if why:
        reasons[why] = reasons.get(why, 0) + 1
    else:
        seen.add((r["date"], r["league"], r["home"], r["away"]))
        keep.append(r)
print(f"清洗: {n0} -> {len(keep)}，剔除 {n0-len(keep)}，原因 {reasons}")

# 写清洗后数据集：pH/pD/pA/p_diff 改加法去水（线上口径），保留乘法列与收盘概率列
odds_all = np.array([[float(r[k]) for k in ("oddsH", "oddsD", "oddsA")] for r in keep])
p_add, payout = devig_add(odds_all)
p_mult = devig_mult(odds_all)
out_path = os.path.join(BASE, "dataset_v4_clean.csv")
fields = list(rows[0].keys()) + ["pH_mult", "pD_mult", "pA_mult", "pCloseH", "pCloseD", "pCloseA"]
with open(out_path, "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=fields); w.writeheader()
    for i, r in enumerate(keep):
        r = dict(r)
        r["pH"], r["pD"], r["pA"] = (f"{p_add[i,0]:.10f}", f"{p_add[i,1]:.10f}", f"{p_add[i,2]:.10f}")
        r["p_diff"] = f"{p_add[i,0]-p_add[i,2]:.10f}"
        r["pH_mult"], r["pD_mult"], r["pA_mult"] = (f"{p_mult[i,0]:.10f}", f"{p_mult[i,1]:.10f}", f"{p_mult[i,2]:.10f}")
        if float(r["has_move"]) > 0:
            pc = p_mult[i] + np.array([float(r["moveH"]), float(r["moveD"]), float(r["moveA"])])
            pc = np.maximum(pc, 1e-6); pc = pc / pc.sum()
            r["pCloseH"], r["pCloseD"], r["pCloseA"] = (f"{pc[0]:.10f}", f"{pc[1]:.10f}", f"{pc[2]:.10f}")
        else:
            r["pCloseH"] = r["pCloseD"] = r["pCloseA"] = ""
        w.writerow(r)
print("已写", out_path)

# ---------- 2. 特征矩阵 ----------
dates = np.array([r["date"] for r in keep])
years = np.array([int(d[:4]) for d in dates])
y = np.array([int(r["y"]) for r in keep])
move = np.array([[float(r[k]) for k in ("moveH", "moveD", "moveA")] for r in keep])
has_move = np.array([float(r["has_move"]) for r in keep])
p_close = p_mult + move
p_close = np.maximum(p_close, 1e-6); p_close = p_close / p_close.sum(axis=1, keepdims=True)

def feat_matrix(p, use_move):
    cols = {
        "pH": p[:, 0], "pD": p[:, 1], "pA": p[:, 2], "p_diff": p[:, 0] - p[:, 2],
        "payout_clip": np.clip(payout, 0.90, 0.96),
        "moveH": move[:, 0] if use_move else np.zeros(len(p)),
        "moveD": move[:, 1] if use_move else np.zeros(len(p)),
        "moveA": move[:, 2] if use_move else np.zeros(len(p)),
        "has_move": has_move if use_move else np.zeros(len(p)),
    }
    for name in ALIGNED + FULL_EXTRA:
        if name not in cols:
            cols[name] = np.array([float(r[name]) for r in keep])
    return cols

COLS_OPEN = feat_matrix(p_add, use_move=False)    # 开盘决策：move 未知
COLS_CLOSE = feat_matrix(p_close, use_move=True)  # 临场决策：p=收盘，move 已知

def design(cols, names):
    return np.column_stack([cols[n] for n in names])

def fit(X, p_base, yy, lam):
    mu, sd = X.mean(0), X.std(0); sd[sd == 0] = 1.0
    Z = (X - mu) / sd
    logp = np.log(np.maximum(p_base, 1e-9))
    n, d = Z.shape
    def fg(w):
        W = w[:d*3].reshape(d, 3); b = w[d*3:]
        L = logp + Z @ W + b
        L = L - L.max(1, keepdims=True)
        E = np.exp(L); P = E / E.sum(1, keepdims=True)
        ce = -np.log(np.maximum(P[np.arange(n), yy], 1e-12)).mean()
        reg = 0.5 * lam * (W**2).sum()
        G = P.copy(); G[np.arange(n), yy] -= 1; G /= n
        grad = np.concatenate([(Z.T @ G + lam * W).ravel(), G.sum(0)])
        return ce + reg, grad
    res = minimize(fg, np.zeros(d*3+3), jac=True, method="L-BFGS-B",
                   options={"maxiter": 300})
    W = res.x[:d*3].reshape(d, 3); b = res.x[d*3:]
    return {"W": W, "b": b, "mu": mu, "sd": sd, "lam": lam}

def predict(model, X, p_base):
    Z = (X - model["mu"]) / model["sd"]
    L = np.log(np.maximum(p_base, 1e-9)) + Z @ model["W"] + model["b"]
    L = L - L.max(1, keepdims=True)
    E = np.exp(L); return E / E.sum(1, keepdims=True)

def metrics(P, yy):
    n = len(yy)
    ll = -np.log(np.maximum(P[np.arange(n), yy], 1e-12))
    onehot = np.eye(3)[yy]
    brier = ((P - onehot)**2).sum(1).mean()
    hit = (P.argmax(1) == yy).mean()
    conf = P.max(1); correct = (P.argmax(1) == yy).astype(float)
    ece = 0.0; bins = []
    for lo in np.arange(0, 1, 0.1):
        m = (conf >= lo) & (conf < lo + 0.1 if lo < 0.9 else conf <= 1.0)
        if m.sum() > 0:
            ece += m.mean() * abs(conf[m].mean() - correct[m].mean())
            bins.append({"bin": f"{lo:.1f}-{lo+0.1:.1f}", "n": int(m.sum()),
                         "conf": round(float(conf[m].mean()), 4),
                         "acc": round(float(correct[m].mean()), 4)})
    return {"n": n, "logloss": round(float(ll.mean()), 4), "brier": round(float(brier), 4),
            "hit": round(float(hit), 4), "ece": round(float(ece), 4), "bins": bins}, ll

# 旧系数（线上方式：不可得特征均值填充 + 0.5 收缩；p 用加法去水）
old = json.load(open(os.path.join(BASE, "package/model_coefficients.json")))["club_model_v3"]
def old_predict(idx, shrink=0.5):
    P = np.zeros((len(idx), 3))
    feats = {"pH": p_add[idx, 0], "pD": p_add[idx, 1], "pA": p_add[idx, 2],
             "p_diff": p_add[idx, 0] - p_add[idx, 2],
             "payout": np.clip(payout[idx], 0.90, 0.96),
             "moveH": np.zeros(len(idx)), "moveD": np.zeros(len(idx)),
             "moveA": np.zeros(len(idx)), "has_move": np.zeros(len(idx))}
    for g in ("grp_eu_second", "grp_eu_other", "grp_americas", "grp_asia"):
        feats[g] = np.array([float(keep[i][g]) for i in idx])
    L = np.tile(np.array(old["intercept"]), (len(idx), 1)).astype(float)
    for name in old["features"]:
        x = feats.get(name, np.full(len(idx), old["feature_mean"][name]))
        z = (x - old["feature_mean"][name]) / old["feature_std"][name]
        L += np.outer(z, np.array(old["coef"][name]))
    L -= L.max(1, keepdims=True); E = np.exp(L); Pm = E / E.sum(1, keepdims=True)
    return shrink * Pm + (1 - shrink) * p_add[idx]

# ---------- 3. 滚动原点验证 ----------
results = {"cleaning": {"before": n0, "after": len(keep), "reasons": reasons},
           "date_range": [min(dates.tolist()), max(dates.tolist())], "folds": {}}
LAMS = [1e-4, 3e-4, 1e-3, 3e-3, 1e-2]
variants = {
    "v4_open_aligned": (COLS_OPEN, ALIGNED, p_add, None),
    "v4_open_full": (COLS_OPEN, FULL, p_add, None),
    "v4_close_aligned": (COLS_CLOSE, ALIGNED, p_close, has_move > 0),
}
fold_ll = {v: {lam: [] for lam in LAMS} for v in variants}
fold_pred = {}
for test_year in (2023, 2024, 2025, 2026):
    tr = np.where(years < test_year)[0]; te = np.where(years == test_year)[0]
    fold = {"train_n": len(tr), "test_n": len(te)}
    m, _ = metrics(p_add[te], y[te]); fold["devig_add"] = m
    m, _ = metrics(p_mult[te], y[te]); fold["devig_mult"] = m
    m, _ = metrics(old_predict(te), y[te]); fold["old_v3_online_style"] = m
    te_c = te[has_move[te] > 0]
    m, _ = metrics(p_close[te_c], y[te_c]); fold["devig_close(has_move子集)"] = m
    for vname, (cols, names, p_base, mask) in variants.items():
        X = design(cols, names)
        tr_v = tr[mask[tr]] if mask is not None else tr
        te_v = te[mask[te]] if mask is not None else te
        for lam in LAMS:
            model = fit(X[tr_v], p_base[tr_v], y[tr_v], lam)
            P = predict(model, X[te_v], p_base[te_v])
            _, ll = metrics(P, y[te_v])
            if test_year < 2026:
                fold_ll[vname][lam].append((ll.sum(), len(ll)))
            if lam == 1e-3:
                mm, _ = metrics(P, y[te_v]); fold[vname + "@lam1e-3"] = mm
        fold_pred[(vname, test_year)] = te_v
    results["folds"][str(test_year)] = fold
    print(test_year, {k: v["logloss"] for k, v in fold.items() if isinstance(v, dict)})

best_lam = {}
for vname in variants:
    scored = {lam: sum(s for s, _ in v) / sum(n for _, n in v)
              for lam, v in fold_ll[vname].items()}
    best_lam[vname] = min(scored, key=scored.get)
    print(vname, "2023-2025 pooled logloss by lam:", {k: round(v, 5) for k, v in scored.items()},
          "-> best", best_lam[vname])
results["best_lambda_from_2023_2025"] = best_lam

# 用选定 lam 重跑四折汇总 + 2026 最终留出详细指标与配对 bootstrap
summary = {}
for vname, (cols, names, p_base, mask) in variants.items():
    X = design(cols, names); lam = best_lam[vname]
    pooled_ll, pooled_n = 0.0, 0
    for test_year in (2023, 2024, 2025, 2026):
        tr = np.where(years < test_year)[0]; te = np.where(years == test_year)[0]
        tr_v = tr[mask[tr]] if mask is not None else tr
        te_v = te[mask[te]] if mask is not None else te
        model = fit(X[tr_v], p_base[tr_v], y[tr_v], lam)
        P = predict(model, X[te_v], p_base[te_v])
        mm, ll = metrics(P, y[te_v])
        pooled_ll += ll.sum(); pooled_n += len(ll)
        if test_year == 2026:
            base_P = p_base[te_v]
            bm, bll = metrics(base_P, y[te_v])
            diff = bll - ll  # >0 表示模型优于去水
            boots = [diff[rng.integers(0, len(diff), len(diff))].mean() for _ in range(2000)]
            summary[vname] = {"lam": lam, "test2026": mm, "devig_same_subset": bm,
                              "logloss_gain_vs_devig": round(float(diff.mean()), 5),
                              "gain_95ci": [round(float(np.percentile(boots, 2.5)), 5),
                                            round(float(np.percentile(boots, 97.5)), 5)]}
    summary[vname]["pooled_2023_2026_logloss"] = round(pooled_ll / pooled_n, 5)
    summary[vname]["pooled_n"] = pooled_n
results["summary"] = summary

# 基线 pooled（开盘口径全样本 2023-2026）
for name, P_all in (("devig_add", p_add), ("devig_mult", p_mult)):
    idx = np.where(years >= 2023)[0]
    mm, _ = metrics(P_all[idx], y[idx]); summary[name + "_pooled2023_2026"] = mm
idx = np.where(years >= 2023)[0]
mm, _ = metrics(old_predict(idx), y[idx]); summary["old_v3_online_style_pooled2023_2026"] = mm

# ---------- 4. ROI（仅开盘决策口径，按开盘赔率结算）----------
tr = np.where(years < 2026)[0]; te = np.where(years == 2026)[0]
X = design(COLS_OPEN, ALIGNED)
model_open = fit(X[tr], p_add[tr], y[tr], best_lam["v4_open_aligned"])
P_te = predict(model_open, X[te], p_add[te])
roi = {}
for thr in (0.0, 0.02, 0.05):
    edge = P_te * odds_all[te] - 1
    pick = edge.argmax(1); sel = edge[np.arange(len(te)), pick] > thr
    if sel.sum():
        ret = np.where(y[te][sel] == pick[sel], odds_all[te][sel, pick[sel]], 0.0)
        roi[f"edge>{thr}"] = {"bets": int(sel.sum()), "roi": round(float(ret.mean() - 1), 4),
                              "hit": round(float((y[te][sel] == pick[sel]).mean()), 4)}
pick = P_te.argmax(1)
ret = np.where(y[te] == pick, odds_all[te][np.arange(len(te)), pick], 0.0)
roi["argmax_all"] = {"bets": len(te), "roi": round(float(ret.mean() - 1), 4)}
results["roi_2026_open_decision"] = roi
print("ROI 2026 open:", roi)

# 均值填充影响量化：全特征版 vs 对齐版（开盘，2026）已在 summary；另算旧模型全特征真值 vs 均值填充
def old_predict_full(idx):
    L = np.tile(np.array(old["intercept"]), (len(idx), 1)).astype(float)
    feats = {"pH": p_add[idx, 0], "pD": p_add[idx, 1], "pA": p_add[idx, 2],
             "p_diff": p_add[idx, 0] - p_add[idx, 2],
             "payout": np.clip(payout[idx], 0.90, 0.96),
             "moveH": np.zeros(len(idx)), "moveD": np.zeros(len(idx)),
             "moveA": np.zeros(len(idx)), "has_move": np.zeros(len(idx))}
    for name in old["features"]:
        if name not in feats:
            feats[name] = np.array([float(keep[i][name]) for i in idx])
        z = (feats[name] - old["feature_mean"][name]) / old["feature_std"][name]
        L += np.outer(z, np.array(old["coef"][name]))
    L -= L.max(1, keepdims=True); E = np.exp(L); Pm = E / E.sum(1, keepdims=True)
    return 0.5 * Pm + 0.5 * p_add[idx]
mm_full, _ = metrics(old_predict_full(te), y[te])
mm_fill, _ = metrics(old_predict(te), y[te])
results["old_meanfill_cost_2026"] = {"full_features": mm_full, "mean_filled_online": mm_fill}
print("old meanfill cost:", mm_full["logloss"], "vs", mm_fill["logloss"])

# ---------- 5. 候选系数（全量重训，同超参；仅候选，不部署）----------
coef_out = {"version": "v4-candidate-2026-12-19",
            "note": "残差模型 logits=log(去水概率)+W·z；影子候选，未部署、未改主推/账本",
            "cleaning": results["cleaning"], "train_range_all": [min(dates.tolist()), max(dates.tolist())],
            "validation": "滚动原点2023-2026，L2由2023-2025选，2026留出",
            "summary": {k: v for k, v in summary.items()}}
for vname, (cols, names, p_base, mask) in variants.items():
    X = design(cols, names)
    idx = np.where(mask)[0] if mask is not None else np.arange(len(y))
    model = fit(X[idx], p_base[idx], y[idx], best_lam[vname])
    coef_out[vname] = {
        "features": names, "lambda": best_lam[vname], "train_n": int(len(idx)),
        "feature_mean": {n: round(float(model["mu"][i]), 6) for i, n in enumerate(names)},
        "feature_std": {n: round(float(model["sd"][i]), 6) for i, n in enumerate(names)},
        "coef": {n: [round(float(v), 6) for v in model["W"][i]] for i, n in enumerate(names)},
        "intercept": [round(float(v), 6) for v in model["b"]],
        "base": "log(加法去水概率)" if "open" in vname else "log(收盘去水概率,乘法还原)"}
with open(os.path.join(BASE, "model_coefficients_v4.json"), "w", encoding="utf-8") as f:
    json.dump(coef_out, f, ensure_ascii=False, indent=1)
with open(os.path.join(BASE, "results_v4.json"), "w", encoding="utf-8") as f:
    json.dump(results, f, ensure_ascii=False, indent=1)
print(json.dumps(summary, ensure_ascii=False, indent=1)[:4000])
print("DONE")
