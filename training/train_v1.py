#!/usr/bin/env python3
"""竞彩面板模型 v1 离线回测：五大联赛历史赔率+赛果，时间切分训练/测试。
训练集: 2026-01-01 之前；测试集: 2026-01-01 起（含 2025/26 后半程与 2026/27 前半程）。
特征全部为赛前信息，Elo/状态按日期批次滚动更新，避免泄漏。
模型: numpy 手写多分类逻辑回归（softmax + L2），lambda 用 2025 年内部验证集选。
"""
import glob, json, os
from collections import defaultdict, deque
import numpy as np
import pandas as pd

BASE = os.path.dirname(os.path.abspath(__file__))
LEAGUES = ["E0", "SP1", "D1", "I1", "F1"]
OUTCOME = {"H": 0, "D": 1, "A": 2}

def load():
    frames = []
    for f in sorted(glob.glob(os.path.join(BASE, "data", "*.csv"))):
        df = pd.read_csv(f, encoding="utf-8-sig", low_memory=False)
        season = os.path.basename(f).split("_")[0]
        df["season"] = season
        frames.append(df)
    df = pd.concat(frames, ignore_index=True)
    df["date"] = pd.to_datetime(df["Date"], dayfirst=True, errors="coerce")
    df = df[df["FTR"].isin(["H", "D", "A"]) & df["date"].notna()].copy()
    # 赔率：优先 Avg，缺失用 B365，再缺失用 Max
    for side in "HDA":
        df[f"odds{side}"] = df[f"Avg{side}"].fillna(df[f"B365{side}"]).fillna(df[f"Max{side}"])
    df = df.dropna(subset=["oddsH", "oddsD", "oddsA"])
    df = df[(df[["oddsH", "oddsD", "oddsA"]] > 1).all(axis=1)]
    df = df.sort_values(["date", "Div", "HomeTeam"]).reset_index(drop=True)
    return df

def build_features(df):
    elo = defaultdict(lambda: 1500.0)
    hist = defaultdict(lambda: deque(maxlen=5))       # (pts, gf, ga)
    home_hist = defaultdict(lambda: deque(maxlen=5))  # 主场 pts
    away_hist = defaultdict(lambda: deque(maxlen=5))
    last_date = {}
    rows = []
    for date, group in df.groupby("date", sort=True):
        pending = []
        for _, m in group.iterrows():
            h, a = m["HomeTeam"], m["AwayTeam"]
            odds = np.array([m["oddsH"], m["oddsD"], m["oddsA"]], dtype=float)
            inv = 1.0 / odds
            probs = inv / inv.sum()
            payout = 1.0 / inv.sum()
            def form(team):
                hh = hist[team]
                if not hh:
                    return 1.0, 1.2, 1.2
                return (np.mean([x[0] for x in hh]), np.mean([x[1] for x in hh]),
                        np.mean([x[2] for x in hh]))
            hp, hgf, hga = form(h); ap, agf, aga = form(a)
            h_home = np.mean(home_hist[h]) if home_hist[h] else 1.3
            a_away = np.mean(away_hist[a]) if away_hist[a] else 0.9
            rest_h = min((date - last_date[h]).days, 21) if h in last_date else 7
            rest_a = min((date - last_date[a]).days, 21) if a in last_date else 7
            feat = {
                "pH": probs[0], "pD": probs[1], "pA": probs[2],
                "p_diff": probs[0] - probs[2],
                "payout": payout,
                "elo_diff": (elo[h] + 60 - elo[a]) / 100.0,
                "form_pts_diff": hp - ap,
                "form_gf_diff": hgf - agf,
                "form_ga_diff": aga - hga,   # 正数=主队防守更好
                "venue_form_diff": h_home - a_away,
                "rest_diff": (rest_h - rest_a) / 7.0,
            }
            for lg in LEAGUES[1:]:
                feat[f"lg_{lg}"] = 1.0 if m["Div"] == lg else 0.0
            rows.append({**feat, "date": date, "league": m["Div"], "season": m["season"],
                         "home": h, "away": a, "y": OUTCOME[m["FTR"]],
                         "oddsH": odds[0], "oddsD": odds[1], "oddsA": odds[2],
                         "score": f"{int(m['FTHG'])}:{int(m['FTAG'])}"})
            pending.append((h, a, m))
        # 当日全部算完特征后再更新状态，防同日泄漏
        for h, a, m in pending:
            hg, ag = float(m["FTHG"]), float(m["FTAG"])
            actual = 1.0 if hg > ag else 0.5 if hg == ag else 0.0
            exp = 1.0 / (1.0 + 10 ** (-(elo[h] + 60 - elo[a]) / 400.0))
            delta = 20 * (actual - exp)
            elo[h] += delta; elo[a] -= delta
            hp = 3 if hg > ag else 1 if hg == ag else 0
            ap = 3 if ag > hg else 1 if hg == ag else 0
            hist[h].append((hp, hg, ag)); hist[a].append((ap, ag, hg))
            home_hist[h].append(hp); away_hist[a].append(ap)
            last_date[h] = date; last_date[a] = date
    return pd.DataFrame(rows)

FEATURES = ["pH", "pD", "pA", "p_diff", "payout", "elo_diff", "form_pts_diff",
            "form_gf_diff", "form_ga_diff", "venue_form_diff", "rest_diff",
            "lg_SP1", "lg_D1", "lg_I1", "lg_F1"]

def softmax(z):
    z = z - z.max(axis=1, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=1, keepdims=True)

def train_logreg(X, y, lam, epochs=800, lr=0.5):
    n, d = X.shape
    W = np.zeros((d, 3)); b = np.zeros(3)
    Y = np.eye(3)[y]
    for ep in range(epochs):
        P = softmax(X @ W + b)
        G = (P - Y) / n
        gW = X.T @ G + lam / n * W
        gb = G.sum(axis=0)
        step = lr / (1 + ep / 300)
        W -= step * gW; b -= step * gb
    return W, b

def metrics(P, y, odds, label):
    n = len(y)
    eps = 1e-12
    logloss = -np.log(np.clip(P[np.arange(n), y], eps, 1)).mean()
    brier = ((P - np.eye(3)[y]) ** 2).sum(axis=1).mean()
    pick = P.argmax(axis=1)
    acc = (pick == y).mean()
    ret = np.where(pick == y, odds[np.arange(n), pick], 0.0)
    roi_pick = ret.mean() - 1
    out = {"label": label, "n": int(n), "logloss": round(float(logloss), 4),
           "brier": round(float(brier), 4), "accuracy": round(float(acc), 4),
           "pick_roi": round(float(roi_pick), 4),
           "pick_avg_odds": round(float(odds[np.arange(n), pick].mean()), 3)}
    # edge 筛选：选 edge 最大方向，超过阈值才下注（每注 1 单位）
    edge = P * odds - 1
    best = edge.argmax(axis=1)
    for thr in (0.0, 0.03, 0.05):
        sel = edge[np.arange(n), best] > thr
        if sel.sum() == 0:
            out[f"edge>{thr}"] = {"bets": 0}
            continue
        r = np.where(best[sel] == y[sel], odds[sel, best[sel]], 0.0)
        out[f"edge>{thr}"] = {
            "bets": int(sel.sum()), "hit_rate": round(float((best[sel] == y[sel]).mean()), 4),
            "avg_odds": round(float(odds[sel, best[sel]].mean()), 3),
            "roi": round(float(r.mean() - 1), 4),
            "profit_units": round(float(r.sum() - sel.sum()), 2)}
    return out

def calibration(P, y):
    bins = [(0.1, 0.2), (0.2, 0.3), (0.3, 0.4), (0.4, 0.5), (0.5, 0.6), (0.6, 0.75), (0.75, 1.01)]
    flat_p = P.ravel(); flat_y = np.eye(3)[y].ravel()
    rows = []
    for lo, hi in bins:
        m = (flat_p >= lo) & (flat_p < hi)
        if m.sum() > 0:
            rows.append({"bin": f"{lo:.2f}-{hi:.2f}", "count": int(m.sum()),
                         "pred": round(float(flat_p[m].mean()), 4),
                         "actual": round(float(flat_y[m].mean()), 4)})
    return rows

def main():
    df = load()
    data = build_features(df)
    data.to_csv(os.path.join(BASE, "dataset.csv"), index=False)
    train = data[data["date"] < "2026-01-01"].reset_index(drop=True)
    test = data[data["date"] >= "2026-01-01"].reset_index(drop=True)
    print(f"total={len(data)} train={len(train)} ({train.date.min().date()}~{train.date.max().date()}) "
          f"test={len(test)} ({test.date.min().date()}~{test.date.max().date()})")
    print("test by league:", test.groupby("league").size().to_dict())
    print("test outcome dist:", test["y"].value_counts(normalize=True).sort_index().round(3).to_dict())

    Xtr_raw = train[FEATURES].values; Xte_raw = test[FEATURES].values
    mu, sd = Xtr_raw.mean(axis=0), Xtr_raw.std(axis=0) + 1e-9
    Xtr, Xte = (Xtr_raw - mu) / sd, (Xte_raw - mu) / sd
    ytr, yte = train["y"].values, test["y"].values
    odds_te = test[["oddsH", "oddsD", "oddsA"]].values
    base_te = test[["pH", "pD", "pA"]].values

    # lambda 选择：2025 年作内部验证（不看测试集）
    val_mask = (train["date"] >= "2025-01-01").values
    best = None
    for lam in (0.1, 1.0, 10.0, 100.0):
        W, b = train_logreg(Xtr[~val_mask], ytr[~val_mask], lam)
        P = softmax(Xtr[val_mask] @ W + b)
        ll = -np.log(np.clip(P[np.arange(val_mask.sum()), ytr[val_mask]], 1e-12, 1)).mean()
        print(f"lambda={lam}: val2025 logloss={ll:.4f}")
        if best is None or ll < best[1]:
            best = (lam, ll)
    lam = best[0]
    print("chosen lambda:", lam)

    W, b = train_logreg(Xtr, ytr, lam)
    P_te = softmax(Xte @ W + b)
    P_tr = softmax(Xtr @ W + b)

    results = {
        "data": {"total": int(len(data)), "train_n": int(len(train)), "test_n": int(len(test)),
                 "train_range": [str(train.date.min().date()), str(train.date.max().date())],
                 "test_range": [str(test.date.min().date()), str(test.date.max().date())],
                 "test_by_league": {k: int(v) for k, v in test.groupby("league").size().items()},
                 "avg_payout_test": round(float(test["payout"].mean()), 4)},
        "lambda": lam,
        "baseline_test": metrics(base_te, yte, odds_te, "基线(去水概率)"),
        "model_test": metrics(P_te, yte, odds_te, "模型(逻辑回归)"),
        "model_train": metrics(P_tr, ytr, train[["oddsH", "oddsD", "oddsA"]].values, "模型(训练集,仅参考)"),
        "calibration_baseline": calibration(base_te, yte),
        "calibration_model": calibration(P_te, yte),
        "features": FEATURES,
        "coef": {f: [round(float(x), 4) for x in W[i]] for i, f in enumerate(FEATURES)},
        "intercept": [round(float(x), 4) for x in b],
    }
    with open(os.path.join(BASE, "results_v1.json"), "w", encoding="utf-8") as fh:
        json.dump(results, fh, ensure_ascii=False, indent=2)
    print(json.dumps({k: results[k] for k in ("baseline_test", "model_test")}, ensure_ascii=False, indent=2))
    print("calibration model:", results["calibration_model"])
    print("calibration base :", results["calibration_baseline"])

if __name__ == "__main__":
    main()
