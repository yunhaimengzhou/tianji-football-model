#!/usr/bin/env python3
"""国家队模型（降级版）：公开历史赛果无赔率，用 Elo + 逻辑回归。
数据: martj42/international_results (GitHub) 1872-2026，训练 <2026，测试 2026。
无赔率 => 无法算 edge/ROI，只能评估概率准确度；竞彩国家队场次需另接 SP 再校准。
"""
import json, os
from collections import defaultdict
import numpy as np
import pandas as pd
from train_v1 import train_logreg, softmax

BASE = os.path.dirname(os.path.abspath(__file__))

def category(t):
    t = str(t)
    if t == "FIFA World Cup": return "世界杯"
    if "World Cup qualification" in t: return "世预赛"
    if t == "UEFA Euro": return "欧洲杯"
    if "UEFA Euro qualification" in t: return "欧预赛"
    if t == "Friendly": return "友谊赛"
    if "Nations League" in t: return "欧国联"
    if "Copa América" in t or "Copa America" in t: return "美洲杯"
    if "Asian Cup" in t: return "亚洲杯"
    if "African Cup" in t or "Africa Cup" in t: return "非洲杯"
    return "其他赛事"

def main():
    df = pd.read_csv(os.path.join(BASE, "international_results.csv"))
    df["date"] = pd.to_datetime(df["date"], errors="coerce")
    df = df.dropna(subset=["date", "home_score", "away_score"])
    df = df[df["date"] >= "2010-01-01"].sort_values("date").reset_index(drop=True)
    elo = defaultdict(lambda: 1500.0)
    rows = []
    for date, group in df.groupby("date", sort=True):
        pending = []
        for _, m in group.iterrows():
            neutral = str(m["neutral"]).upper() == "TRUE"
            home_adv = 0 if neutral else 60
            diff = (elo[m["home_team"]] + home_adv - elo[m["away_team"]]) / 100.0
            y = 0 if m["home_score"] > m["away_score"] else 1 if m["home_score"] == m["away_score"] else 2
            rows.append({"date": date, "home": m["home_team"], "away": m["away_team"],
                         "tournament": m["tournament"], "cat": category(m["tournament"]),
                         "neutral": float(neutral), "elo_diff": diff, "y": y,
                         "score": f"{int(m['home_score'])}:{int(m['away_score'])}"})
            pending.append((m, home_adv))
        for m, home_adv in pending:
            k = 40 if "World Cup" in str(m["tournament"]) and "qualification" not in str(m["tournament"]) else \
                30 if "qualification" in str(m["tournament"]) or "Euro" in str(m["tournament"]) else 20
            exp = 1.0 / (1.0 + 10 ** (-(elo[m["home_team"]] + home_adv - elo[m["away_team"]]) / 400.0))
            actual = 1.0 if m["home_score"] > m["away_score"] else 0.5 if m["home_score"] == m["away_score"] else 0.0
            d = k * (actual - exp)
            elo[m["home_team"]] += d; elo[m["away_team"]] -= d
    data = pd.DataFrame(rows)
    data.to_csv(os.path.join(BASE, "dataset_national.csv"), index=False)
    train = data[data["date"] < "2026-01-01"].reset_index(drop=True)
    test = data[data["date"] >= "2026-01-01"].reset_index(drop=True)
    feats = ["elo_diff", "neutral"]
    Xtr_raw, Xte_raw = train[feats].values, test[feats].values
    mu, sd = Xtr_raw.mean(axis=0), Xtr_raw.std(axis=0) + 1e-9
    Xtr, Xte = (Xtr_raw - mu) / sd, (Xte_raw - mu) / sd
    W, b = train_logreg(Xtr, train["y"].values, lam=10.0)
    P = softmax(Xte @ W + b)
    y = test["y"].values
    def ev(mask):
        if mask.sum() == 0: return None
        p, yy = P[mask], y[mask]
        return {"n": int(mask.sum()),
                "logloss": round(float(-np.log(np.clip(p[np.arange(len(yy)), yy], 1e-12, 1)).mean()), 4),
                "accuracy": round(float((p.argmax(axis=1) == yy).mean()), 4)}
    by_cat = {c: ev((test["cat"] == c).values) for c in sorted(test["cat"].unique())}
    top_elo = sorted(elo.items(), key=lambda x: -x[1])[:15]
    results = {"train_n": int(len(train)), "test_n": int(len(test)),
               "test_range": [str(test.date.min().date()), str(test.date.max().date())],
               "overall": ev(np.ones(len(test), dtype=bool)),
               "by_category": by_cat,
               "note": "无赔率数据，无法评估 edge/ROI；仅概率模型，竞彩使用前需接 SP 校准",
               "coef": {f: [round(float(x), 4) for x in W[i]] for i, f in enumerate(feats)},
               "intercept": [round(float(x), 4) for x in b],
               "top_elo_2026_end": [(t, round(v)) for t, v in top_elo]}
    with open(os.path.join(BASE, "results_national.json"), "w", encoding="utf-8") as fh:
        json.dump(results, fh, ensure_ascii=False, indent=2)
    print(json.dumps(results, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
