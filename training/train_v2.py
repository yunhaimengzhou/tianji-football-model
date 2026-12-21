#!/usr/bin/env python3
"""v2 扩覆盖：football-data.co.uk 主联赛文件 + extra leagues，统一特征与时间切分。
训练 <2026-01-01，测试 >=2026-01-01。联赛以分组特征进入模型（五大/欧洲次级/欧洲其他/美洲/亚洲），
并逐联赛报告测试集样本量与指标。国家队单独见 national_team.py。
"""
import glob, json, os
import numpy as np
import pandas as pd
from train_v1 import build_features, train_logreg, softmax, metrics, calibration, OUTCOME

BASE = os.path.dirname(os.path.abspath(__file__))

LEAGUE_NAMES = {
    "E0": "英超", "E1": "英冠", "E2": "英甲", "E3": "英乙", "EC": "英格兰全国联赛",
    "SC0": "苏超", "SC1": "苏冠", "SC2": "苏甲", "SC3": "苏乙",
    "D1": "德甲", "D2": "德乙", "I1": "意甲", "I2": "意乙",
    "SP1": "西甲", "SP2": "西乙", "F1": "法甲", "F2": "法乙",
    "N1": "荷甲", "B1": "比甲", "P1": "葡超", "T1": "土超", "G1": "希超",
}
EXTRA_NAMES = {
    "ARG": "阿甲", "AUT": "奥甲", "BEL": "比甲(extra)", "BRA": "巴甲", "CHN": "中超",
    "DNK": "丹超", "FIN": "芬超", "GRC": "希超(extra)", "IRL": "爱尔兰超", "JPN": "日职",
    "MEX": "墨超", "NOR": "挪超", "POL": "波兰超", "ROU": "罗甲", "RUS": "俄超",
    "SWE": "瑞典超", "SWZ": "瑞士超", "TUR": "土超(extra)", "USA": "美职联",
}
TOP5 = {"E0", "SP1", "D1", "I1", "F1"}
EU_SECOND = {"E1", "E2", "E3", "EC", "SC0", "SC1", "SC2", "SC3", "D2", "I2", "SP2", "F2"}
EU_OTHER = {"N1", "B1", "P1", "T1", "G1", "AUT", "BEL", "DNK", "FIN", "GRC", "IRL",
            "NOR", "POL", "ROU", "RUS", "SWE", "SWZ", "TUR"}
AMERICAS = {"ARG", "BRA", "MEX", "USA"}
ASIA = {"CHN", "JPN"}

def group_of(code):
    if code in TOP5: return "top5"
    if code in EU_SECOND: return "eu_second"
    if code in EU_OTHER: return "eu_other"
    if code in AMERICAS: return "americas"
    if code in ASIA: return "asia"
    return "other"

def load_main():
    frames = []
    for f in sorted(glob.glob(os.path.join(BASE, "data_v2", "*.csv"))):
        try:
            df = pd.read_csv(f, encoding="utf-8-sig", low_memory=False)
        except UnicodeDecodeError:
            df = pd.read_csv(f, encoding="latin1", low_memory=False)
        except Exception as e:
            print("skip", f, e); continue
        if "FTR" not in df.columns or len(df) == 0:
            print("empty/invalid", f); continue
        df["season"] = os.path.basename(f).split("_")[0]
        frames.append(df)
    df = pd.concat(frames, ignore_index=True)
    df["date"] = pd.to_datetime(df["Date"], dayfirst=True, errors="coerce")
    df = df[df["FTR"].isin(["H", "D", "A"]) & df["date"].notna()].copy()
    for side in "HDA":
        cols = [c for c in (f"Avg{side}", f"B365{side}", f"Max{side}") if c in df.columns]
        s = df[cols[0]]
        for c in cols[1:]:
            s = s.fillna(df[c])
        df[f"odds{side}"] = s
    df = df.rename(columns={"Div": "league_code"})
    return df[["date", "league_code", "season", "HomeTeam", "AwayTeam",
               "FTHG", "FTAG", "FTR", "oddsH", "oddsD", "oddsA"]]

def load_extra():
    frames = []
    for code in EXTRA_NAMES:
        f = os.path.join(BASE, "extra", f"{code}.csv")
        if not os.path.exists(f):
            continue
        try:
            df = pd.read_csv(f, encoding="utf-8-sig", low_memory=False)
        except Exception as e:
            print("skip extra", code, e); continue
        if "Res" not in df.columns or len(df) == 0:
            print("empty extra", code); continue
        df["date"] = pd.to_datetime(df["Date"], dayfirst=True, errors="coerce")
        df = df[df["Res"].isin(["H", "D", "A"]) & df["date"].notna()].copy()
        df = df[df["date"] >= "2021-08-01"]  # 与主联赛时间窗对齐
        for side in "HDA":
            cols = [c for c in (f"AvgC{side}", f"B365C{side}", f"MaxC{side}", f"PSCH" if side == "H" else f"PSC{side}")
                    if c in df.columns]
            if not cols:
                df[f"odds{side}"] = np.nan; continue
            s = df[cols[0]]
            for c in cols[1:]:
                s = s.fillna(df[c])
            df[f"odds{side}"] = s
        out = pd.DataFrame({
            "date": df["date"], "league_code": code,
            "season": df["Season"].astype(str),
            "HomeTeam": df["Home"], "AwayTeam": df["Away"],
            "FTHG": df["HG"], "FTAG": df["AG"], "FTR": df["Res"],
            "oddsH": df["oddsH"], "oddsD": df["oddsD"], "oddsA": df["oddsA"]})
        frames.append(out)
    return pd.concat(frames, ignore_index=True) if frames else pd.DataFrame()

def main():
    main_df = load_main()
    extra_df = load_extra()
    df = pd.concat([main_df, extra_df], ignore_index=True)
    for c in ["oddsH", "oddsD", "oddsA", "FTHG", "FTAG"]:
        df[c] = pd.to_numeric(df[c], errors="coerce")
    df = df.dropna(subset=["oddsH", "oddsD", "oddsA", "FTHG", "FTAG"])
    df = df[(df[["oddsH", "oddsD", "oddsA"]] > 1).all(axis=1)]
    # 比甲/土超/希超在主文件与 extra 重复：保留主文件，删 extra 版
    df = df[~df["league_code"].isin(["BEL", "TUR", "GRC"])]
    df = df.sort_values(["date", "league_code", "HomeTeam"]).reset_index(drop=True)
    # build_features 需要 Div 列
    df["Div"] = df["league_code"]
    data = build_features(df)
    data["group"] = data["league"].map(group_of)
    for g in ["eu_second", "eu_other", "americas", "asia"]:
        data[f"grp_{g}"] = (data["group"] == g).astype(float)
    data.to_csv(os.path.join(BASE, "dataset_v2.csv"), index=False)

    features = ["pH", "pD", "pA", "p_diff", "payout", "elo_diff", "form_pts_diff",
                "form_gf_diff", "form_ga_diff", "venue_form_diff", "rest_diff",
                "grp_eu_second", "grp_eu_other", "grp_americas", "grp_asia"]
    train = data[data["date"] < "2026-01-01"].reset_index(drop=True)
    test = data[data["date"] >= "2026-01-01"].reset_index(drop=True)
    print(f"v2 total={len(data)} train={len(train)} test={len(test)} leagues={data.league.nunique()}")
    print("train range", train.date.min(), train.date.max(), "| test range", test.date.min(), test.date.max())

    Xtr_raw, Xte_raw = train[features].values, test[features].values
    mu, sd = Xtr_raw.mean(axis=0), Xtr_raw.std(axis=0) + 1e-9
    Xtr, Xte = (Xtr_raw - mu) / sd, (Xte_raw - mu) / sd
    ytr, yte = train["y"].values, test["y"].values
    odds_te = test[["oddsH", "oddsD", "oddsA"]].values
    base_te = test[["pH", "pD", "pA"]].values

    val_mask = (train["date"] >= "2025-01-01").values
    best = None
    for lam in (1.0, 10.0, 100.0, 1000.0):
        W, b = train_logreg(Xtr[~val_mask], ytr[~val_mask], lam)
        P = softmax(Xtr[val_mask] @ W + b)
        ll = -np.log(np.clip(P[np.arange(val_mask.sum()), ytr[val_mask]], 1e-12, 1)).mean()
        print(f"lambda={lam}: val2025 logloss={ll:.4f}")
        if best is None or ll < best[1]:
            best = (lam, ll)
    lam = best[0]
    W, b = train_logreg(Xtr, ytr, lam)
    P_te = softmax(Xte @ W + b)
    test = test.assign(pred_pick=P_te.argmax(axis=1))

    names = {**LEAGUE_NAMES, **EXTRA_NAMES}
    per_league = []
    for code, g in data.groupby("league"):
        gt = test[test["league"] == code]
        idx = gt.index.values
        # test 已 reset_index，P_te 行号与 test 行号一致
        row = {"code": code, "name": names.get(code, code), "group": group_of(code),
               "total_n": int(len(g)), "train_n": int((g["date"] < "2026-01-01").sum()),
               "test_n": int(len(gt))}
        if len(gt) >= 30:
            pos = test.index.get_indexer(idx)
            m_base = metrics(base_te[pos], yte[pos], odds_te[pos], "base")
            m_mod = metrics(P_te[pos], yte[pos], odds_te[pos], "model")
            row.update({"base_logloss": m_base["logloss"], "model_logloss": m_mod["logloss"],
                        "base_acc": m_base["accuracy"], "model_acc": m_mod["accuracy"],
                        "base_pick_roi": m_base["pick_roi"], "model_pick_roi": m_mod["pick_roi"]})
        per_league.append(row)
    per_league.sort(key=lambda r: -r["total_n"])

    results = {
        "data": {"total": int(len(data)), "train_n": int(len(train)), "test_n": int(len(test)),
                 "leagues": int(data.league.nunique()),
                 "avg_payout_test": round(float(test["payout"].mean()), 4)},
        "lambda": lam,
        "baseline_test": metrics(base_te, yte, odds_te, "基线(去水概率)"),
        "model_test": metrics(P_te, yte, odds_te, "模型v2(逻辑回归+联赛分组)"),
        "calibration_baseline": calibration(base_te, yte),
        "calibration_model": calibration(P_te, yte),
        "per_league": per_league,
        "features": features,
        "coef": {f: [round(float(x), 4) for x in W[i]] for i, f in enumerate(features)},
        "intercept": [round(float(x), 4) for x in b],
        "feature_mean": {f: round(float(mu[i]), 6) for i, f in enumerate(features)},
        "feature_std": {f: round(float(sd[i]), 6) for i, f in enumerate(features)},
    }
    with open(os.path.join(BASE, "results_v2.json"), "w", encoding="utf-8") as fh:
        json.dump(results, fh, ensure_ascii=False, indent=2)
    print(json.dumps({k: results[k] for k in ("data", "baseline_test", "model_test")},
                     ensure_ascii=False, indent=2))
    for r in per_league:
        print(r)

if __name__ == "__main__":
    main()
