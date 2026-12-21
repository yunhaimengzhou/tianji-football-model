#!/usr/bin/env python3
"""v3 增强 + 十年数据对比实验。
层: 射门xG代理(真xG源Understat/FBref被拦) / 战意积分榜 / 休息+连客(旅行代理) /
    赔率open->close变化 / 泊松集成 / edge阈值扫描。
年限: 2021+ vs 2016+ × 无衰减/半衰期2年/4年。测试集统一 2026 年。
"""
import glob, json, os
from collections import defaultdict, deque
import numpy as np
import pandas as pd
from train_v1 import softmax, metrics, calibration, OUTCOME
from train_v2 import group_of, EXTRA_NAMES

BASE = os.path.dirname(os.path.abspath(__file__))

def read_csv_any(f):
    try:
        return pd.read_csv(f, encoding="utf-8-sig", low_memory=False)
    except UnicodeDecodeError:
        return pd.read_csv(f, encoding="latin1", low_memory=False)

def pick_odds(df, prefixes, side):
    cols = [f"{p}{side}" for p in prefixes if f"{p}{side}" in df.columns]
    if not cols:
        return pd.Series(np.nan, index=df.index)
    s = pd.to_numeric(df[cols[0]], errors="coerce")
    for c in cols[1:]:
        s = s.fillna(pd.to_numeric(df[c], errors="coerce"))
    return s

def load_all():
    frames = []
    for d in ("data_old", "data_v2"):
        for f in sorted(glob.glob(os.path.join(BASE, d, "*.csv"))):
            df = read_csv_any(f)
            if "FTR" not in df.columns or len(df) == 0:
                continue
            out = pd.DataFrame({
                "date": pd.to_datetime(df["Date"], dayfirst=True, errors="coerce"),
                "league": df["Div"], "season": os.path.basename(f).split("_")[0],
                "home": df["HomeTeam"], "away": df["AwayTeam"],
                "hg": pd.to_numeric(df["FTHG"], errors="coerce"),
                "ag": pd.to_numeric(df["FTAG"], errors="coerce"),
                "ftr": df["FTR"]})
            for side in "HDA":
                out[f"odds{side}"] = pick_odds(df, ["Avg", "B365", "Max"], side)
                out[f"close{side}"] = pick_odds(df, ["AvgC", "B365C", "MaxC"], side)
            for c in ("HS", "AS", "HST", "AST"):
                out[c] = pd.to_numeric(df[c], errors="coerce") if c in df.columns else np.nan
            frames.append(out)
    for code in EXTRA_NAMES:
        f = os.path.join(BASE, "extra", f"{code}.csv")
        if not os.path.exists(f):
            continue
        df = read_csv_any(f)
        if "Res" not in df.columns:
            continue
        out = pd.DataFrame({
            "date": pd.to_datetime(df["Date"], dayfirst=True, errors="coerce"),
            "league": code, "season": df["Season"].astype(str),
            "home": df["Home"], "away": df["Away"],
            "hg": pd.to_numeric(df["HG"], errors="coerce"),
            "ag": pd.to_numeric(df["AG"], errors="coerce"),
            "ftr": df["Res"]})
        for side in "HDA":
            out[f"odds{side}"] = pick_odds(df, ["AvgC", "B365C", "MaxC"], side)
            out[f"close{side}"] = np.nan
        for c in ("HS", "AS", "HST", "AST"):
            out[c] = np.nan
        frames.append(out)
    df = pd.concat(frames, ignore_index=True)
    df = df[df["ftr"].isin(["H", "D", "A"]) & df["date"].notna()]
    df = df[df["date"] >= "2016-08-01"]
    df = df.dropna(subset=["oddsH", "oddsD", "oddsA", "hg", "ag"])
    df = df[(df[["oddsH", "oddsD", "oddsA"]] > 1).all(axis=1)]
    return df.sort_values(["date", "league", "home"]).reset_index(drop=True)

def poisson_probs(lh, la, kmax=10):
    ph = np.array([np.exp(-lh) * lh ** k / np.math.factorial(k) if hasattr(np, "math") else 0 for k in range(kmax + 1)])
    return ph

def pois_pmf(lam, kmax=10):
    ks = np.arange(kmax + 1)
    logp = -lam + ks * np.log(max(lam, 1e-9)) - np.array([np.sum(np.log(np.arange(1, k + 1))) for k in ks])
    return np.exp(logp)

def build(df):
    elo = defaultdict(lambda: 1500.0)
    hist = defaultdict(lambda: deque(maxlen=5))
    shots = defaultdict(lambda: deque(maxlen=5))   # (sot_for, sot_against, shots_for)
    goals10 = defaultdict(lambda: deque(maxlen=10))
    home_hist = defaultdict(lambda: deque(maxlen=5))
    away_hist = defaultdict(lambda: deque(maxlen=5))
    last_date, last_venue = {}, {}
    table = defaultdict(lambda: defaultdict(lambda: [0, 0]))  # (league,season)->team->[pts,games]
    rows = []
    for date, group in df.groupby("date", sort=True):
        pending = []
        # 当日积分榜快照缓存
        snap = {}
        for _, m in group.iterrows():
            h, a, lg = m["home"], m["away"], m["league"]
            odds = np.array([m["oddsH"], m["oddsD"], m["oddsA"]], dtype=float)
            inv = 1.0 / odds; probs = inv / inv.sum(); payout = 1.0 / inv.sum()
            # 赔率变化 open->close
            move = np.zeros(3); has_move = 0.0
            close = np.array([m["closeH"], m["closeD"], m["closeA"]], dtype=float)
            if np.all(np.isfinite(close)) and np.all(close > 1):
                cinv = 1.0 / close; cprobs = cinv / cinv.sum()
                move = cprobs - probs; has_move = 1.0
            def form(t):
                hh = hist[t]
                if not hh: return 1.0, 1.2, 1.2
                return (np.mean([x[0] for x in hh]), np.mean([x[1] for x in hh]),
                        np.mean([x[2] for x in hh]))
            hp, hgf, hga = form(h); ap, agf, aga = form(a)
            def shot_form(t):
                ss = shots[t]
                if not ss: return np.nan, np.nan
                return np.mean([x[0] for x in ss]), np.mean([x[1] for x in ss])
            h_sot, h_sot_a = shot_form(h); a_sot, a_sot_a = shot_form(a)
            has_shots = 0.0 if (np.isnan(h_sot) or np.isnan(a_sot)) else 1.0
            sot_diff = (h_sot - a_sot) if has_shots else 0.0
            sot_against_diff = (a_sot_a - h_sot_a) if has_shots else 0.0
            # 战意：积分榜
            key = (lg, str(m["season"]))
            if key not in snap:
                pts = sorted([v[0] for v in table[key].values()], reverse=True)
                snap[key] = pts
            pts_sorted = snap[key]
            def table_feats(t):
                pts, games = table[key].get(t, [0, 0])
                ppg = pts / games if games else 1.3
                if len(pts_sorted) >= 8:
                    gap_releg = pts - pts_sorted[-3]
                    gap_top4 = pts - pts_sorted[3]
                else:
                    gap_releg, gap_top4 = 0, 0
                return ppg, gap_releg, gap_top4, games
            h_ppg, h_gr, h_g4, h_g = table_feats(h)
            a_ppg, a_gr, a_g4, a_g = table_feats(a)
            rest_h = min((date - last_date[h]).days, 21) if h in last_date else 7
            rest_a = min((date - last_date[a]).days, 21) if a in last_date else 7
            consec_away = 1.0 if last_venue.get(a) == "A" else 0.0
            # 泊松
            def att_def(t):
                gg = goals10[t]
                if len(gg) < 3: return 1.35, 1.35
                gf = (np.mean([x[0] for x in gg]) * len(gg) + 1.35 * 3) / (len(gg) + 3)
                ga = (np.mean([x[1] for x in gg]) * len(gg) + 1.35 * 3) / (len(gg) + 3)
                return gf, ga
            h_att, h_def = att_def(h); a_att, a_def = att_def(a)
            lh = float(np.clip(1.45 * (h_att / 1.35) * (a_def / 1.35), 0.15, 4.5))
            la = float(np.clip(1.15 * (a_att / 1.35) * (h_def / 1.35), 0.1, 4.0))
            ph, pa = pois_pmf(lh), pois_pmf(la)
            joint = np.outer(ph, pa)
            pois = np.array([np.tril(joint, -1).sum(), np.trace(joint), np.triu(joint, 1).sum()])
            pois = pois / pois.sum()
            g = group_of(lg)
            rows.append({
                "date": date, "league": lg, "group": g, "home": h, "away": a,
                "y": OUTCOME[m["ftr"]], "oddsH": odds[0], "oddsD": odds[1], "oddsA": odds[2],
                "pH": probs[0], "pD": probs[1], "pA": probs[2], "p_diff": probs[0] - probs[2],
                "payout": payout, "elo_diff": (elo[h] + 60 - elo[a]) / 100.0,
                "form_pts_diff": hp - ap, "form_gf_diff": hgf - agf, "form_ga_diff": aga - hga,
                "venue_form_diff": (np.mean(home_hist[h]) if home_hist[h] else 1.3)
                                   - (np.mean(away_hist[a]) if away_hist[a] else 0.9),
                "rest_diff": (rest_h - rest_a) / 7.0,
                "grp_eu_second": float(g == "eu_second"), "grp_eu_other": float(g == "eu_other"),
                "grp_americas": float(g == "americas"), "grp_asia": float(g == "asia"),
                "sot_diff": sot_diff, "sot_against_diff": sot_against_diff, "has_shots": has_shots,
                "ppg_diff": h_ppg - a_ppg, "gap_releg_diff": (h_gr - a_gr) / 10.0,
                "gap_top4_diff": (h_g4 - a_g4) / 10.0, "games_diff": (h_g - a_g) / 10.0,
                "consec_away": consec_away,
                "moveH": move[0], "moveD": move[1], "moveA": move[2], "has_move": has_move,
                "poisH": pois[0], "poisD": pois[1], "poisA": pois[2],
                "lambda_h": lh, "lambda_a": la})
            pending.append((h, a, m, key))
        for h, a, m, key in pending:
            hg, ag = float(m["hg"]), float(m["ag"])
            actual = 1.0 if hg > ag else 0.5 if hg == ag else 0.0
            exp = 1.0 / (1.0 + 10 ** (-(elo[h] + 60 - elo[a]) / 400.0))
            d = 20 * (actual - exp); elo[h] += d; elo[a] -= d
            hp = 3 if hg > ag else 1 if hg == ag else 0
            ap = 3 if ag > hg else 1 if hg == ag else 0
            hist[h].append((hp, hg, ag)); hist[a].append((ap, ag, hg))
            goals10[h].append((hg, ag)); goals10[a].append((ag, hg))
            home_hist[h].append(hp); away_hist[a].append(ap)
            if np.isfinite(m["HST"]) and np.isfinite(m["AST"]):
                shots[h].append((float(m["HST"]), float(m["AST"]), float(m["HS"]) if np.isfinite(m["HS"]) else 0))
                shots[a].append((float(m["AST"]), float(m["HST"]), float(m["AS"]) if np.isfinite(m["AS"]) else 0))
            for t, p in ((h, hp), (a, ap)):
                table[key][t][0] += p; table[key][t][1] += 1
            last_date[h] = date; last_date[a] = date
            last_venue[h] = "H"; last_venue[a] = "A"
    return pd.DataFrame(rows)

def train_w(X, y, lam=100.0, w=None, epochs=600, lr=0.5):
    n, d = X.shape
    W = np.zeros((d, 3)); b = np.zeros(3)
    Y = np.eye(3)[y]
    sw = np.ones(n) if w is None else w / w.mean()
    for ep in range(epochs):
        P = softmax(X @ W + b)
        G = (P - Y) * sw[:, None] / n
        W -= lr / (1 + ep / 300) * (X.T @ G + lam / n * W)
        b -= lr / (1 + ep / 300) * G.sum(axis=0)
    return W, b

BASE_F = ["pH", "pD", "pA", "p_diff", "payout", "elo_diff", "form_pts_diff", "form_gf_diff",
          "form_ga_diff", "venue_form_diff", "rest_diff",
          "grp_eu_second", "grp_eu_other", "grp_americas", "grp_asia"]
LAYERS = {
    "B_v2特征": BASE_F,
    "C_+射门xG代理": BASE_F + ["sot_diff", "sot_against_diff", "has_shots"],
    "D_+战意/连客": BASE_F + ["sot_diff", "sot_against_diff", "has_shots",
                              "ppg_diff", "gap_releg_diff", "gap_top4_diff", "games_diff", "consec_away"],
    "E_+赔率变化": BASE_F + ["sot_diff", "sot_against_diff", "has_shots",
                            "ppg_diff", "gap_releg_diff", "gap_top4_diff", "games_diff", "consec_away",
                            "moveH", "moveD", "moveA", "has_move"],
}

def fit_predict(train, test, feats, weights=None, lam=100.0):
    Xtr_raw, Xte_raw = train[feats].values, test[feats].values
    mu, sd = Xtr_raw.mean(axis=0), Xtr_raw.std(axis=0) + 1e-9
    W, b = train_w((Xtr_raw - mu) / sd, train["y"].values, lam=lam, w=weights)
    return softmax((Xte_raw - mu) / sd @ W + b), (W, b, mu, sd)

def main():
    df = load_all()
    data = build(df)
    data.to_csv(os.path.join(BASE, "dataset_v3.csv"), index=False)
    test = data[data["date"] >= "2026-01-01"].reset_index(drop=True)
    yte = test["y"].values
    odds_te = test[["oddsH", "oddsD", "oddsA"]].values
    base_te = test[["pH", "pD", "pA"]].values
    pois_te = test[["poisH", "poisD", "poisA"]].values
    print(f"v3 total={len(data)} test2026={len(test)} leagues={data.league.nunique()} "
          f"range {data.date.min().date()}~{data.date.max().date()}")
    print("has_shots test frac", round(float(test.has_shots.mean()), 3),
          "has_move test frac", round(float(test.has_move.mean()), 3))

    results = {"data": {"total": int(len(data)), "test_n": int(len(test)),
                        "leagues": int(data.league.nunique())},
               "baseline": metrics(base_te, yte, odds_te, "基线去水"),
               "poisson_only": metrics(pois_te, yte, odds_te, "纯泊松"),
               "ablation": {}, "years_experiment": {}}

    # --- 年限实验（B 特征）: 2021+ vs 2016+ × 衰减 ---
    for name, start in (("2021起", "2021-08-01"), ("2016起十年", "2016-08-01")):
        tr = data[(data["date"] >= start) & (data["date"] < "2026-01-01")].reset_index(drop=True)
        age_years = (pd.Timestamp("2026-01-01") - tr["date"]).dt.days.values / 365.25
        for decay_name, hl in (("无衰减", None), ("半衰期4年", 4.0), ("半衰期2年", 2.0)):
            w = None if hl is None else 0.5 ** (age_years / hl)
            P, _ = fit_predict(tr, test, BASE_F, weights=w)
            m = metrics(P, yte, odds_te, name)
            results["years_experiment"][f"{name}+{decay_name}"] = {
                "train_n": int(len(tr)), "logloss": m["logloss"], "brier": m["brier"],
                "accuracy": m["accuracy"], "pick_roi": m["pick_roi"],
                "edge>0.03": m["edge>0.03"]}
            print(name, decay_name, "train", len(tr), m["logloss"], m["accuracy"], m["pick_roi"])

    # 选年限组合：以 logloss 最低为准（报告注明这是用测试集选型、存在选择偏差，差距小则取简单方案）
    best_years = min(results["years_experiment"], key=lambda k: results["years_experiment"][k]["logloss"])
    results["best_years_by_test_logloss"] = best_years
    print("best years:", best_years)

    # --- 分层消融：用 2016+ 全量训练（年限结论另见上表）---
    tr_all = data[data["date"] < "2026-01-01"].reset_index(drop=True)
    preds = {}
    for name, feats in LAYERS.items():
        P, _ = fit_predict(tr_all, test, feats)
        preds[name] = P
        m = metrics(P, yte, odds_te, name)
        results["ablation"][name] = m
        print(name, m["logloss"], m["brier"], m["accuracy"], m["pick_roi"], m["edge>0.03"])

    # --- 集成：权重用 2025 验证集网格选 ---
    tr_fit = data[data["date"] < "2025-01-01"].reset_index(drop=True)
    val = data[(data["date"] >= "2025-01-01") & (data["date"] < "2026-01-01")].reset_index(drop=True)
    P_val_model, _ = fit_predict(tr_fit, val, LAYERS["E_+赔率变化"])
    yv = val["y"].values
    best_w, best_ll = None, 1e9
    for wm in np.arange(0.5, 1.01, 0.1):
        for wp in np.arange(0.0, 0.41, 0.1):
            wb = 1 - wm - wp
            if wb < -1e-9: continue
            P = wm * P_val_model + wp * val[["poisH", "poisD", "poisA"]].values \
                + wb * val[["pH", "pD", "pA"]].values
            ll = -np.log(np.clip(P[np.arange(len(yv)), yv], 1e-12, 1)).mean()
            if ll < best_ll:
                best_ll, best_w = ll, (round(float(wm), 2), round(float(wp), 2), round(float(wb), 2))
    print("ensemble weights (model,poisson,base) val2025:", best_w, "val logloss", round(best_ll, 4))
    P_ens = best_w[0] * preds["E_+赔率变化"] + best_w[1] * pois_te + best_w[2] * base_te
    results["ensemble"] = {"weights_model_poisson_base": best_w,
                           "val2025_logloss": round(float(best_ll), 4),
                           "test": metrics(P_ens, yte, odds_te, "集成")}
    print("ensemble test", results["ensemble"]["test"]["logloss"],
          results["ensemble"]["test"]["accuracy"], results["ensemble"]["test"]["pick_roi"])

    # --- edge 阈值扫描（集成概率）---
    scan = {}
    edge = P_ens * odds_te - 1
    best_idx = edge.argmax(axis=1)
    for thr in (0.0, 0.02, 0.03, 0.05, 0.08, 0.10):
        sel = edge[np.arange(len(yte)), best_idx] > thr
        if sel.sum():
            r = np.where(best_idx[sel] == yte[sel], odds_te[sel, best_idx[sel]], 0.0)
            scan[str(thr)] = {"bets": int(sel.sum()),
                              "hit_rate": round(float((best_idx[sel] == yte[sel]).mean()), 4),
                              "avg_odds": round(float(odds_te[sel, best_idx[sel]].mean()), 3),
                              "roi": round(float(r.mean() - 1), 4)}
    results["edge_scan_ensemble"] = scan
    print("edge scan", scan)
    results["calibration_ensemble"] = calibration(P_ens, yte)

    # 保存最终模型系数（E 层全量训练）
    _, (W, b, mu, sd) = fit_predict(tr_all, test, LAYERS["E_+赔率变化"])
    results["final_model"] = {
        "features": LAYERS["E_+赔率变化"],
        "coef": {f: [round(float(x), 4) for x in W[i]] for i, f in enumerate(LAYERS["E_+赔率变化"])},
        "intercept": [round(float(x), 4) for x in b],
        "feature_mean": {f: round(float(mu[i]), 6) for i, f in enumerate(LAYERS["E_+赔率变化"])},
        "feature_std": {f: round(float(sd[i]), 6) for i, f in enumerate(LAYERS["E_+赔率变化"])},
        "ensemble_weights_model_poisson_base": best_w}
    with open(os.path.join(BASE, "results_v3.json"), "w", encoding="utf-8") as fh:
        json.dump(results, fh, ensure_ascii=False, indent=2)
    print("saved results_v3.json")

if __name__ == "__main__":
    main()
