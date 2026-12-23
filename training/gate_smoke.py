#!/usr/bin/env python3
"""极简晋级门禁+冒烟（2026-12-21拍板，流程框架到此为止）。
门禁固定断言：竞彩真实已结算>=300场（目标300~500）+ 相对纯加法去水
按比赛日配对Bootstrap 95%CI严格>0 + 分月/分联赛窗口(n>=30)不劣化
(窗口平均增益>=-0.005)。输入逐场 dict: match_id,date,league,ll_cand,ll_base,settled,isPreCutoff。
2026-12-22评审④：match_id去重断言+独立比赛日>=30+结算/截点校验，
防同场复制凑样本误导门禁。
核心任务是面板稳跑攒真实竞彩样本，本脚本纯离线不接线上。"""
import random, collections, os
from datetime import datetime
HERE = os.path.dirname(os.path.abspath(__file__))

def devig_add(odds):
    if not odds: raise ValueError("空数据")
    if any((o is None or o <= 1) for o in odds): raise ValueError("赔率<=1脏行")
    inv = [1.0 / o for o in odds]; s = sum(inv)
    if 1.0 / s > 1: raise ValueError("payout>1脏行")
    adj = (s - 1) / len(inv)
    p = [max(0.005, v - adj) for v in inv]; t = sum(p)
    return [v / t for v in p]

def smoke():
    for bad in ([], [4.5, 4.5, 4.5], [0.9, 3.0, 3.0]):  # 空/payout=1.5/赔率<=1
        try: devig_add(bad); raise AssertionError("脏行未拦截 %s" % bad)
        except ValueError: pass
    p = devig_add([1.25, 5.5, 9.0])  # 深热门：加法去水不异常飙升
    mult = [1/1.25, 1/5.5, 1/9.0]; mult = [v / sum(mult) for v in mult]
    if not (all(0 < v < 1 for v in p) and abs(sum(p) - 1) < 1e-9):
        raise AssertionError("去水概率异常 %s" % p)
    if abs(p[0] - mult[0]) >= 0.05:
        raise AssertionError("深热门去水飙升 %s vs %s" % (p, mult))
    print("冒烟通过: 空数据报错/payout=1.5拦截/赔率<=1拦截/深热门1.25去水%.3f(乘法%.3f)" % (p[0], mult[0]))

def gate(rows, min_n=300, seed=20261221, min_days=30):
    if not rows: raise ValueError("空数据")
    for r in rows:
        for k in ("match_id", "date", "league", "ll_cand", "ll_base",
                  "settled", "isPreCutoff"):
            if r.get(k) is None: raise ValueError("门禁输入缺字段 %s" % k)
        # 严格布尔校验（2026-12-23评审⑤）：字符串"False"/0 不得蒙混
        if r["settled"] is not True: raise ValueError("未结算样本不得进门禁")
        if r["isPreCutoff"] is not True: raise ValueError("非停售前截点样本不得进门禁")
    ids = [str(r["match_id"]) for r in rows]
    if len(set(ids)) != len(ids):
        raise ValueError("重复match_id: %d行仅%d场独立比赛" % (len(ids), len(set(ids))))
    gain = [r["ll_base"] - r["ll_cand"] for r in rows]
    # 日期解析后按自然日分组（2026-12-23评审⑤）：同日多时间戳只算一天，
    # 解析失败直接报错，不按原始字符串凑独立比赛日
    def _day(v):
        t = str(v).strip()
        for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
            try: return datetime.strptime(t[:19], fmt).date().isoformat()
            except Exception: continue
        try: return datetime.fromisoformat(t.replace("Z", "+00:00")).date().isoformat()
        except Exception: raise ValueError("门禁日期无法解析: %r" % v)
    days_of = [_day(r["date"]) for r in rows]
    by_day = collections.defaultdict(list)
    for d, g in zip(days_of, gain): by_day[d].append(g)
    days = list(by_day); rng = random.Random(seed); boots = []
    for _ in range(2000):
        s = [g for d in (rng.choice(days) for _ in days) for g in by_day[d]]
        boots.append(sum(s) / len(s))
    boots.sort(); ci = (boots[50], boots[1949])
    bad_win = []
    for key in ("month", "league"):
        w = collections.defaultdict(list)
        for r, d, g in zip(rows, days_of, gain): w[d[:7] if key == "month" else r["league"]].append(g)
        bad_win += ["%s:%s n=%d gain=%.5f" % (key, k, len(v), sum(v)/len(v))
                    for k, v in w.items() if len(v) >= 30 and sum(v)/len(v) < -0.005]
    ok = len(rows) >= min_n and len(days) >= min_days and ci[0] > 0 and not bad_win
    print("门禁%s: n=%d 独立比赛日=%d 平均增益=%.5f 配对Bootstrap95%%CI=[%.5f,%.5f] 劣化窗口=%s"
          % ("通过" if ok else "不过", len(rows), len(days), sum(gain)/len(gain), ci[0], ci[1], bad_win[:5] or "无"))
    return ok

def v4b_oof_rows():
    """v4b四折滚动折外(OOF)逐场LL试跑：训<Y测Y，λ=1.0，基线=收盘
    加法去水。正式门禁须换竞彩真实已结算样本，此处只验判定方向。"""
    import sys; sys.path.insert(0, HERE)
    import numpy as np, train_v4 as tv
    data = tv.load_dataset(HERE); years, y = data["years"], data["y"]
    p_close, payout = tv.devig_add(data["close_odds"])
    p_open, _ = tv.devig_add(data["open_odds"])
    X = tv.design(p_close, payout, data["groups"], p_close - p_open)
    rows = []
    for yr in (2023, 2024, 2025, 2026):
        tr, te = years < yr, years == yr
        model = tv.fit(X[tr], p_close[tr], y[tr], 1.0)
        ll_c = tv.per_match_ll(tv.predict(model, X[te], p_close[te]), y[te])
        ll_b = tv.per_match_ll(p_close[te], y[te])
        rows += [{"match_id": "%s|%s|%s|%s" % (r["date"], r["league"], r["home"], r["away"]),
                  "date": r["date"], "league": r["league"],
                  "ll_cand": float(a), "ll_base": float(b),
                  "settled": True, "isPreCutoff": True}
                 for r, a, b in zip([data["rows"][i] for i in np.where(te)[0]], ll_c, ll_b)]
    return rows

if __name__ == "__main__":
    smoke()
    print("v4b试跑(四折OOF):"); gate(v4b_oof_rows())
