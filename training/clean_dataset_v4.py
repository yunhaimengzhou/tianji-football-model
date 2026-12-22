#!/usr/bin/env python3
"""生成 dataset_v4_clean.csv（2026-12-22补齐复现链）。

输入 dataset_v3.csv（125,863行），清洗规则：
1. 剔除 payout>1 的脏行（21行，赔率录入错误）；
2. 剔除 payout<0.80 的异常低返还率行（1行，2020-11-05 USA 0.68）；
   共剔22行，余125,841行。
3. pH/pD/pA 按加法去水重算（与线上 devig 同口径），p_diff=pH-pA；
   原乘法去水概率保留为 pH_mult/pD_mult/pA_mult；
4. pCloseH/D/A = 乘法去水开盘概率 + 存储 move（has_move 行），
   即乘法口径收盘概率；无 move 行留空。
用法: python3 clean_dataset_v4.py [--in dataset_v3.csv] [--out dataset_v4_clean.csv]
"""
import argparse, csv, sys

def devig_add(odds):
    inv = [1.0 / o for o in odds]; s = sum(inv)
    adj = (s - 1.0) / 3.0
    p = [max(0.005, v - adj) for v in inv]; t = sum(p)
    return [v / t for v in p]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--in", dest="inp", default="dataset_v3.csv")
    ap.add_argument("--out", default="dataset_v4_clean.csv")
    a = ap.parse_args()
    with open(a.inp, encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f)); fields = list(rows[0].keys())
    kept, dropped = [], 0
    for r in rows:
        payout = float(r["payout"])
        if payout > 1.0 or payout < 0.80:
            dropped += 1; continue
        odds = [float(r[k]) for k in ("oddsH", "oddsD", "oddsA")]
        p = devig_add(odds)
        r["pH_mult"], r["pD_mult"], r["pA_mult"] = (
            "%.10f" % float(r[k]) for k in ("pH", "pD", "pA"))
        r["pH"], r["pD"], r["pA"] = ("%.10f" % v for v in p)
        r["p_diff"] = "%.10f" % (p[0] - p[2])
        if float(r["has_move"]) > 0:
            for pk, mk, ck in (("pH_mult", "moveH", "pCloseH"),
                               ("pD_mult", "moveD", "pCloseD"),
                               ("pA_mult", "moveA", "pCloseA")):
                r[ck] = "%.10f" % (float(r[pk]) + float(r[mk]))
        else:
            r["pCloseH"] = r["pCloseD"] = r["pCloseA"] = ""
        kept.append(r)
    out_fields = fields + ["pH_mult", "pD_mult", "pA_mult",
                           "pCloseH", "pCloseD", "pCloseA"]
    with open(a.out, "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=out_fields); w.writeheader()
        w.writerows(kept)
    print("输入 %d 行，剔除 %d 行，输出 %d 行 -> %s"
          % (len(rows), dropped, len(kept), a.out))

if __name__ == "__main__":
    main()
