#!/usr/bin/env python3
"""轻量数据质量监控（离线）：统计快照/信号/账本的缺失率、重复率、
错配率与采集成功率。用法:
  python3 data_quality.py --data-dir /opt/football-panel/data
只读统计，不改任何文件。面板 /api/panel 的 dataQuality 字段为实时版。"""
import argparse, collections, json, os

def load_jsonl(path):
    rows, bad = [], 0
    if not os.path.exists(path): return rows, bad
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line: continue
            try: rows.append(json.loads(line))
            except Exception: bad += 1
    return rows, bad

def rate(n, d): return round(n / d, 4) if d else None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", default="data")
    a = ap.parse_args()
    snap, snap_bad = load_jsonl(os.path.join(a.data_dir, "snapshots.jsonl"))
    sig, sig_bad = load_jsonl(os.path.join(a.data_dir, "signals.jsonl"))
    ledger = []
    lp = os.path.join(a.data_dir, "ledger.json")
    if os.path.exists(lp):
        with open(lp, encoding="utf-8") as f: ledger = json.load(f)
    # 真实采集成功率（2026-12-23评审④）：读 build_panel 落盘的
    # collect_stats.jsonl 尝试/成功计数；无记录如实 None，不拿解析率冒充
    collect, _cbad = load_jsonl(os.path.join(a.data_dir, "collect_stats.jsonl"))
    _att = sum(int(r.get("attempts") or 0) for r in collect)
    _suc = sum(int(r.get("successes") or 0) for r in collect)
    snap_keys = [(r.get("fetchedAt"), r.get("id")) for r in snap]
    sig_keys = [(r.get("fetchedAt"), r.get("id")) for r in sig]
    espn_ids = [str(e["espnId"]) for e in ledger if e.get("espnId")]
    settled = [e for e in ledger if e.get("result") in ("命中", "未中")]
    out = {
        "snapshots": {"rows": len(snap), "badLines": snap_bad,
            "dupRate": rate(len(snap_keys) - len(set(snap_keys)), len(snap_keys)),
            "oddsIncompleteRate": rate(sum(1 for r in snap if len([v for v in (r.get("odds") or {}).values() if v and v > 1]) < 3), len(snap)),
            "preCutoffRate": rate(sum(1 for r in snap if r.get("isPreCutoff")), len(snap))},
        "signals": {"rows": len(sig), "badLines": sig_bad,
            "dupRate": rate(len(sig_keys) - len(set(sig_keys)), len(sig_keys))},
        "ledger": {"total": len(ledger), "settled": len(settled),
            "dupEspnIdRate": rate(len(espn_ids) - len(set(espn_ids)), len(espn_ids)),
            "settledNoEspnId": sum(1 for e in settled if not e.get("espnId"))},
        "collectAttempts": _att, "collectSuccesses": _suc,
        "collectSuccessRate": rate(_suc, _att),
        "snapshotParseRate": rate(len(snap) + len(sig),
                                  len(snap) + len(sig) + snap_bad + sig_bad),
    }
    print(json.dumps(out, ensure_ascii=False, indent=1))

if __name__ == "__main__":
    main()
