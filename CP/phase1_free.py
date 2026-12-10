#!/usr/bin/env python3
"""Phase 1 (free boundary): 入力・出力差分に活性数の制約を課さず, 「平文差分が非零」かつ
「暗号文差分が非零」だけを条件に Splight の不能差分を CP で探す (SAND Phase1 と同じ設定)。
境界のニブルは 27 状態を自由に取れ, いずれかのニブルが非零確定であればよい (MODE=3)。
例: python3 phase1_free.py --rmin 9 --rmax 13 --split both --time-limit 3600
"""
import argparse
import json
import mzn_common as mc

ap = argparse.ArgumentParser()
ap.add_argument("--rmin", type=int, default=5)
ap.add_argument("--rmax", type=int, default=14)
ap.add_argument("--split", choices=("none", "fw", "bw", "both"), default="none")
ap.add_argument("--solver", default="gecode")
ap.add_argument("--parallel", type=int, default=1)
ap.add_argument("--time-limit", type=float, default=0)
ap.add_argument("--json", default=None)
a = ap.parse_args()
mz = mc.find_minizinc(None)
log = []
for r in range(a.rmin, a.rmax + 1):
    st, method, sols, out, err, dt, cmd = mc.run_with_split(
        mz, {"RND": r, "MODE": 3, "NZ": True, "MAXIN": 64, "MAXOUT": 64},
        split=a.split, solver=a.solver, parallel=a.parallel, time_limit=a.time_limit, all_solutions=False)
    print(f"r={r:2d}: {st:8s} [{method}] ({dt:.1f} s)", flush=True)
    if st == mc.STATUS_ERROR:
        print(err); break
    if sols:
        for line in sols[0].splitlines():
            if line.startswith(("IN :", "OUT:")):
                print("   ", line)
    log.append({"rounds": r, "status": st, "method": method, "time": round(dt, 1),
                "sol": sols[0] if sols else None})
    if st != mc.STATUS_SAT:
        break
if a.json:
    json.dump({"mode": "free", "split": a.split, "results": log}, open(a.json, "w"), indent=1)
