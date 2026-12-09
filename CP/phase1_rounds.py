#!/usr/bin/env python3
"""Phase 1: Splight の不能差分が CP モデルで見つかる最大ラウンド数を探す。

r = rmin, rmin+1, ... について Splight_ID.mzn を入出力自由 (活性数の上限つき) で解く。
  SAT   : r ラウンドの不能差分が見つかった (解が 1 つの不能差分)
  UNSAT : このモデル (決定的伝搬 + 中間矛盾) では r ラウンドの不能差分は無い
UNSAT になった直前の r がモデルで得られる最長の不能差分。
--all を付けると各 r で解をすべて列挙する (CP-SAT の -a)。

例:
  python3 phase1_rounds.py --mode nibble                 # 切詰, 活性ニブル 1 個ずつ
  python3 phase1_rounds.py --mode bit --all --json p1_bit.json
  python3 phase1_rounds.py --mode nibble --max-in 2 --max-out 2
  python3 phase1_rounds.py --mode nibble --bw            # SAND 型ビット単位 {0,1,?} のみ
  python3 phase1_rounds.py --mode nibble --split both    # 中間ニブルの場合分けも使う

--split: none (既定。SAND と同じ純粋な miss-in-the-middle) / fw / bw / both。
  場合分けなしで UNSAT のとき, 前方 (fw) → 後方 (bw) の場合分けモデルを順に試す。
"""
import argparse
import json

import mzn_common as mc


def summarize(sol, mode):
    din, dout = mc.parse_boundary(sol)
    ip, op = mc.active_positions(din, mode), mc.active_positions(dout, mode)
    name = mc.bit_name if mode == "bit" else mc.nib_name
    d = {"in_pos": ip, "out_pos": op,
         "in_name": [name(p) for p in ip], "out_name": [name(p) for p in op]}
    if mode == "bit":
        d["in"] = list(mc.states_to_words(din))
        d["out"] = list(mc.states_to_words(dout))
    return d


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mode", choices=("bit", "nibble"), default="nibble")
    ap.add_argument("--rmin", type=int, default=5)
    ap.add_argument("--rmax", type=int, default=14)
    ap.add_argument("--max-in", type=int, default=1, help="入力の活性数上限 (bit: 重み, nibble: ニブル数)")
    ap.add_argument("--max-out", type=int, default=1)
    ap.add_argument("--bw", action="store_true", help="SAND 型のビット単位 {0,1,?} 領域で解く")
    ap.add_argument("--all", action="store_true", help="各ラウンドで全解を列挙する")
    ap.add_argument("--split", choices=("none", "fw", "bw", "both"), default="none")
    ap.add_argument("--solver", default="gecode")
    ap.add_argument("--parallel", type=int, default=1)
    ap.add_argument("--time-limit", type=float, default=0, help="1 回あたり秒 (0: なし)")
    ap.add_argument("--minizinc", default=None)
    ap.add_argument("--json", default=None)
    ap.add_argument("--show", type=int, default=1, help="表示する解の数")
    args = ap.parse_args()

    mz = mc.find_minizinc(args.minizinc)
    mode_id = 1 if args.mode == "bit" else 2
    print(f"[Phase 1] mode={args.mode} domain={'bw' if args.bw else 'nz'} "
          f"max_in={args.max_in} max_out={args.max_out} split={args.split} solver={args.solver}")
    log = []
    best = None
    for r in range(args.rmin, args.rmax + 1):
        params = {"RND": r, "MODE": mode_id, "NZ": not args.bw,
                  "MAXIN": args.max_in, "MAXOUT": args.max_out}
        st, method, sols, out, err, dt, cmd = mc.run_with_split(
            mz, params, split=args.split, solver=args.solver, parallel=args.parallel,
            time_limit=args.time_limit, all_solutions=args.all)
        ids = [summarize(s, args.mode) for s in sols]
        cnt = f"{len(ids)} 個" if args.all and st == mc.STATUS_SAT else ""
        how = f"[{method}]" if st == mc.STATUS_SAT else ""
        print(f"  r={r:2d}: {st:8s} {cnt:>8s} {how:10s} ({dt:.1f} s)")
        if st == mc.STATUS_ERROR:
            print(err)
            break
        log.append({"rounds": r, "status": st, "method": method, "time": round(dt, 2), "count": len(ids),
                    "complete": args.all and "==========" in out, "ids": ids})
        if st == mc.STATUS_SAT:
            best = (r, sols, ids)
        if st != mc.STATUS_SAT:
            break

    if best:
        r, sols, ids = best
        print(f"\n==> CP モデルで得られた最長の不能差分: {r} ラウンド ({args.mode})")
        for s, d in list(zip(sols, ids))[:args.show]:
            print(f"    {d['in_name']} -/-> {d['out_name']}")
            print("    " + s.replace("\n", "\n    "))
        if args.all and len(ids) > args.show:
            print(f"    ... 全 {len(ids)} 個 (--json で保存)")
    if args.json:
        with open(args.json, "w") as f:
            json.dump({"cipher": "Splight", "type": "impossible_differential", "method": "CP",
                       "phase": 1, "mode": args.mode, "domain": "bw" if args.bw else "nz",
                       "max_in": args.max_in, "max_out": args.max_out, "split": args.split,
                       "solver": args.solver, "results": log}, f, indent=1)
        print(f"saved -> {args.json}")


if __name__ == "__main__":
    main()
