#!/usr/bin/env python3
"""Phase 2: 入力位置 i と出力位置 j を固定して Splight_ID.mzn を全組合せ実行する。

SAND の Phase 2 (SAND_64_subprocess_with_i_and_j.py) と同じく, (i, j) ごとに MiniZinc を
呼び, SAT (不能差分) / UNSAT / UNKNOWN / ERROR を記録する。

  --mode bit    : i, j = 0..63, 入力・出力とも 1 ビットだけ活性の厳密差分 (4096 組)
  --mode nibble : i, j = 0..15, 入力・出力とも 1 ニブルだけ活性 (値は任意の非零)
                  の切詰差分 (256 組。論文 Sect. V-C と同じ「16 x 16 の単位ベクトル」)

出力 (--outdir):
  result/output_r{R}_{mode}_i{i}_j{j}.txt  各実行の標準出力 (--keep-all でない限り SAT のみ)
  results_summary_r{R}_{mode}.csv          (i, j, status, time)
  ids_r{R}_{mode}.json                     見つかった不能差分の一覧
  impossible_matrix_r{R}_{mode}.txt        i x j の表 (X = 不能差分)

--split (既定 both): 各 (i, j) で, まず場合分けなし (SAND と同じ純粋な miss-in-the-middle),
  UNSAT なら前方の場合分け, さらに UNSAT なら後方の場合分けを試す。none で場合分けなし。
  どの方法で示せたかは CSV / JSON の method 列 (base / split-fw / split-bw) に残る。

例:
  python3 phase2_scan.py --mode nibble -r 11
  python3 phase2_scan.py --mode bit -r 11 --workers 16
  python3 phase2_scan.py --mode bit -r 11 --split none
"""
import argparse
import concurrent.futures
import json
import os
import time

import mzn_common as mc


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-r", "--rounds", type=int, required=True)
    ap.add_argument("--mode", choices=("bit", "nibble"), default="nibble")
    ap.add_argument("--bw", action="store_true", help="SAND 型のビット単位 {0,1,?} 領域で解く")
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--parallel", type=int, default=1, help="MiniZinc 1 回あたりのスレッド数")
    ap.add_argument("--split", choices=("none", "fw", "bw", "both"), default="both")
    ap.add_argument("--solver", default="gecode")
    ap.add_argument("--time-limit", type=float, default=0, help="1 回あたり秒 (0: なし)")
    ap.add_argument("--minizinc", default=None)
    ap.add_argument("--outdir", default="results")
    ap.add_argument("--keep-all", action="store_true", help="UNSAT の出力も保存する")
    args = ap.parse_args()

    mz = mc.find_minizinc(args.minizinc)
    mc.ensure_tables()
    N = 64 if args.mode == "bit" else 16
    name = mc.bit_name if args.mode == "bit" else mc.nib_name
    tag = f"r{args.rounds}_{args.mode}" + ("_bw" if args.bw else "") + f"_split-{args.split}"
    resdir = os.path.join(args.outdir, "result")
    os.makedirs(resdir, exist_ok=True)

    def job(i, j):
        params = {"RND": args.rounds, "MODE": 1 if args.mode == "bit" else 2,
                  "NZ": not args.bw, "INPOS": i, "OUTPOS": j}
        st, method, sols, out, err, dt, cmd = mc.run_with_split(
            mz, params, split=args.split, solver=args.solver, parallel=args.parallel,
            time_limit=args.time_limit)
        if st != mc.STATUS_UNSAT or args.keep_all:
            with open(os.path.join(resdir, f"output_{tag}_i{i}_j{j}.txt"), "w") as f:
                f.write(f"i = {i} ({name(i)}), j = {j} ({name(j)})\nStatus: {st} ({method})\n"
                        f"Elapsed: {dt:.2f}s\nCommand: {cmd}\n" + "-" * 78 + "\n")
                f.write(out + "\nSTDERR:\n" + err)
        return i, j, st, dt, (sols[0] if sols else ""), method

    pairs = [(i, j) for i in range(N) for j in range(N)]
    print(f"[Phase 2] {args.rounds} ラウンド, mode={args.mode}, domain={'bw' if args.bw else 'nz'}, "
          f"split={args.split}, solver={args.solver}: "
          f"{len(pairs)} 組を {args.workers} 並列で実行")
    t0 = time.time()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(job, i, j) for i, j in pairs]
        for k, fu in enumerate(concurrent.futures.as_completed(futs), 1):
            i, j, st, dt, sol, method = fu.result()
            results.append((i, j, st, dt, sol, method))
            if st == mc.STATUS_SAT:
                print(f"  ✓ {name(i):>6} -/-> {name(j):<6} [{method}] ({dt:.2f}s)")
            elif st != mc.STATUS_UNSAT:
                print(f"  ✗ i={i} j={j}: {st}")
            if k % max(1, len(pairs) // 10) == 0:
                print(f"  progress {k}/{len(pairs)} ({time.time() - t0:.0f}s)")
    total = time.time() - t0
    results.sort()

    by = {s: [r for r in results if r[2] == s]
          for s in (mc.STATUS_SAT, mc.STATUS_UNSAT, mc.STATUS_UNKNOWN, mc.STATUS_ERROR)}
    print("\n" + "=" * 78)
    print(f"合計 {total:.1f} s,  " + ",  ".join(f"{s}: {len(v)}" for s, v in by.items()))
    print(f"==> {args.rounds} ラウンドの不能差分 ({args.mode}): {len(by['SAT'])} / {len(pairs)}")
    for m in ("base", "split-fw", "split-bw"):
        n = sum(1 for r in by["SAT"] if r[5] == m)
        if n:
            print(f"      {m:9s}: {n}")

    with open(os.path.join(args.outdir, f"results_summary_{tag}.csv"), "w") as f:
        f.write("i,j,in,out,status,method,elapsed\n")
        for i, j, st, dt, _, method in results:
            f.write(f"{i},{j},{name(i)},{name(j)},{st},{method if st == mc.STATUS_SAT else ''},{dt:.2f}\n")

    ids = []
    for i, j, st, dt, sol, method in by["SAT"]:
        d = {"i": i, "j": j, "in_name": name(i), "out_name": name(j), "method": method}
        if args.mode == "bit":
            d["in"] = list(mc.bit_to_words(i))
            d["out"] = list(mc.bit_to_words(j))
        d["clashes"] = [l.strip() for l in sol.splitlines()
                        if l.strip().startswith("round ") or l.startswith("split(")]
        ids.append(d)
    with open(os.path.join(args.outdir, f"ids_{tag}.json"), "w") as f:
        json.dump({"cipher": "Splight", "type": "impossible_differential", "method": "CP",
                   "phase": 2, "mode": args.mode, "domain": "bw" if args.bw else "nz",
                   "rounds": args.rounds, "split": args.split, "solver": args.solver, "count": len(ids),
                   "unfinished": [[i, j, st] for i, j, st, _, _, _ in by["UNKNOWN"] + by["ERROR"]],
                   "pairs": ids}, f, indent=1)

    with open(os.path.join(args.outdir, f"impossible_matrix_{tag}.txt"), "w") as f:
        f.write(f"Splight {args.rounds} ラウンド不能差分 ({args.mode}); 行 = 入力位置 i, 列 = 出力位置 j\n"
                "B = 不能差分 (場合分けなし), F/W = 前方/後方の場合分けで不能差分, "
                ". = 見つからず (UNSAT), ? = UNKNOWN/ERROR\n")
        mark = {mc.STATUS_SAT: "X", mc.STATUS_UNSAT: "."}
        letter = {"base": "B", "split-fw": "F", "split-bw": "W"}
        grid = {(i, j): (letter[m] if st == mc.STATUS_SAT else mark.get(st, "?"))
                for i, j, st, _, _, m in results}
        for i in range(N):
            f.write(f"{name(i):>6} " + "".join(grid[(i, j)] for j in range(N)) + "\n")
    print(f"saved -> {args.outdir}/ (results_summary_{tag}.csv, ids_{tag}.json, impossible_matrix_{tag}.txt)")


if __name__ == "__main__":
    main()
