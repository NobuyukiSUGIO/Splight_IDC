#!/usr/bin/env python3
"""Splight 不能差分 (SAT, 厳密 DDT モデル) — 境界差分の重みを緩めた探索。
入力・出力差分が非零でハミング重み <= W の全組 (alpha, beta) を, 各 r で UNSAT 判定する。
(厳密モデルでは「任意の非零境界」は 2QBF になるため, 重み上限 W で有限化している。)
使い方: python idc_free.py -r 12 -w 2 [--jobs 16] [--json out.json]"""
import argparse, itertools, json, time, os, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import splight_idc as S

def diffs(w):
    out = []
    for k in range(1, w + 1):
        for bits in itertools.combinations(range(64), k):
            v = 0
            for b in bits: v |= 1 << b
            out.append(((v >> 32) & 0xFFFFFFFF, v & 0xFFFFFFFF))
    return out

_m = None
def init(r):
    global _m
    _m = S.IDModel(r)

def work(args):
    chunk, outs = args
    res = []
    for (a, b) in chunk:
        for (c, d) in outs:
            if _m.impossible_bits(a, b, c, d):
                res.append([a, b, c, d])
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-r", type=int, required=True)
    ap.add_argument("-w", type=int, default=2)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--json")
    a = ap.parse_args()
    D = diffs(a.w)
    n = len(D); t0 = time.time()
    chunks = [(D[i::a.jobs * 8], D) for i in range(a.jobs * 8)]
    found = []
    with Pool(a.jobs, initializer=init, initargs=(a.r,)) as p:
        for r in p.imap_unordered(work, chunks):
            found += r
    print(f"r={a.r} w<={a.w}: {n}x{n}={n*n} pairs, impossible={len(found)} ({time.time()-t0:.0f}s)")
    if a.json:
        json.dump({"rounds": a.r, "maxw": a.w, "count": len(found), "pairs": found}, open(a.json, "w"))
if __name__ == "__main__":
    main()
