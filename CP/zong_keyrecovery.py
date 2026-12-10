#!/usr/bin/env python3
"""Zong et al. (ToSC 2021) 型: 鍵回復に有利な不能差分の選択 (bit 単位)。

発見した 64 個のビット単位 11R 不能差分 (results/ids_r11_bit_split-both.json) それぞれについて,
付加ラウンドの差分集合をビット単位の抽象領域 (abstract_ref.Abstract: {0,1,?}^4 + 非零) で伝搬し,
  |Δ|   = Σ_nibble log2 |差分集合|   (自由ビット数)
  c     = Σ_round (|Δ| の増加)        (端点は厳密ビット: 0 bit)
  k     = 4 × Σ_round (M 層の出力が非零の可能性があるニブル数)   (必要な丸鍵)
を数え, Boura 式 (自由な N, boura_exact と同じ) で T を最小化して不能差分を比較する。
基準としてニブル単位 (truncated, 4×活性ニブル) の値も出す。
"""
import math, sys, json, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "..", "SAT", "IDC"))
import abstract_ref as ar
A = ar.Abstract("nz")
N_BLK, KB, RD = 64, 128, 11

def add(*xs):
    m = max(xs); return m + math.log2(sum(2 ** (x - m) for x in xs))

def bits(sets):
    return sum(math.log2(len(s)) for s in sets)

def side_in(dl, dr, rin, L=None, R=None):
    """ΔX を rin ラウンド後退 (端点側から累積した自由ビット列, 鍵ビット列)。"""
    if L is None: L, R = ar.words_boundary(dl, dr)
    # 鍵: r ラウンド目 (端点から数えて r 番目) の M 層
    free, keys = [], []
    for r in range(1, rin + 1):
        st = A.backward(L, R, r)
        free.append(bits(st[0]["L"]) + bits(st[0]["R"]))
        keys.append(4 * sum(1 for s in st[0]["M"] if s != ar.ZERO))
    return free, keys

def side_out(dl, dr, rout, L=None, R=None):
    if L is None: L, R = ar.words_boundary(dl, dr)
    free, keys = [], []
    for r in range(1, rout + 1):
        st = A.forward(L, R, r)
        free.append(bits(st[r]["L"]) + bits(st[r]["R"]))
        keys.append(4 * sum(1 for s in st[r - 1]["M"] if s != ar.ZERO))
    return free, keys

def params(fin, kin, fout, kout, e=0.0):
    din, dout = fin[-1], fout[-1]
    c = din + dout - e                 # e: 端点の自由ビット (厳密ビットなら 0)
    k = sum(kin) + sum(kout)
    return c, k, din, dout

def T_opt(c, k, din, dout, rin, rout, cap=64.0):
    cpe = math.log2((rin + rout) / (rin + RD + rout))
    best = None
    s = -8.0
    while s < 14:
        N = c + s
        cn = max(min(0.5 * (N + N_BLK + 1 - d) for d in (din, dout)), N + N_BLK + 1 - din - dout)
        pk = -(2 ** s) / math.log(2)
        t = add(cn, add(N, k + N - c) + cpe, KB + pk)
        if cn <= cap and (best is None or t < best[0]):
            best = (t, cn, N)
        s += 0.01
    return best

if __name__ == "__main__":
    d = json.load(open(os.path.join(HERE, "results", "ids_r11_bit_split-both.json")))
    # 基準: ニブル単位の truncated 不能差分 R[3] -/-> L[2] (端点 = 非零ニブル, 15 値)
    nz = ar.NZ
    print("基準 (ニブル単位 truncated R[3]->L[2], 同じ集合ベースの数え方):")
    for rin, rout in [(4, 2), (3, 3), (2, 4)]:
        Li, Ri = ar.nib_boundary(11, "nz")        # R[3] = nibble 8+3
        Lo, Ro = ar.nib_boundary(2, "nz")         # L[2]
        fi, ki = side_in(0, 0, rin, Li, Ri); fo, ko = side_out(0, 0, rout, Lo, Ro)
        e = 2 * math.log2(15)
        c, k, di, do = params(fi, ki, fo, ko, e)
        t = T_opt(c, k, di, do, rin, rout)
        print("  (%d,%d): c=%.1f k=%d |Din|=%.1f |Dout|=%.1f  D=%.1f T=%.1f logM=%.1f" % (rin, rout, c, k, di, do, t[1], t[0], t[2]))
    allocs = [(4, 2), (3, 3), (2, 4), (3, 2), (4, 1), (2, 3)]
    for rin, rout in allocs:
        rows = []
        for p in d["pairs"]:
            fi, ki = side_in(p["in"][0], p["in"][1], rin)
            fo, ko = side_out(p["out"][0], p["out"][1], rout)
            c, k, di, do = params(fi, ki, fo, ko)
            t = T_opt(c, k, di, do, rin, rout)
            rows.append((t[0], c, k, di, do, t[1], t[2], p["in_name"], p["out_name"]))
        rows.sort()
        print(f"--- rin={rin} rout={rout} (R={rin+RD+rout}) : 64 個中 best / worst T")
        for r in (rows[0], rows[-1]):
            print("  T=%.1f  c=%.1f k=%d |Din|=%.1f |Dout|=%.1f  D=%.1f logM=%.1f  %s -/-> %s" % r)
        print("  distinct T values:", sorted({round(r[0], 1) for r in rows}))
