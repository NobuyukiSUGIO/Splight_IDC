"""Boura et al. (Asiacrypt 2014) の式をそのまま用いた Splight 鍵回復攻撃の評価。

  p_k = (1-2^-c)^N ~ exp(-N/2^c)                       (誤鍵が N 対を生き残る確率)
  C_N = max{ min_Δ sqrt(N 2^(n+1-|Δ|)), N 2^(n+1-|Din|-|Dout|) }
  T   = ( C_N + (N + 2^|kin∪kout| N/2^c) C'_E + 2^|K| p_k ) C_E
N は固定 (N_min, p_k=1/2) ではなく N=2^(c+s) を自由変数として T を最小化する (p_k=exp(-2^s) を厳密に使用)。
c, k, |Δ| は idc_attack_optimized.per_round (ニブル伝搬) から得る。
"""
import math
import idc_attack_optimized as o

n, K, RD = o.N_BLK, o.K_BITS, o.R_D
add = o.add

def evaluate(rin, rout, cap=63.0):
    cl, din = o.per_round("in", rin)
    ol, dout = o.per_round("out", rout)
    c = sum(x for x, _ in cl) + sum(x for x, _ in ol)
    k = sum(y for _, y in cl) + sum(y for _, y in ol)
    cpe = math.log2((rin + rout) / (rin + RD + rout))
    def T(s):                       # log2 T, N=2^(c+s)
        N = c + s
        cn = max(min(0.5 * (N + n + 1 - d) for d in (din, dout)), N + n + 1 - din - dout)
        pk = -(2 ** s) / math.log(2)          # log2 p_k
        t = add(cn, add(N, k + N - c) + cpe, K + pk)
        return t, cn
    def best(limit):
        res = None
        s = -8.0
        while s < 12:
            t, cn = T(s)
            if cn <= limit and (res is None or t < res[0]):
                res = (t, cn, s)
            s += 0.01
        return res
    return dict(c=c, k=k, din=din, dout=dout, nmin=T(0.0), free=best(1e9), capped=best(cap))

if __name__ == "__main__":
    print("rin rout R |  c    k  |N_min,p=e^-1: logC_N logT | free N: s  logC_N logT logM | cap 2^63: s logC_N logT logM")
    for rin in range(1, 5):
        for rout in range(1, 5):
            r = evaluate(rin, rout)
            if rin + rout + RD < 16: continue
            a, f, cp = r["nmin"], r["free"], r["capped"]
            fmt = lambda x: "  --  " if x is None else f"{x[2]:5.2f} {x[1]:6.1f} {x[0]:6.1f} {r['c']+x[2]:6.1f}"
            print(f"{rin:3d}{rout:5d}{rin+rout+RD:3d} | {r['c']:3d} {r['k']:4d} | {a[1]:6.1f} {a[0]:6.1f} | {fmt(f)} | {fmt(cp)}")
