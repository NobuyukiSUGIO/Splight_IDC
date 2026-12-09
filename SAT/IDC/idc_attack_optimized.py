#!/usr/bin/env python3
"""
Wang & Zhang, "Optimizing key recovery in impossible cryptanalysis and its automated tool"
(Des. Codes Cryptogr. 94:45, 2026) の複雑度枠組みを Splight の 11R 不能差分攻撃に適用する。

idc_attack_estimate.py (Boura et al. 型: N_min = 2^c, 1 セットで p_k=1/2, セットを増やして総当りを削減) と比較する。

論文の枠組 (log2 で計算):
  LG(g) = log2(g) - 0.53,  N = 2^{c+LG(g)}   (g = 鍵探索の前に回復する鍵ビット数)
  D  = max{ min_{rx in {rb,rf}} sqrt(2^{c+n+1+LG-rx}),  2^{c+n+1+LG-rb-rf} }
  T1+T2 = N + 2^{|kb u kf| + LG(g)}   (部分暗復号 C'_E を掛ける),   T3 = 2^{K-g}
  M = min{ N, 2^{|k|} }
一般鍵推測 (Sect. 5.1): 鍵 k' (条件 c') を先に推測して N を 2^{c*+LG} (c*=c-c') に落とす。
  T = D + 2^{|k'|}*D + 2^{|k'|}*N + 2^{|k|+LG} + 2^{K-g},  M = min{2^{c*+LG}, 2^{|k*|}},  D は不変。
Splight は丸鍵が独立 (鍵スケジュールのランクは無視)。条件・鍵はラウンドごとに外側から順に検証できると仮定
(外側ラウンドの鍵を推測しないと内側ラウンドの条件は検証できない, という Feistel の連鎖構造)。
"""
import importlib.util, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location("est", os.path.join(HERE, "idc_attack_estimate.py"))
est = importlib.util.module_from_spec(sp); sp.loader.exec_module(est)

N_BLK, K_BITS, R_D, DATA_CAP = 64, 128, 11, 63
JIN, JOUT = 3, 2          # R[3] -/-> L[2]


def per_round(side, rounds):
    """端点から伝搬し, ステップごとの (条件ビット, 鍵ビット) を端点側(内側)から外側の順に返す。"""
    if side == "in":
        La, Ra, step = set(), {JIN}, est.dec_round
    else:
        La, Ra, step = {JOUT}, set(), est.enc_round
    prev, out = 4, []
    for _ in range(rounds):
        La, Ra, kn = step(La, Ra)
        free = 4 * (len(La) + len(Ra))
        out.append((free - prev, 4 * len(kn)))
        prev = free
    return out, prev          # prev = |Delta| (自由ビット)


def lg(g):
    return math.log2(g) - 0.53


def add(*xs):
    m = max(xs)
    return m + math.log2(sum(2 ** (x - m) for x in xs))


def data_log(c, lgv, rb, rf):
    t = min(0.5 * (c + N_BLK + 1 + lgv - rx) for rx in (rb, rf))
    return max(t, c + N_BLK + 1 + lgv - rb - rf)


def evaluate(rin, rout):
    cin_l, rb = per_round("in", rin)
    cout_l, rf = per_round("out", rout)
    c = sum(x for x, _ in cin_l) + sum(x for x, _ in cout_l)
    kt = sum(y for _, y in cin_l) + sum(y for _, y in cout_l)
    cpe = (rin + rout) / (rin + R_D + rout)
    base = {"rin": rin, "rout": rout, "R": rin + R_D + rout, "c": c, "k": kt, "rb": rb, "rf": rf}
    best_cl, best_gen, rows = None, None, []
    # 外側から検証する順 = リストを逆順にして先頭から
    out_in, out_out = cin_l[::-1], cout_l[::-1]
    for pi in range(len(out_in) + 1):
        for po in range(len(out_out) + 1):
            kp = sum(y for _, y in out_in[:pi]) + sum(y for _, y in out_out[:po])
            cp = sum(x for x, _ in out_in[:pi]) + sum(x for x, _ in out_out[:po])
            for g in range(1, min(kt, K_BITS) + 1):
                L = lg(g)
                D = data_log(c, L, rb, rf)
                if D > DATA_CAP:
                    continue
                N = (c - cp) + L
                T = add(D, kp + D + math.log2(cpe), kp + N + math.log2(cpe),
                        kt + L + math.log2(cpe), K_BITS - g) if kp else \
                    add(D, N + math.log2(cpe), kt + L + math.log2(cpe), K_BITS - g)
                M = min(N, kt - kp)
                rec = dict(base, g=g, D=D, T=T, M=M, kp=kp, cp=cp, pi=pi, po=po)
                rows.append(rec)
                if kp == 0 and (best_cl is None or T < best_cl["T"]):
                    best_cl = rec
                if best_gen is None or T < best_gen["T"]:
                    best_gen = rec
    return base, best_cl, best_gen, rows


def main():
    print(f"{'rin':>3}{'rout':>5}{'R':>3} | {'c':>3}{'k':>4} | "
          f"{'旧(2^63data)T':>13}{'旧M':>5} | {'g':>4}{'D':>6}{'T':>7}{'M':>6} (classic+LG, g最適) | "
          f"{'g':>4}{'|kp|':>5}{'D':>6}{'T':>7}{'M':>6} (一般鍵推測)")
    for rin in range(1, 5):
        for rout in range(1, 5):
            if rin + rout + R_D > 18:
                continue
            base, cl, ge, rows = evaluate(rin, rout)
            din = base["rb"]; dout = base["rf"]
            # 旧推定 (idc_attack_estimate.py と同じ定義: c=|Δ|-4 ごと, k)
            ci = din - 4; co = dout - 4
            o = est.complexity(N_BLK, K_BITS, R_D, rin, rout, din, dout, ci, co,
                               *(lambda s: (s[0], s[1]))(
                                   (sum(y for _, y in per_round("in", rin)[0]),
                                    sum(y for _, y in per_round("out", rout)[0]))),
                               data_budget=63)
            if cl is None:
                print(f"{rin:>3}{rout:>5}{base['R']:>3} | {base['c']:>3}{base['k']:>4} | 旧T={o['logT_budget']:.1f} 新: 実行不能 (D>2^63)")
                continue
            print(f"{rin:>3}{rout:>5}{base['R']:>3} | {base['c']:>3}{base['k']:>4} | "
                  f"{o['logT_budget']:>13.1f}{o['memory_log']:>5.0f} | "
                  f"{cl['g']:>4}{cl['D']:>6.1f}{cl['T']:>7.1f}{cl['M']:>6.1f}            | "
                  f"{ge['g']:>4}{ge['kp']:>5}{ge['D']:>6.1f}{ge['T']:>7.1f}{ge['M']:>6.1f}")


if __name__ == "__main__":
    main()
