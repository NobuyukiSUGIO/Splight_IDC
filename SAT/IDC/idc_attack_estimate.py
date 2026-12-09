#!/usr/bin/env python3
"""
Splight に対する不能差分鍵回復攻撃の計算量見積もり。

SAND に対する不能差分攻撃 (SAND/CP/paper, Boura et al. の枠組) と同じ式で,
11 ラウンド不能差分 (splight_idc.py で発見・独立検証済) の前後に r_in, r_out
ラウンドを付加した R_atk = r_in + 11 + r_out ラウンド攻撃を評価する。

付加ラウンドのパラメタ (境界の自由ビット数 |Δ_in|,|Δ_out|, 関与鍵ビット k_in,k_out)
は, 識別器端点の活性ニブルを Splight の実際のラウンド関数で truncated 伝搬させて数える。

  Splight のラウンド (差分, 鍵は f の中で消える):
      ΔL' = SHI^2( S(L(S(ΔL))) xor ΔR ),   ΔR' = ΔL
  活性ニブル伝搬:
      S 層        : ニブル活性を保存
      L 層 (列混合): 各列 (ニブル4個) に行列 M。出力ニブル row は M[row] の非零入力に依存
      SHI^2       : ニブル単位左 2 回転
  f = S(L(S(·))) を計算するのに必要な丸鍵ニブル = L(S(入力)) の活性ニブル位置。
"""
import importlib.util
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location("splight_ref",
                                            os.path.join(HERE, "..", "DC", "splight.py"))
_m = importlib.util.module_from_spec(sp); sp.loader.exec_module(_m)
M = _m.M                    # 行列 M (式 (9))
NIB = 8
SHIFT = 2                   # SHI^2 = 2 ニブル

# M の各出力 row が依存する入力ニブル位置 (列内)
M_DEPS = [[d for d in range(4) if M[row][d]] for row in range(4)]


def lmix(active_cols):
    """半ブロック (8 ニブルの活性集合) に列混合 L を適用した活性集合。"""
    out = set()
    for col in range(2):
        base = 4 * col
        for row in range(4):
            if any((base + d) in active_cols for d in M_DEPS[row]):
                out.add(base + row)
    return out


def rotl2(active):
    """半ブロック活性集合にニブル単位左 2 回転 (SHI^2)。"""
    return {(j - SHIFT) % NIB for j in active}


def rotr2(active):
    return {(j + SHIFT) % NIB for j in active}


def enc_round(La, Ra):
    """前進 1 ラウンドの活性伝搬と, その f で必要な丸鍵ニブル集合。"""
    f_out = lmix(La)                      # f = S(L(S(ΔL))) の活性 (= L(S(ΔL)) の活性)
    key_nibs = set(f_out)                 # f を計算するのに要る K のニブル位置
    newL = rotl2(f_out) | Ra              # XOR -> 活性の OR (truncated, 相殺なし=保守的)
    newR = set(La)
    return newL, newR, key_nibs


def dec_round(La, Ra):
    """後退 1 ラウンドの活性伝搬と, その f で必要な丸鍵ニブル集合。"""
    Lprev = set(Ra)                       # ΔR' = ΔL  =>  ΔL_prev = ΔR'
    f_out = lmix(Lprev)                   # f(ΔL_prev)
    key_nibs = set(f_out)
    Rprev = rotr2(La) | f_out             # ΔL' = SHI^2(f xor ΔR) => ΔR_prev = SHI^-2(ΔL') xor f
    return Lprev, Rprev, key_nibs


def propagate(L0, R0, rounds, direction):
    """端点 (L0,R0 活性集合) から rounds ラウンド伝搬。(活性ビット数, 総鍵ニブル集合/round)。"""
    La, Ra = set(L0), set(R0)
    keys = []
    for _ in range(rounds):
        if direction == "enc":
            La, Ra, kn = enc_round(La, Ra)
        else:
            La, Ra, kn = dec_round(La, Ra)
        keys.append(kn)
    free_bits = 4 * min(len(La) + len(Ra), 2 * NIB)
    return La, Ra, free_bits, keys


def key_bits(keys):
    """付加ラウンド群で関与する丸鍵ビット数 = Σ_round 4·|必要鍵ニブル|。
    Splight は丸鍵が毎ラウンド独立 (32 bit) なので round ごとに別鍵。"""
    return 4 * sum(len(k) for k in keys)


# ---- Boura et al. の複雑度式 -------------------------------------------------
def complexity(n, Kbits, r_delta, r_in, r_out, din_free, dout_free,
               cin, cout, kin, kout, data_budget=None):
    Ratk = r_in + r_delta + r_out
    N = cin + cout                                   # log2 N_min
    # C_N (式 (6)) を log2 で
    t1 = 0.5 * (N + (n + 1 - din_free))              # sqrt(N·2^{n+1-|Δin|})
    t2 = 0.5 * (N + (n + 1 - dout_free))
    t_sqrt = min(t1, t2)
    t_lin = N + (n + 1 - din_free - dout_free)
    logCN = max(t_sqrt, t_lin)
    res = {"Ratk": Ratk, "logNmin": N, "logCN": logCN}
    # 時間 (式 (7)), p_k = 1/2
    CEp = (r_in + r_out) / Ratk                      # 部分計算コスト比
    def time_for(data_log, sets_log):
        # (C_N + 2^sets·(N + 2^{kin+kout}·N/2^{cin+cout})·C'_E + 2^K·(1/2)^{2^sets})
        term_mid = log2_add(N, (kin + kout) + N - (cin + cout)) + math.log2(CEp)
        term_mid = sets_log + term_mid
        term_bf = Kbits - (2 ** sets_log)            # (1/2)^{2^sets} = 2^{-2^sets}
        return log2_add(data_log, log2_add(term_mid, term_bf))
    res["logT_min"] = time_for(logCN, 0.0)
    res["memory_log"] = N                            # O(N) 対 (各 ~数十バイト)
    if data_budget is not None:
        sets_log = max(0.0, data_budget - logCN)     # 使える C_N 集合数 (log2)
        res["data_budget"] = data_budget
        res["sets_log"] = sets_log
        res["logT_budget"] = time_for(data_budget, sets_log)
    return res


def log2_add(a, b):
    """log2(2^a + 2^b)。"""
    hi, lo = max(a, b), min(a, b)
    return hi + math.log2(1 + 2 ** (lo - hi))


# ---- 実行 --------------------------------------------------------------------
def main():
    n, Kbits, r_delta = 64, 128, 11
    # 切詰 11 ラウンド不能差分の端点: 入力 ΔX=(ΔL=0, ΔR=nibble jin), 出力 ΔY=(ΔL=nibble jout, ΔR=0)
    # 4 組: R[3]->L[2], R[3]->L[7], R[7]->L[3], R[7]->L[6]。代表として R[3]->L[2]。
    ids = [(3, 2), (3, 7), (7, 3), (7, 6)]
    print("=" * 78)
    print("Splight 不能差分鍵回復攻撃の見積もり (Boura et al. / SAND と同じ枠組)")
    print(f"  ブロック n={n}, 鍵 |K|={Kbits}, 不能差分 r_Δ={r_delta} ラウンド")
    print("=" * 78)

    # 付加ラウンドの拡散 (端点 R[3]->L[2] を代表に)
    jin, jout = 3, 2
    print(f"\n[付加ラウンドの truncated 拡散] 代表 ID: R[{jin}] -/-> L[{jout}]")
    print(f"{'side':>5} {'r':>2} {'活性ニブル(L|R)':>18} {'自由bit |Δ|':>10} {'鍵ニブル/round':>16} {'累積k bit':>9}")
    diff = {}
    # 入力側: ΔX=(0, e_jin) を後退伝搬して平文側 Δ_in を得る
    for r in range(1, 4):
        La, Ra, free, keys = propagate(set(), {jin}, r, "dec")
        kb = key_bits(keys)
        diff[("in", r)] = (free, kb)
        print(f"{'in':>5} {r:>2} {str((sorted(La), sorted(Ra))):>18} {free:>10} "
              f"{str([len(k) for k in keys]):>16} {kb:>9}")
    # 出力側: ΔY=(e_jout, 0) を前進伝搬して暗号文側 Δ_out を得る
    for r in range(1, 4):
        La, Ra, free, keys = propagate({jout}, set(), r, "enc")
        kb = key_bits(keys)
        diff[("out", r)] = (free, kb)
        print(f"{'out':>5} {r:>2} {str((sorted(La), sorted(Ra))):>18} {free:>10} "
              f"{str([len(k) for k in keys]):>16} {kb:>9}")

    # r=4 (ほぼ完全拡散) も加える
    for side, (j0, kind) in (("in", (jin, "dec")), ("out", (jout, "enc"))):
        L0, R0 = (set(), {j0}) if side == "in" else ({j0}, set())
        _, _, free, keys = propagate(L0, R0, 4, kind)
        diff[(side, 4)] = (free, key_bits(keys))

    # 利用可能な対の最大数 (full codebook 2^n, 構造でフィルタ) の目安: 2^(n-1+?) ≈ 2^95
    pairs_max = 2 * n - 1 + 32            # 約 2^95 (構造 + 片側フィルタの標準見積り)

    # 条件数 c = |Δ| - (端点の活性ビット)。端点は 1 ニブル = 4 bit (truncated)。
    print("\n[複雑度] c_in=|Δ_in|-4, c_out=|Δ_out|-4, N_min=2^(c_in+c_out), p_k=1/2, 鍵128bit")
    print("  logT(1set): C_N 集合 1 個 (最後の総当り項 2^127 が支配。SAND64 と同じ)")
    print(f"  logT(2^{63}): データ 2^63 で C_N 集合を 2^s 個作り総当りを 2^(128/2^s) に圧縮")
    print(f"{'r_in':>4}{'r_out':>6}{'Ratk':>5} | {'|Din|':>5}{'|Dout|':>6} "
          f"{'cin':>4}{'cout':>5} {'kin':>4}{'kout':>5} | "
          f"{'logN':>5}{'logData':>8}{'logT(1set)':>11}{'logT(2^63)':>11}{'logMem':>7}  flag")
    for r_in in (1, 2, 3, 4):
        for r_out in (1, 2, 3, 4):
            din, kin = diff[("in", r_in)]
            dout, kout = diff[("out", r_out)]
            cin, cout = max(din - 4, 0), max(dout - 4, 0)
            res = complexity(n, Kbits, r_delta, r_in, r_out, din, dout,
                             cin, cout, kin, kout, data_budget=63)
            flags = []
            if res["logCN"] > n:
                flags.append("C_N>2^64")
            if res["logNmin"] > pairs_max:
                flags.append("対不足")
            if res["logT_budget"] >= Kbits:
                flags.append("総当り以上")
            flag = "OK" if not flags else ",".join(flags)
            print(f"{r_in:>4}{r_out:>6}{res['Ratk']:>5} | {din:>5}{dout:>6} "
                  f"{cin:>4}{cout:>5} {kin:>4}{kout:>5} | "
                  f"{res['logNmin']:>5.0f}{res['logCN']:>8.1f}{res['logT_min']:>11.1f}"
                  f"{res['logT_budget']:>11.1f}{res['memory_log']:>7.0f}  {flag}")

    # SAND64 17R との対照 (論文値)
    print("\n[対照] SAND64 17R 不能差分攻撃 (IEICE 論文):")
    print("  r_Δ=11, r_in=r_out=3, c_in=c_out=37, k_in=k_out=16,")
    print("  N_min=2^74, Data C_N=2^59, T≈2^127 (2^63 データで 2^112), Mem=2^79 byte")


if __name__ == "__main__":
    main()
