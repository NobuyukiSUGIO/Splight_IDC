#!/usr/bin/env python3
"""Splight 不能差分探索 (CP) 用の MiniZinc テーブル splight_tables.mzn を生成する。

抽象領域 (ニブル 4 ビットの差分集合の抽象化)
-------------------------------------------
SAND の CP モデルはビットごとに {0, 1, ?} の 3 値 (-1 = ?) を持たせて決定的に伝搬した。
Splight の非線形層は汎用の 4 ビット S-box なので, ビット単位の 3 値だけだと
「活性 (非零) だがビット値は不明」という情報が '????' (零を含む) に潰れてしまい,
不能差分の典型的な矛盾 (零 vs 非零) を検出できない。そこでニブルごとに

    state = (pattern, nz)
      pattern : 4 文字の {0,1,?} (先頭が MSB) ... SAND と同じビット単位の情報
      nz      : True なら「差分は非零」が確定

を 1 つの整数 (状態番号) で表す。状態が表す差分集合 (concretization) は
    conc(pattern, nz) = { x | x が pattern に一致し, nz なら x != 0 }.
差分集合 S の抽象化 abst(S) は, S 全体で一定のビットはその値, それ以外は '?',
nz = (0 not in S) とする (S を含む最小の状態)。

  * 'nz' 領域   : 上の (pattern, nz) 全部を使う (既定, 本モデルの主結果)
  * 'bw' 領域   : nz を捨てる (pattern に 1 が含まれるときだけ nz=True)。
                  SAND と同じビット単位 {0,1,?} の決定的伝搬に相当 (比較用)。

演算の抽象遷移は「具体集合に演算を施してから抽象化」で厳密に (best abstraction で) 計算する:
    S  : abst({ S(x) xor S(x xor a) | a in conc(s), x })      (DDT の像)
    XOR: abst({ a xor b | a in conc(s), b in conc(t) })
どちらも健全 (実際の差分は常に状態の concretization に含まれる)。
前方・後方の同じ位置の状態の concretization が交わらなければ矛盾 (DISJ)。

表に載せる状態は, 境界で使う状態 (厳密値 16 個, 活性 '????'+nz, '????') から
S と XOR で到達可能なものに限る (両領域の和集合)。
"""
import itertools
import os

HERE = os.path.dirname(os.path.abspath(__file__))

# 表 III の S3 (本文で採用と明記)。../SAT/DC/splight.py と同じ。
SBOX = [0xA, 0xD, 0xC, 0xF, 0x9, 0xE, 0x1, 0x0, 0x7, 0x2, 0x5, 0x4, 0x3, 0x6, 0xB, 0x8]

DDT_IMG = {a: frozenset(SBOX[x] ^ SBOX[x ^ a] for x in range(16)) for a in range(16)}


def conc(st):
    pat, nz = st
    out = []
    for x in range(16):
        ok = all(c == '?' or int(c) == (x >> (3 - i)) & 1 for i, c in enumerate(pat))
        if ok and (not nz or x != 0):
            out.append(x)
    return frozenset(out)


def abst(S, domain):
    assert S, "empty set"
    pat = ""
    for b in range(3, -1, -1):
        vs = {(x >> b) & 1 for x in S}
        pat += str(next(iter(vs))) if len(vs) == 1 else "?"
    if domain == "nz":
        nz = 0 not in S
    else:                       # bw: ビット単位の情報のみ
        nz = "1" in pat
    return (pat, nz)


def s_img(st, domain):
    return abst(frozenset().union(*[DDT_IMG[a] for a in conc(st)]), domain)


def xor_img(s, t, domain):
    return abst(frozenset(a ^ b for a in conc(s) for b in conc(t)), domain)


EXACT = [("".join(str((v >> (3 - i)) & 1) for i in range(4)), v != 0) for v in range(16)]
ACT = ("????", True)       # 活性ニブル (非零, 値は任意)
UNK = ("????", False)      # 不明 (零を含む)


def closure(domain):
    start = set(EXACT) | {UNK}
    if domain == "nz":
        start.add(ACT)
    R = set(start)
    while True:
        new = set(R)
        for s in R:
            new.add(s_img(s, domain))
        for s in R:
            for t in R:
                new.add(xor_img(s, t, domain))
        if new == R:
            return R
        R = new


def disp(st):
    """表示用 1 文字: 厳密値は 16 進, 非零確定は '*', 零を含みうるものは '?'。"""
    c = conc(st)
    if len(c) == 1:
        return f"{next(iter(c)):x}"
    return "*" if st[1] else "?"


def main():
    reach = {d: closure(d) for d in ("nz", "bw")}
    states = sorted(reach["nz"] | reach["bw"],
                    key=lambda s: (len(conc(s)), s[0], not s[1]))
    # 状態 0 を ZERO にそろえる
    zero = EXACT[0]
    states.remove(zero)
    states = [zero] + states
    sid = {s: i for i, s in enumerate(states)}
    NS = len(states)

    def tab_rows(rows):
        return ",\n".join("  " + ", ".join(f"{v:2d}" for v in r) for r in rows)

    tables = {}
    for d in ("nz", "bw"):
        R = sorted(reach[d], key=lambda s: sid[s])
        srows = [(sid[s], sid[s_img(s, d)]) for s in R]
        xrows = [(sid[s], sid[t], sid[xor_img(s, t, d)]) for s in R for t in R]
        tables[d] = (srows, xrows)

    disj = [[int(not (conc(s) & conc(t))) for t in states] for s in states]
    hw = [bin(next(iter(conc(s)))).count("1") if len(conc(s)) == 1 else 0 for s in states]

    lines = []
    lines.append("% ===========================================================================")
    lines.append("% 自動生成: gen_tables.py  (手で編集しないこと)")
    lines.append("% Splight S-box (表 III, S3) = " + " ".join(f"{v:X}" for v in SBOX))
    lines.append("% 状態番号 -> (pattern, nz), concretization の大きさ, 表示文字")
    for i, s in enumerate(states):
        dom = "+".join(d for d in ("nz", "bw") if s in reach[d])
        lines.append(f"%   {i:2d}: {s[0]} nz={int(s[1])}  |conc|={len(conc(s)):2d}  "
                     f"disp='{disp(s)}'  [{dom}]")
    lines.append("% ===========================================================================")
    lines.append(f"int: NS = {NS};")
    lines.append("set of int: ST = 0..NS-1;")
    lines.append(f"int: ZERO = {sid[zero]};")
    lines.append(f"int: ACT  = {sid[ACT]};   % '????' かつ非零 (活性ニブル)")
    lines.append(f"int: UNK  = {sid[UNK]};   % '????' (零を含む)")
    lines.append("array[0..15] of int: EXACT = array1d(0..15, ["
                 + ", ".join(str(sid[e]) for e in EXACT) + "]);")
    lines.append("array[ST] of int: HW = array1d(ST, [" + ", ".join(map(str, hw)) + "]);")
    lines.append("array[ST] of string: DISP = array1d(ST, ["
                 + ", ".join(f'"{disp(s)}"' for s in states) + "]);")
    lines.append("array[ST] of string: PAT = array1d(ST, ["
                 + ", ".join(f'"{s[0]}{"+" if s[1] and "1" not in s[0] else ""}"' for s in states)
                 + "]);")
    for d in ("nz", "bw"):
        srows, xrows = tables[d]
        D = d.upper()
        lines.append(f"\n% S-box 遷移 ({d} 領域): [in, out]  {len(srows)} 行")
        lines.append(f"array[1..{len(srows)}, 1..2] of int: S_{D} = array2d(1..{len(srows)}, 1..2, [")
        lines.append(tab_rows(srows))
        lines.append("]);")
        lines.append(f"\n% XOR 遷移 ({d} 領域): [a, b, a xor b]  {len(xrows)} 行")
        lines.append(f"array[1..{len(xrows)}, 1..3] of int: X_{D} = array2d(1..{len(xrows)}, 1..3, [")
        lines.append(tab_rows(xrows))
        lines.append("]);")
    lines.append("\n% DISJ[s, t] = 1 <=> conc(s) と conc(t) が交わらない (前方/後方の矛盾)")
    lines.append(f"array[ST, ST] of 0..1: DISJ = array2d(ST, ST, [")
    lines.append(tab_rows(disj))
    lines.append("]);")

    lines.append("\n% MEM[s, v] = 1 <=> 差分値 v が状態 s の差分集合に含まれる (場合分け用)")
    lines.append("array[ST, 0..15] of 0..1: MEM = array2d(ST, 0..15, [")
    lines.append(tab_rows([[int(v in conc(s)) for v in range(16)] for s in states]))
    lines.append("]);")

    out = os.path.join(HERE, "splight_tables.mzn")
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"states: {NS} (nz: {len(reach['nz'])}, bw: {len(reach['bw'])})  -> {out}")


if __name__ == "__main__":
    main()
