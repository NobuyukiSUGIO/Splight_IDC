#!/usr/bin/env python3
"""
不能差分 (splight_idc.py の出力) の独立検証。

splight_idc.py / splight_dc.py とは別に, 参照実装 splight.py の SBOX・M・シフトから
差分伝搬 CNF を一から組み直し, 別ソルバ (Kissat) で UNSAT を再確認する。
エンコードもソルバも探索側と独立なので, 「本当に有効な差分特性が存在しない」ことの
交差検証になる。

独立性のための差分:
  * S-box の節は「素内含項 + 貪欲被覆」(splight_dc) ではなく, DDT で非零でない点
    (dx,dy) ごとに 8 リテラルの排除節を 1 本ずつ置く素朴な符号化 (明らかに正しい)。
  * 定数 (SBOX, M, SHIFT) は splight.py から直接取る。
  * 求解は Kissat (splight_idc は CaDiCaL)。

健全性check: 各ラウンド数で「可能」なはずの差分 (1 ラウンドの自明な特性) が SAT に
なることも確認し, 検証器が恒真 UNSAT でないことを示す。

使い方:
    python3 verify_idc.py id_r8.json
    python3 verify_idc.py --check  3  # r=3 の健全性チェックのみ
"""
import argparse
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


# 参照実装のみに依存する (探索側コードは一切使わない)
sp = _load(os.path.join(HERE, "..", "DC", "splight.py"), "splight_ref")

SBOX = sp.SBOX
M = sp.M
SHIFT_BITS = 4 * sp.SHIFT_NIBBLES     # SHI^2 = 8 ビット
HALF = 32
NIB = 8


# ----------------------------------------------------------------------------
# DDT と「無効点」(独立に計算)
# ----------------------------------------------------------------------------
def ddt_valid():
    valid = set()
    for dx in range(16):
        cnt = [0] * 16
        for x in range(16):
            cnt[SBOX[x] ^ SBOX[x ^ dx]] += 1
        for dy in range(16):
            if cnt[dy]:
                valid.add((dx, dy))
    return valid


VALID = ddt_valid()


class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self, n=1):
        vs = list(range(self.nv + 1, self.nv + n + 1))
        self.nv += n
        return vs

    def add(self, c):
        self.cl.append(list(c))

    def xor(self, ins, out):
        k = len(ins)
        if k == 1:
            self.add([-ins[0], out])
            self.add([ins[0], -out])
            return
        vs = list(ins) + [out]
        for mask in range(1 << (k + 1)):
            bits = [(mask >> i) & 1 for i in range(k + 1)]
            if sum(bits) % 2 == 1:
                self.add([v if b == 0 else -v for v, b in zip(vs, bits)])

    def sbox(self, xin, yout):
        """素朴符号化: DDT で無効な (dx,dy) をそれぞれ 1 節で排除する (8 リテラル)。
        dx の MSB = xin[0], dy の MSB = yout[0]。"""
        for dx in range(16):
            for dy in range(16):
                if (dx, dy) in VALID:
                    continue
                clause = []
                for k in range(4):
                    bit = (dx >> (3 - k)) & 1
                    clause.append(-xin[k] if bit else xin[k])
                for k in range(4):
                    bit = (dy >> (3 - k)) & 1
                    clause.append(-yout[k] if bit else yout[k])
                self.add(clause)


def build(rounds):
    """r ラウンドの差分伝搬 CNF を参照定数から独立に組む。
    返り値: (cnf, in_vars(64), out_vars(64))  いずれも MSB 先頭。"""
    c = CNF()
    L = c.new(HALF)
    Rh = c.new(HALF)
    in_vars = list(L) + list(Rh)
    for _ in range(rounds):
        # 第 1 S 層
        s1 = c.new(HALF)
        for j in range(NIB):
            c.sbox(L[4 * j:4 * j + 4], s1[4 * j:4 * j + 4])
        # 線形層 L: 各列に行列 M (ビットごとの XOR)
        lo = [None] * HALF
        for col in range(2):
            base = 4 * col
            for row in range(4):
                deps = [d for d in range(4) if M[row][d]]
                for b in range(4):
                    ins = [s1[4 * (base + d) + b] for d in deps]
                    if len(ins) == 1:
                        lo[4 * (base + row) + b] = ins[0]
                    else:
                        (v,) = c.new()
                        c.xor(ins, v)
                        lo[4 * (base + row) + b] = v
        # 第 2 S 層
        s2 = c.new(HALF)
        for j in range(NIB):
            c.sbox(lo[4 * j:4 * j + 4], s2[4 * j:4 * j + 4])
        # ΔL' = rotl(SHIFT) of (S2 xor Rh),  ΔR' = L
        newL = c.new(HALF)
        for i in range(HALF):
            src = (i + SHIFT_BITS) % HALF      # 左巡回 => 出力 i は入力 (i+SHIFT)
            c.xor([s2[src], Rh[src]], newL[i])
        newRh = L
        L, Rh = newL, newRh
    out_vars = list(L) + list(Rh)
    return c, in_vars, out_vars


def fix(cnf, vars64, dl, dr):
    val = (dl << HALF) | dr
    for i, v in enumerate(vars64):
        bit = (val >> (63 - i)) & 1
        cnf.add([v] if bit else [-v])


def find_kissat():
    for cand in (os.environ.get("KISSAT"), shutil.which("kissat")):
        if cand and os.path.exists(cand):
            return cand
    raise FileNotFoundError("kissat が見つからない")


def solve(cnf):
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        path = f.name
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for cl in cnf.cl:
            f.write(" ".join(map(str, cl)) + " 0\n")
    try:
        out = subprocess.run([find_kissat(), "-q", path],
                             capture_output=True, text=True).stdout
    finally:
        os.remove(path)
    if "s SATISFIABLE" in out:
        return True
    if "s UNSATISFIABLE" in out:
        return False
    raise RuntimeError("Kissat 応答不明:\n" + out)


def verify_pair(rounds, idl, idr, odl, odr):
    c, iv, ov = build(rounds)
    fix(c, iv, idl, idr)
    fix(c, ov, odl, odr)
    return not solve(c)        # UNSAT なら不能差分


def truncated_impossible(rounds, in_nib, out_nib):
    """活性ニブル集合 in_nib, out_nib の切詰不能差分を独立に検証。
    活性ニブルは OR 節で非零, 非活性ニブルは全ビット 0 に固定。"""
    c, iv, ov = build(rounds)
    for which, vars64, act in (("in", iv, in_nib), ("out", ov, out_nib)):
        for nj in range(2 * NIB):
            bits = vars64[4 * nj:4 * nj + 4]
            if nj in act:
                c.add(list(bits))              # 非零
            else:
                for b in bits:
                    c.add([-b])                # 0
    return not solve(c)


def sanity_check(rounds):
    """r ラウンドで「可能」なはずの差分が SAT になることを確認 (検証器の健全性)。
    1 ラウンドで S-box の有効遷移 dx=1->dy をたどった入出力を使う。"""
    # 入力 ΔL にニブル 0 だけ dx=1, ΔR=0。これは必ず有効特性を持つ (DDT[1] に非零)。
    c, iv, ov = build(rounds)
    fix(c, iv, 0x10000000, 0)
    ok = solve(c)       # 出力は固定しない -> 伝搬が存在すれば SAT
    return ok


def main():
    ap = argparse.ArgumentParser(description="独立な不能差分検証 (別エンコード + Kissat)")
    ap.add_argument("json", nargs="?", help="splight_idc.py が出力した JSON")
    ap.add_argument("--check", type=int, default=None,
                    help="指定ラウンドで健全性チェックのみ実行")
    args = ap.parse_args()

    if args.check is not None:
        r = args.check
        ok = sanity_check(r)
        print(f"健全性: r={r} の可能差分 (10000000,0 からの伝搬) = "
              f"{'SAT (正しく可能)' if ok else 'UNSAT (!!検証器が壊れている!!)'}")
        return

    if not args.json:
        ap.error("JSON ファイルか --check を指定してください")

    data = json.load(open(args.json))
    r = data["rounds"]
    mode = data["mode"]
    pairs = data["pairs"]
    print(f"検証対象: {args.json}  (mode={mode}, r={r}, {len(pairs)} 組)")

    # まず検証器自身の健全性
    print(f"健全性チェック: r={r} の可能差分は "
          f"{'SAT' if sanity_check(r) else 'UNSAT(異常)'}")

    ok_all = True
    for i, p in enumerate(pairs):
        if mode == "bit":
            res = verify_pair(r, p["in"][0], p["in"][1], p["out"][0], p["out"][1])
            label = f"({p['in'][0]:08X} {p['in'][1]:08X}) -/-> ({p['out'][0]:08X} {p['out'][1]:08X})"
        else:
            res = truncated_impossible(r, set(p["in_nibbles"]), set(p["out_nibbles"]))
            label = f"{p['in_name']} -/-> {p['out_name']}"
        mark = "OK (UNSAT=不能)" if res else "x  (SAT=可能!! 不一致)"
        ok_all &= res
        if not res or i < 10 or i == len(pairs) - 1:
            print(f"  [{i+1}/{len(pairs)}] {label}: {mark}")
    print("-" * 60)
    print(f"独立検証 (別エンコード + Kissat): "
          f"{'全組一致 (すべて不能差分)' if ok_all else '不一致あり!!'}  "
          f"({len(pairs)} 組)")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
