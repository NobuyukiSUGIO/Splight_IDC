#!/usr/bin/env python3
"""
Splight の不能差分特性探索 (impossible differential, SAT)。

考え方 (miss-in-the-middle を SAT で):
    ../DC/splight_dc.py のビット単位差分伝搬モデルは, S-box の DDT で非零の遷移を
    すべて (重みに関わらず) 許す CNF である。入力差分 α と r ラウンド後の出力差分 β を
    固定して解き,
        UNSAT  <=>  α から β へ至る有効な差分特性が 1 本も存在しない
                <=>  差分確率 Pr[α -> β] が厳密に 0  (= 不能差分)
    となる。重みカウンタは付けない (確率の大小ではなく存在そのものを問うため)。

    探索は python-sat (CaDiCaL) のインクリメンタル求解で行う。r ラウンドのモデルを
    一度だけ構築し, 各 (α, β) を assumption として与えて UNSAT を判定する。学習節が
    再利用されるので, 多数の (α, β) を高速に走査できる。

モード:
    bit   : 入力差分・出力差分とも 1 ビットのみ活性 (ハミング重み 1) の組を全走査。
            ビット単位で厳密な不能差分を与える (最も長い不能差分が得られる)。
    nibble: 入力・出力とも活性ニブルが 1 個だけの切詰 (truncated) 不能差分。
            活性ニブルのビットパターンは任意 (非零) として UNSAT を判定するので,
            鍵回復に使いやすい「活性ニブル位置」での不能差分を与える。
    rounds: r を増やしながら不能差分の個数を数え, 不能差分が存在する最大ラウンド数を探す。

使い方:
    python3 splight_idc.py bit    -r 8
    python3 splight_idc.py nibble -r 8 --json id_r8.json
    python3 splight_idc.py rounds --mode bit  --rmax 12
    python3 splight_idc.py rounds --mode nibble --rmax 12

    # 見つけた不能差分を独立に検証 (別エンコード + 別ソルバ)
    python3 verify_idc.py id_r8.json
"""
import argparse
import importlib.util
import json
import os
import sys
import time

from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


dcm = _load(os.path.join(HERE, "..", "DC", "splight_dc.py"), "splight_dc")
SplightDC = dcm.SplightDC
HALF = dcm.HALF            # 32
NIB = dcm.NIB              # 8


# ----------------------------------------------------------------------------
# r ラウンドのモデルと, 境界差分を assumption として与えるためのヘルパ
# ----------------------------------------------------------------------------
class IDModel:
    """r ラウンドのビット単位差分伝搬モデルをインクリメンタル SAT に載せたもの。"""

    def __init__(self, rounds):
        self.R = rounds
        m = SplightDC(rounds, objective="weight")   # カウンタ (at_most) は付けない
        self.m = m
        # 境界の差分変数 (MSB 先頭の 32 変数ずつ)
        self.in_vars = list(m.L[0]) + list(m.Rh[0])          # (ΔL_0, ΔR_0)
        self.out_vars = list(m.L[rounds]) + list(m.Rh[rounds])  # (ΔL_r, ΔR_r)
        # 入力差分 != 0 の節は build() が既に入れている。不能差分判定に無害。
        self.solver = Solver(name="cadical153", bootstrap_with=m.clauses)
        # ニブル活性指示変数 (truncated 用) を必要時に作る
        self._ind = {}

    # -- bit-level: 64 ビットの (ΔL,ΔR) をそのまま固定する assumption -------------
    @staticmethod
    def _bit_assumptions(vars64, dl, dr):
        val = (dl << HALF) | dr
        lits = []
        for i, v in enumerate(vars64):
            bit = (val >> (63 - i)) & 1
            lits.append(v if bit else -v)
        return lits

    def impossible_bits(self, in_dl, in_dr, out_dl, out_dr):
        a = self._bit_assumptions(self.in_vars, in_dl, in_dr)
        a += self._bit_assumptions(self.out_vars, out_dl, out_dr)
        return not self.solver.solve(assumptions=a)

    # -- truncated: 活性ニブル指示変数を使う -------------------------------------
    def _indicators(self, which):
        """which in {'in','out'}: 16 個 (L の 8 + R の 8) のニブル活性指示変数を返す。
        指示 a が真 <=> そのニブルのいずれかのビットが 1。a を assumption にできる。"""
        if which in self._ind:
            return self._ind[which]
        vars64 = self.in_vars if which == "in" else self.out_vars
        inds = []
        new_clauses = []
        for nj in range(2 * NIB):
            a = self.m.new()[0]
            bits = vars64[4 * nj:4 * nj + 4]
            for b in bits:
                new_clauses.append([-b, a])     # bit=1 -> a
            new_clauses.append([-a] + bits)      # a -> いずれかの bit=1
            inds.append(a)
        for c in new_clauses:
            self.solver.add_clause(c)
        self._ind[which] = inds
        return inds

    def impossible_nibbles(self, in_nib, out_nib):
        """in_nib, out_nib: 活性にするニブル番号の集合 (0..15; 0..7=L, 8..15=R)。
        活性ニブルは「非零」, 非活性ニブルは「0」。UNSAT なら不能 (切詰) 差分。"""
        iin = self._indicators("in")
        iout = self._indicators("out")
        a = []
        for nj in range(2 * NIB):
            a.append(iin[nj] if nj in in_nib else -iin[nj])
        for nj in range(2 * NIB):
            a.append(iout[nj] if nj in out_nib else -iout[nj])
        return not self.solver.solve(assumptions=a)


# ----------------------------------------------------------------------------
# 表示ヘルパ
# ----------------------------------------------------------------------------
def hw(dl, dr):
    return f"{dl:08X} {dr:08X}"


def nibname(nj):
    return f"{'L' if nj < NIB else 'R'}[{nj % NIB}]"


# ----------------------------------------------------------------------------
# bit モード: 入出力ともハミング重み 1
# ----------------------------------------------------------------------------
def single_bit_diffs():
    """((dl, dr), 'Lk'/'Rk') を 64 個返す (活性ビット 1 個)。"""
    out = []
    for word in ("L", "R"):
        for b in range(HALF):
            val = 1 << b                       # ビット b (LSB=0) が活性
            if word == "L":
                out.append(((val, 0), f"{word}{31 - b}"))
            else:
                out.append(((0, val), f"{word}{31 - b}"))
    return out


def search_bit(model, limit=None, verbose=True):
    diffs = single_bit_diffs()
    found = []
    t0 = time.time()
    for (idl, idr), iname in diffs:
        for (odl, odr), oname in diffs:
            if model.impossible_bits(idl, idr, odl, odr):
                found.append({"in": [idl, idr], "out": [odl, odr],
                              "in_bit": iname, "out_bit": oname})
                if limit and len(found) >= limit:
                    return found, time.time() - t0
    return found, time.time() - t0


# ----------------------------------------------------------------------------
# nibble モード: 入出力とも活性ニブル 1 個 (切詰)
# ----------------------------------------------------------------------------
def search_nibble(model, limit=None):
    found = []
    t0 = time.time()
    for i in range(2 * NIB):
        for o in range(2 * NIB):
            if model.impossible_nibbles({i}, {o}):
                found.append({"in_nibbles": [i], "out_nibbles": [o],
                              "in_name": nibname(i), "out_name": nibname(o)})
                if limit and len(found) >= limit:
                    return found, time.time() - t0
    return found, time.time() - t0


# ----------------------------------------------------------------------------
# コマンド
# ----------------------------------------------------------------------------
def cmd_bit(args):
    dcm.verify_sbox_cnf()
    print(f"[bit] {args.rounds} ラウンド, 入出力ともハミング重み 1 の不能差分を全走査 "
          f"(64 x 64 = 4096 組)")
    model = IDModel(args.rounds)
    found, dt = search_bit(model, limit=args.limit)
    print(f"不能差分: {len(found)} 組 / 4096  ({dt:.1f} s)")
    for d in found[:args.show]:
        print(f"  {d['in_bit']:>4}: ({hw(*d['in'])})  -/->  ({hw(*d['out'])}) :{d['out_bit']}")
    if len(found) > args.show:
        print(f"  ... 他 {len(found) - args.show} 組")
    _dump(args, {"cipher": "Splight", "type": "impossible_differential", "mode": "bit",
                 "rounds": args.rounds, "count": len(found), "pairs": found})


def cmd_nibble(args):
    dcm.verify_sbox_cnf()
    print(f"[nibble] {args.rounds} ラウンド, 入出力とも活性ニブル 1 個の切詰不能差分を全走査 "
          f"(16 x 16 = 256 組)")
    model = IDModel(args.rounds)
    found, dt = search_nibble(model, limit=args.limit)
    print(f"切詰不能差分: {len(found)} 組 / 256  ({dt:.1f} s)")
    for d in found[:args.show]:
        print(f"  {d['in_name']:>5}  -/->  {d['out_name']:>5}")
    if len(found) > args.show:
        print(f"  ... 他 {len(found) - args.show} 組")
    _dump(args, {"cipher": "Splight", "type": "impossible_differential", "mode": "nibble",
                 "rounds": args.rounds, "count": len(found), "pairs": found})


def cmd_rounds(args):
    dcm.verify_sbox_cnf()
    print(f"[rounds] mode={args.mode}: r を増やし不能差分の個数を数える "
          f"(0 になる直前が最長の不能差分)")
    last_found = None
    for r in range(args.rmin, args.rmax + 1):
        model = IDModel(r)
        if args.mode == "bit":
            found, dt = search_bit(model, limit=1 if not args.count else None)
            total = "" if not args.count else f" / 4096"
        else:
            found, dt = search_nibble(model, limit=1 if not args.count else None)
            total = "" if not args.count else f" / 256"
        n = len(found)
        tag = "不能差分あり" if n else "不能差分なし (全差分が可能)"
        shown = (f"{n}{total}" if args.count else (">=1" if n else "0"))
        print(f"  r={r:2d}: {shown:>12}  {tag}  ({dt:.1f} s)")
        if n:
            last_found = (r, found)
        else:
            break
    if last_found:
        r, found = last_found
        print(f"\n==> {args.mode} 単位の最長不能差分は {r} ラウンド。")
        ex = found[0]
        if args.mode == "bit":
            print(f"    例: ({hw(*ex['in'])}) -/-> ({hw(*ex['out'])})  "
                  f"[{ex['in_bit']} -> {ex['out_bit']}]")
        else:
            print(f"    例: {ex['in_name']} -/-> {ex['out_name']}")


def _dump(args, obj):
    if args.json:
        json.dump(obj, open(args.json, "w"), indent=1)
        print(f"saved -> {args.json}")


def main():
    ap = argparse.ArgumentParser(description="Splight impossible differential search (SAT)")
    sub = ap.add_subparsers(dest="cmd", required=True)

    b = sub.add_parser("bit", help="入出力ハミング重み 1 の不能差分を全走査")
    b.add_argument("-r", "--rounds", type=int, required=True)
    b.add_argument("--limit", type=int, default=None, help="見つける最大個数")
    b.add_argument("--show", type=int, default=20, help="表示する個数")
    b.add_argument("--json", default=None)
    b.set_defaults(func=cmd_bit)

    n = sub.add_parser("nibble", help="入出力とも活性ニブル 1 個の切詰不能差分を全走査")
    n.add_argument("-r", "--rounds", type=int, required=True)
    n.add_argument("--limit", type=int, default=None)
    n.add_argument("--show", type=int, default=40)
    n.add_argument("--json", default=None)
    n.set_defaults(func=cmd_nibble)

    r = sub.add_parser("rounds", help="不能差分が存在する最大ラウンド数を探す")
    r.add_argument("--mode", choices=("bit", "nibble"), default="bit")
    r.add_argument("--rmin", type=int, default=3)
    r.add_argument("--rmax", type=int, default=12)
    r.add_argument("--count", action="store_true", help="各 r で全個数を数える (遅い)")
    r.set_defaults(func=cmd_rounds)

    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
