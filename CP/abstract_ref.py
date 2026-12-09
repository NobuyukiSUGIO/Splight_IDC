#!/usr/bin/env python3
"""MiniZinc モデル Splight_ID.mzn の検証用 (MiniZinc もテーブルも使わない独立実装)。

1. soundness : 実際の Splight (../SAT/DC/splight.py の参照実装) で平文対を暗号化し,
               各ラウンド・各中間値 (L, R, S1, M, F, T) の具体的な差分が, 抽象伝搬
               (前方: 入力差分から, 後方: 実際に得られた出力差分から) の状態の
               差分集合に必ず含まれることを乱数で確かめる。モデルの伝搬規則
               (S-box, 行列 M, 巡回の向き, Feistel の配線) が暗号と一致する確認。
2. scan      : 抽象伝搬を Python で直接実行して (i, j) 全組合せの不能差分を数える
               (--split で 1 ニブルの場合分けも。Splight_ID.mzn の SPLIT と同じ意味)。
               MiniZinc (phase2_scan.py) の結果と照合するための参照値。
3. check     : JSON (phase2_scan.py / phase1_rounds.py / ../SAT/IDC の出力) に載った
               不能差分を 1 つずつ再判定する (場合分けなし -> 前方 -> 後方の場合分け)。

状態は「差分の集合」(frozenset) をそのまま持ち, 演算のたびに
(ビットパターン {0,1,?}^4, 非零フラグ) の最小の包含集合へ丸める。
gen_tables.py の表とは独立に計算している。

例:
  python3 abstract_ref.py soundness -r 11 --trials 2000
  python3 abstract_ref.py scan -r 11 --mode nibble
  python3 abstract_ref.py scan -r 12 --rmin 9 --mode bit --split both
  python3 abstract_ref.py check results/ids_r11_bit.json
"""
import argparse
import importlib.util
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _load_ref():
    path = os.path.join(HERE, "..", "SAT", "DC", "splight.py")
    spec = importlib.util.spec_from_file_location("splight_ref", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


REF = _load_ref()
SBOX = REF.SBOX
ALL = frozenset(range(16))
NZ = frozenset(range(1, 16))
ZERO = frozenset([0])

_DDT = {a: frozenset(SBOX[x] ^ SBOX[x ^ a] for x in range(16)) for a in range(16)}


def make_round(domain):
    """domain 'nz' / 'bw' の丸め関数と演算を返す。"""
    cache = {}

    def hull(S):
        S = frozenset(S)
        if S in cache:
            return cache[S]
        fixed0 = fixed1 = 0
        for b in range(4):
            vs = {(x >> b) & 1 for x in S}
            if vs == {0}:
                fixed0 |= 1 << b
            elif vs == {1}:
                fixed1 |= 1 << b
        H = frozenset(x for x in range(16) if (x & fixed0) == 0 and (x & fixed1) == fixed1)
        keep_nz = (0 not in S) if domain == "nz" else (fixed1 != 0)
        if keep_nz:
            H = H - ZERO
        cache[S] = H
        return H

    def sbox(S):
        return hull(set().union(*[_DDT[a] for a in S]))

    def xor(S, T):
        return hull({a ^ b for a in S for b in T})

    return hull, sbox, xor


class Abstract:
    def __init__(self, domain="nz"):
        self.hull, self.sbox, self.xor = make_round(domain)

    def f(self, x):
        a = [self.sbox(v) for v in x]
        b = [None] * 8
        for o in (0, 4):
            x0, x1, x2, x3 = a[o:o + 4]
            b[o + 3] = self.xor(x0, x2)
            b[o + 0] = self.xor(b[o + 3], x3)
            b[o + 1] = x0
            b[o + 2] = self.xor(x1, x2)
        y = [self.sbox(v) for v in b]
        return a, b, y

    def forward(self, L, R, rounds):
        """L, R: 8 個の集合。各ラウンドの dict(L, R, S1, M, F, T) のリストを返す (長さ rounds+1)。"""
        L = [self.hull(v) for v in L]
        R = [self.hull(v) for v in R]
        st = []
        for r in range(rounds):
            a, b, y = self.f(L)
            t = [self.xor(y[j], R[j]) for j in range(8)]
            st.append({"L": L, "R": R, "S1": a, "M": b, "F": y, "T": t})
            L, R = [t[(j + 2) % 8] for j in range(8)], L
        st.append({"L": L, "R": R})
        return st

    def backward(self, L, R, rounds):
        L = [self.hull(v) for v in L]
        R = [self.hull(v) for v in R]
        st = [None] * (rounds + 1)
        st[rounds] = {"L": L, "R": R}
        for r in range(rounds - 1, -1, -1):
            Lp = R
            a, b, y = self.f(Lp)
            t = [None] * 8
            for j in range(8):
                t[(j + 2) % 8] = L[j]
            Rp = [self.xor(t[j], y[j]) for j in range(8)]
            st[r] = {"L": Lp, "R": Rp, "S1": a, "M": b, "F": y, "T": t}
            L, R = Lp, Rp
        return st

    def clashes(self, inL, inR, outL, outR, rounds):
        fw = self.forward(inL, inR, rounds)
        bw = self.backward(outL, outR, rounds)
        out = []
        for r in range(rounds + 1):
            for k in fw[r]:
                for j in range(8):
                    if not (fw[r][k][j] & bw[r][k][j]):
                        out.append((r, k, j))
        return out


# ---- 境界の集合 ----------------------------------------------------------------
def bit_boundary(p):
    v = [ZERO] * 16
    q, b = divmod(p, 4)
    v[q] = frozenset([8 >> b])
    return v[:8], v[8:]


def nib_boundary(q, domain):
    v = [ZERO] * 16
    v[q] = NZ if domain == "nz" else ALL
    return v[:8], v[8:]


def words_boundary(dl, dr):
    ns = REF.nibbles(dl) + REF.nibbles(dr)
    v = [frozenset([n]) for n in ns]
    return v[:8], v[8:]


# ---- 1. soundness ---------------------------------------------------------------
def concrete_trace(left, right, keys):
    """各ラウンドの (L, R, S1, M, F, T) をニブル列で返す。"""
    tr = []
    for k in keys:
        a = REF.s_layer(left)
        b = REF.l_layer(a)
        y = REF.s_layer(b ^ k)
        t = y ^ right
        tr.append({"L": REF.nibbles(left), "R": REF.nibbles(right), "S1": REF.nibbles(a),
                   "M": REF.nibbles(b), "F": REF.nibbles(y), "T": REF.nibbles(t)})
        left, right = REF.rotl32(t, 4 * REF.SHIFT_NIBBLES), left
        # 参照実装 encrypt_rounds と同じ更新式であることを確認
    tr.append({"L": REF.nibbles(left), "R": REF.nibbles(right)})
    return tr


def cmd_soundness(args):
    rng = random.Random(args.seed)
    for domain in ("nz", "bw"):
        A = Abstract(domain)
        bad = 0
        for t in range(args.trials):
            keys = [rng.getrandbits(32) for _ in range(args.rounds)]
            # 入力差分: 1 ビット / 1 ニブル (任意の非零) / 乱数 をまぜる
            kind = t % 3
            if kind == 0:
                p = rng.randrange(64)
                inL, inR = bit_boundary(p)
                dl, dr = REF.word([next(iter(s)) for s in inL]), REF.word([next(iter(s)) for s in inR])
            elif kind == 1:
                q = rng.randrange(16)
                inL, inR = nib_boundary(q, domain)
                val = rng.randrange(1, 16) << (4 * (7 - q % 8))
                dl, dr = (val, 0) if q < 8 else (0, val)
            else:
                dl, dr = rng.getrandbits(32), rng.getrandbits(32)
                inL, inR = words_boundary(dl, dr)
            x0, x1 = rng.getrandbits(32), rng.getrandbits(32)
            ta = concrete_trace(x0, x1, keys)
            tb = concrete_trace(x0 ^ dl, x1 ^ dr, keys)
            # 参照実装 encrypt_rounds と一致するか
            l, r = REF.encrypt_rounds(x0, x1, keys)
            assert (REF.nibbles(l), REF.nibbles(r)) == (ta[-1]["L"], ta[-1]["R"])
            diff = [{k: [a ^ b for a, b in zip(ta[r][k], tb[r][k])] for k in ta[r]}
                    for r in range(len(ta))]
            fw = A.forward(inL, inR, args.rounds)
            outL = [frozenset([v]) for v in diff[-1]["L"]]
            outR = [frozenset([v]) for v in diff[-1]["R"]]
            bw = A.backward(outL, outR, args.rounds)
            for r in range(args.rounds + 1):
                for k in diff[r]:
                    for j in range(8):
                        v = diff[r][k][j]
                        if v not in fw[r][k][j] or v not in bw[r][k][j]:
                            bad += 1
                            if bad <= 5:
                                print(f"  NG domain={domain} r={r} {k}[{j}] diff={v:x}")
        print(f"[soundness] domain={domain}: {args.trials} 対 x {args.rounds} ラウンド, "
              f"違反 {bad} 件 -> {'OK' if bad == 0 else 'NG'}")
        if bad:
            sys.exit(1)


# ---- 2. scan ----------------------------------------------------------------------
def scan(rounds, mode, domain):
    A = Abstract(domain)
    N = 64 if mode == "bit" else 16
    bnd = (lambda p: bit_boundary(p)) if mode == "bit" else (lambda q: nib_boundary(q, domain))
    fws = {i: A.forward(*bnd(i), rounds) for i in range(N)}
    bws = {j: A.backward(*bnd(j), rounds) for j in range(N)}
    found = []
    for i in range(N):
        for j in range(N):
            fw, bw = fws[i], bws[j]
            hit = any(not (fw[r][k][q] & bw[r][k][q])
                      for r in range(rounds + 1) for k in fw[r] for q in range(8))
            if hit:
                found.append((i, j))
    return found


# ---- 場合分け (Splight_ID.mzn の SPLIT=1/2 と同じ意味) -----------------------------
def _mask(S):
    m = 0
    for x in S:
        m |= 1 << x
    return m


KINDS = ("L", "R", "S1", "M", "F", "T")


def trace_vec(tr, rounds):
    """抽象状態の列を (位置数,) の 16 ビットマスク配列にする (並び順は固定)。"""
    import numpy as np
    v = []
    for r in range(rounds + 1):
        for k in KINDS:
            if k in tr[r]:
                v += [_mask(S) for S in tr[r][k]]
            else:
                v += [0xFFFF] * 8      # 最終ラウンドの S1..T は無い -> 全集合 (矛盾しない)
    return np.array(v, dtype=np.uint16)


def split_scan(rounds, mode, domain, which=("fw", "bw")):
    """場合分けなし + 前方/後方の 1 ニブル場合分けで示せる (i, j) を返す。
    戻り値: dict (i, j) -> 'base' | 'split-fw' | 'split-bw'"""
    import numpy as np
    A = Abstract(domain)
    N = 64 if mode == "bit" else 16
    bnd = (lambda p: bit_boundary(p)) if mode == "bit" else (lambda q: nib_boundary(q, domain))
    fws = [A.forward(*bnd(i), rounds) for i in range(N)]
    bws = [A.backward(*bnd(j), rounds) for j in range(N)]
    FV = np.stack([trace_vec(t, rounds) for t in fws])          # (N, P)
    BV = np.stack([trace_vec(t, rounds) for t in bws])

    def clash_rows(vec, other):          # vec: (P,), other: (N, P) -> (N,) bool
        return ((other & vec) == 0).any(axis=1)

    res = {}
    for i in range(N):
        for j in np.nonzero(clash_rows(FV[i], BV))[0]:
            res[(i, int(j))] = "base"

    if "fw" in which:
        for i in range(N):
            fw = fws[i]
            proven = np.zeros(N, dtype=bool)
            for m in range(rounds + 1):
                for h in ("L", "R"):
                    for q in range(8):
                        S = fw[m][h][q]
                        ok = np.ones(N, dtype=bool)
                        for v in S:
                            L, R = list(fw[m]["L"]), list(fw[m]["R"])
                            (L if h == "L" else R)[q] = frozenset([v])
                            tail = A.forward(L, R, rounds - m)
                            vec = trace_vec(fw[:m] + tail, rounds)
                            ok &= clash_rows(vec, BV)
                            if not ok.any():
                                break
                        proven |= ok
            for j in np.nonzero(proven)[0]:
                res.setdefault((i, int(j)), "split-fw")

    if "bw" in which:
        for j in range(N):
            bw = bws[j]
            proven = np.zeros(N, dtype=bool)
            for m in range(rounds + 1):
                for h in ("L", "R"):
                    for q in range(8):
                        S = bw[m][h][q]
                        ok = np.ones(N, dtype=bool)
                        for v in S:
                            L, R = list(bw[m]["L"]), list(bw[m]["R"])
                            if h == "L":
                                L[q] = frozenset([v])
                                if m < rounds:              # R_m = T_m xor F(L_m) を取り直す
                                    _, _, y = A.f(L)
                                    R = [A.xor(bw[m]["T"][x], y[x]) for x in range(8)]
                            else:
                                R[q] = frozenset([v])
                            head = A.backward(L, R, m)    # ラウンド 0..m
                            vec = trace_vec(head + bw[m + 1:], rounds)
                            ok &= clash_rows(vec, FV)
                            if not ok.any():
                                break
                        proven |= ok
            for i in np.nonzero(proven)[0]:
                res.setdefault((int(i), j), "split-bw")
    return res


def split_proves(A, inb, outb, rounds, which):
    """1 組 (入力境界, 出力境界) を 1 ニブルの場合分けで示せるか。示せた位置を返す (無ければ None)。"""
    fw = A.forward(*inb, rounds)
    bw = A.backward(*outb, rounds)
    FV, BV = trace_vec(fw, rounds), trace_vec(bw, rounds)
    if which == "fw":
        for m in range(rounds + 1):
            for h in ("L", "R"):
                for q in range(8):
                    good = True
                    for v in fw[m][h][q]:
                        L, R = list(fw[m]["L"]), list(fw[m]["R"])
                        (L if h == "L" else R)[q] = frozenset([v])
                        vec = trace_vec(fw[:m] + A.forward(L, R, rounds - m), rounds)
                        if not ((vec & BV) == 0).any():
                            good = False
                            break
                    if good:
                        return (m, h, q)
    else:
        for m in range(rounds + 1):
            for h in ("L", "R"):
                for q in range(8):
                    good = True
                    for v in bw[m][h][q]:
                        L, R = list(bw[m]["L"]), list(bw[m]["R"])
                        if h == "L":
                            L[q] = frozenset([v])
                            if m < rounds:
                                _, _, y = A.f(L)
                                R = [A.xor(bw[m]["T"][x], y[x]) for x in range(8)]
                        else:
                            R[q] = frozenset([v])
                        vec = trace_vec(A.backward(L, R, m) + bw[m + 1:], rounds)
                        if not ((vec & FV) == 0).any():
                            good = False
                            break
                    if good:
                        return (m, h, q)
    return None


def cmd_scan(args):
    name = (lambda p: f"L{p}" if p < 32 else f"R{p - 32}") if args.mode == "bit" else \
           (lambda q: f"L[{q}]" if q < 8 else f"R[{q - 8}]")
    for r in range(args.rmin or args.rounds, args.rounds + 1):
        N = 64 if args.mode == "bit" else 16
        if args.split == "none":
            found = scan(r, args.mode, args.domain)
            extra = ""
        else:
            which = ("fw", "bw") if args.split == "both" else (args.split,)
            res = split_scan(r, args.mode, args.domain, which)
            found = sorted(res)
            cnt = {m: sum(1 for x in res.values() if x == m) for m in ("base", "split-fw", "split-bw")}
            extra = "  (" + ", ".join(f"{m}: {c}" for m, c in cnt.items()) + ")"
        print(f"r={r:2d} mode={args.mode} domain={args.domain} split={args.split}: "
              f"不能差分 {len(found)} / {N * N}{extra}")
    if args.list:
        for i, j in found:
            print(f"  {name(i)} -/-> {name(j)}")
    if args.json:
        json.dump({"rounds": args.rounds, "mode": args.mode, "domain": args.domain,
                   "pairs": [[i, j] for i, j in found]}, open(args.json, "w"))


# ---- 3. check ---------------------------------------------------------------------
def cmd_check(args):
    d = json.load(open(args.file))
    domain = d.get("domain", "nz")
    A = Abstract(domain)
    pairs = d.get("pairs")
    if pairs is None:                                 # phase1_rounds.py の出力
        last = [x for x in d["results"] if x["status"] == "SAT"][-1]
        rounds, pairs = last["rounds"], last["ids"]
    else:
        rounds = d["rounds"]
    ok = 0
    for p in pairs:
        if "in" in p:                                  # 厳密差分 (bit)
            inb, outb = words_boundary(*p["in"]), words_boundary(*p["out"])
        else:                                          # 切詰 (nibble)
            iq = p.get("in_nibbles", p.get("in_pos", [p.get("i")]))
            oq = p.get("out_nibbles", p.get("out_pos", [p.get("j")]))
            act = NZ if domain == "nz" else ALL
            vi = [act if q in iq else ZERO for q in range(16)]
            vo = [act if q in oq else ZERO for q in range(16)]
            inb, outb = (vi[:8], vi[8:]), (vo[:8], vo[8:])
        c = A.clashes(*inb, *outb, rounds)
        how = "base" if c else None
        if not c:
            for w in ("fw", "bw"):
                loc = split_proves(A, inb, outb, rounds, w)
                if loc:
                    how = f"split-{w} round {loc[0]} {loc[1]}[{loc[2]}]"
                    break
        ok += bool(how)
        if args.verbose or not how:
            print(f"  {p.get('in_name')} -> {p.get('out_name')}: "
                  f"{how or '矛盾なし (この抽象伝搬では示せない)'}"
                  + (f"  (CP: {p['method']})" if "method" in p else ""))
    print(f"[check] {args.file}: {rounds} ラウンド, {ok} / {len(pairs)} 組で矛盾を再確認")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("soundness")
    s.add_argument("-r", "--rounds", type=int, default=11)
    s.add_argument("--trials", type=int, default=1000)
    s.add_argument("--seed", type=int, default=1)
    s.set_defaults(func=cmd_soundness)
    c = sub.add_parser("scan")
    c.add_argument("-r", "--rounds", type=int, required=True)
    c.add_argument("--rmin", type=int, default=None, help="rmin..rounds を順に数える")
    c.add_argument("--mode", choices=("bit", "nibble"), default="nibble")
    c.add_argument("--domain", choices=("nz", "bw"), default="nz")
    c.add_argument("--split", choices=("none", "fw", "bw", "both"), default="none")
    c.add_argument("--list", action="store_true")
    c.add_argument("--json", default=None)
    c.set_defaults(func=cmd_scan)
    k = sub.add_parser("check")
    k.add_argument("file")
    k.add_argument("-v", "--verbose", action="store_true")
    k.set_defaults(func=cmd_check)
    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
