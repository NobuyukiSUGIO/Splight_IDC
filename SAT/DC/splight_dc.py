#!/usr/bin/env python3
"""
Splight の差分特性探索 (SAT, Kissat)。

SAND の差分特性探索 (SAND/SAT/DC/SAND_DC_repo) と同じ方針で, ビット単位の
差分伝搬を CNF で表し, 特性の重み (-log2 p) を逐次カウンタ (sequential counter)
で上から抑えて Kissat で解く。

ラウンド関数 (差分では鍵加算は消える):
    ΔL_r = SHI^2( S( L( S(ΔL_{r-1}) ) ) xor ΔR_{r-1} ),   ΔR_r = ΔL_{r-1}
1 ラウンドあたり S-box は 2 層 x 8 個 = 16 個。

S-box (表 III の S3) の DDT の非零要素は 16, 4, 2 なので, 各 S-box 遷移の重みは
0 (非活性), 2 (確率 2^-2), 3 (確率 2^-3) のいずれか。S-box ごとに
    a : 活性 (入力差分 != 0)        e : 確率 2^-3 の遷移
の 2 変数を置き, 重み = 2a + e をカウンタへ [a, a, e] として入れる。
--active を付けると数える対象を [a] のみに変え, 最小活性 S-box 数 (論文表 V) を求める。

S-box の CNF は DDT から実行時に生成し (素内含項 + 貪欲被覆), 全 2^10 割当を
列挙して DDT と完全一致することを毎回検査する (SAND の verify_ssb_model と同じ考え方)。

使い方 (例):
    # r ラウンドの最小重みを下から順に探す (B[1..r] は bounds ファイルを利用/更新)
    python3 splight_dc.py bounds -r 10
    python3 splight_dc.py bounds -r 12 --active          # 活性 S-box 数 (表 V)

    # r ラウンド, 重み <= w の特性を 1 本求める (w 省略時は最小重みを探す)
    python3 splight_dc.py search -r 6 -w 40
    python3 splight_dc.py search -r 6 --in 80000000,00000000 --out 03000200,00100010 --active -w 16

    # 入出力差分を固定して特性を列挙し, 差分確率 (クラスタ) を見積もる
    python3 splight_dc.py search -r 5 --in ... --out ... -w 40 --enumerate 100

    # 見つけた特性を JSON に保存し, verify_trail.py で独立に検証する
    python3 splight_dc.py search -r 6 --json trail_r6.json
    python3 verify_trail.py trail_r6.json --experiment
"""
import argparse
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

# ----------------------------------------------------------------------------
# 暗号の定数 (splight.py とは意図的に独立に記述する)
# ----------------------------------------------------------------------------
SBOX = [0xA, 0xD, 0xC, 0xF, 0x9, 0xE, 0x1, 0x0, 0x7, 0x2, 0x5, 0x4, 0x3, 0x6, 0xB, 0x8]
# 列混合 M (式 (9)) の各出力ニブルが依存する入力ニブル
#   y0 = x0^x2^x3, y1 = x0, y2 = x1^x2, y3 = x0^x2
M_ROWS = [(0, 2, 3), (0,), (1, 2), (0, 2)]
SHIFT_BITS = 8                      # SHI^2 = 8 ビット左巡回
NIB = 8                             # 半ブロック中のニブル数
HALF = 32

HERE = os.path.dirname(os.path.abspath(__file__))


# ----------------------------------------------------------------------------
# S-box の DDT と CNF
# ----------------------------------------------------------------------------
def sbox_ddt():
    t = [[0] * 16 for _ in range(16)]
    for a in range(16):
        for x in range(16):
            t[a][SBOX[x] ^ SBOX[x ^ a]] += 1
    return t


def sbox_valid_points():
    """(x0..x3, y0..y3, a, e) の有効点集合。x0, y0 が MSB。"""
    ddt = sbox_ddt()
    pts = set()
    for dx in range(16):
        for dy in range(16):
            c = ddt[dx][dy]
            if c == 0:
                continue
            a = 1 if dx else 0
            e = 1 if c == 2 else 0
            assert c in (16, 4, 2), "想定外の DDT 要素"
            bits = [(dx >> (3 - k)) & 1 for k in range(4)] + \
                   [(dy >> (3 - k)) & 1 for k in range(4)] + [a, e]
            pts.add(tuple(bits))
    return pts


_SBOX_CNF = None


def sbox_cnf():
    """
    有効点集合を正確に表す CNF (変数番号 1..10 = x0..x3, y0..y3, a, e) を生成する。
    1) 有効点を一つも含まない部分立方体 (= 節) をすべて列挙し, 極大なもの (素内含項)
       だけを残す。 2) 無効点をすべて覆うように貪欲に節を選ぶ。
    """
    global _SBOX_CNF
    if _SBOX_CNF is not None:
        return _SBOX_CNF
    n = 10
    valid = sbox_valid_points()
    allpts = list(itertools.product((0, 1), repeat=n))
    invalid = [p for p in allpts if p not in valid]

    # 節 = 各変数について {0: 正リテラル(=値0の点を排除), 1: 負リテラル, None: 不出現}
    # 節が排除する点 = すべてのリテラルが偽になる点 = 各出現変数が指定値を取る点
    def excluded(cube):
        return all(any(p[i] != v for i, v in enumerate(cube) if v is not None) for p in valid)

    cubes = []
    for cube in itertools.product((None, 0, 1), repeat=n):
        if all(v is None for v in cube):
            continue
        if excluded(cube):
            cubes.append(cube)
    cube_set = set(cubes)

    def is_prime(cube):
        for i, v in enumerate(cube):
            if v is None:
                continue
            c2 = list(cube)
            c2[i] = None
            if tuple(c2) in cube_set:
                return False
        return True

    primes = [c for c in cubes if is_prime(c)]

    def covers(cube, p):
        return all(v is None or p[i] == v for i, v in enumerate(cube))

    remaining = set(invalid)
    chosen = []
    cover_sets = [(c, {p for p in invalid if covers(c, p)}) for c in primes]
    while remaining:
        best = max(cover_sets, key=lambda cs: (len(cs[1] & remaining),
                                               -sum(v is not None for v in cs[0])))
        gained = best[1] & remaining
        assert gained
        chosen.append(best[0])
        remaining -= gained

    clauses = []
    for cube in chosen:
        clause = []
        for i, v in enumerate(cube):
            if v is None:
                continue
            clause.append(-(i + 1) if v == 1 else (i + 1))
        clauses.append(clause)
    _SBOX_CNF = clauses
    return clauses


def verify_sbox_cnf(verbose=True):
    """全 2^10 割当で CNF の解集合 = DDT の有効点集合 を確認する (証明であって標本ではない)。"""
    clauses = sbox_cnf()
    valid = sbox_valid_points()
    models = set()
    for p in itertools.product((0, 1), repeat=10):
        if all(any((p[abs(l) - 1] == 1) == (l > 0) for l in c) for c in clauses):
            models.add(p)
    if models != valid:
        raise AssertionError(f"S-box CNF が DDT と一致しない: 余分 {len(models - valid)}, "
                             f"不足 {len(valid - models)}")
    if verbose:
        print(f"S-box CNF verified: {len(valid)} valid transitions, {len(clauses)} clauses, "
              f"all 2^10 assignments checked")


# ----------------------------------------------------------------------------
# SAT モデル
# ----------------------------------------------------------------------------
def find_kissat():
    for cand in (os.environ.get("KISSAT"), shutil.which("kissat"),
                 os.path.join(HERE, "..", "..", "..", "kissat", "build", "kissat")):
        if cand and os.path.exists(cand):
            return cand
    raise FileNotFoundError("kissat が見つからない (環境変数 KISSAT で指定可)")


class SplightDC:
    def __init__(self, rounds, objective="weight"):
        assert objective in ("weight", "active")
        self.R = rounds
        self.objective = objective
        self.nv = 0
        self.clauses = []
        self.counted = []              # カウンタに入れるリテラル (ラウンド順)
        self.round_end = []            # ラウンド k 終了時点の len(counted)
        self.counter = None
        self.build()

    # -- 基本部品 ---------------------------------------------------------------
    def new(self, n=1):
        vs = list(range(self.nv + 1, self.nv + n + 1))
        self.nv += n
        return vs

    def xor(self, ins, out):
        """out = XOR(ins)。ins は 1〜3 変数。"""
        k = len(ins)
        if k == 1:
            self.clauses += [[-ins[0], out], [ins[0], -out]]
            return
        vs = list(ins) + [out]
        # パリティが奇数になる割当を排除
        for bits in itertools.product((0, 1), repeat=k + 1):
            if sum(bits) % 2 == 1:
                self.clauses.append([v if b == 0 else -v for v, b in zip(vs, bits)])

    def sbox(self, xin, yout):
        """xin, yout: 4 変数 (MSB 先頭)。活性 a と重み 3 フラグ e を返す。"""
        a, e = self.new(2)
        m = list(xin) + list(yout) + [a, e]
        for c in sbox_cnf():
            self.clauses.append([m[abs(l) - 1] if l > 0 else -m[abs(l) - 1] for l in c])
        return a, e

    # -- ラウンド関数 -------------------------------------------------------------
    def build(self):
        self.L = [self.new(HALF)]          # ΔL_r (bit 0 = MSB)
        self.Rh = [self.new(HALF)]         # ΔR_r
        self.S1 = [None]                   # 第 1 S 層の出力差分
        self.LO = [None]                   # 線形層 L の出力差分
        self.S2 = [None]                   # 第 2 S 層の出力差分
        self.act = [None]                  # 各ラウンドの (a, e) x 16
        for r in range(1, self.R + 1):
            x = self.L[r - 1]
            s1 = self.new(HALF)
            s2 = self.new(HALF)
            ae = []
            for j in range(NIB):
                ae.append(self.sbox(x[4 * j:4 * j + 4], s1[4 * j:4 * j + 4]))
            # 線形層: y1 = x0 は変数を共有, それ以外は新変数 + XOR
            lo = [None] * HALF
            for col in range(2):
                for row, deps in enumerate(M_ROWS):
                    for b in range(4):
                        ins = [s1[4 * (4 * col + d) + b] for d in deps]
                        if len(ins) == 1:
                            lo[4 * (4 * col + row) + b] = ins[0]
                        else:
                            (v,) = self.new()
                            self.xor(ins, v)
                            lo[4 * (4 * col + row) + b] = v
            for j in range(NIB):
                ae.append(self.sbox(lo[4 * j:4 * j + 4], s2[4 * j:4 * j + 4]))
            # ΔL_r = rotl8(S2 xor ΔR_{r-1}),  ΔR_r = ΔL_{r-1}
            newL = self.new(HALF)
            for i in range(HALF):
                src = (i + SHIFT_BITS) % HALF
                self.xor([s2[src], self.Rh[r - 1][src]], newL[i])
            self.L.append(newL)
            self.Rh.append(x)
            self.S1.append(s1)
            self.LO.append(lo)
            self.S2.append(s2)
            self.act.append(ae)
            for a, e in ae:
                self.counted += [a, a, e] if self.objective == "weight" else [a]
            self.round_end.append(len(self.counted))
        # 自明解の排除: 入力差分 != 0
        self.clauses.append(self.L[0] + self.Rh[0])

    # -- 制約 -------------------------------------------------------------------
    def fix_state(self, r, dl, dr):
        for vars_, val in ((self.L[r], dl), (self.Rh[r], dr)):
            for i, v in enumerate(vars_):
                self.clauses.append([v] if (val >> (31 - i)) & 1 else [-v])

    def nibble_indicators(self, vars32):
        """32 ビットの差分変数から, 8 ニブルそれぞれの活性指示変数 (OR) を作る。"""
        ind = []
        for j in range(NIB):
            (a,) = self.new()
            bits = vars32[4 * j:4 * j + 4]
            for b in bits:
                self.clauses.append([-b, a])        # bit -> 活性ニブル
            self.clauses.append([-a] + bits)        # 活性ニブル -> いずれかのビット
            ind.append(a)
        return ind

    def limit_boundary_nibbles(self, r, max_nib, half="R"):
        """ラウンド r の境界 (half='L' なら ΔL_r, 'R' なら ΔR_r) の活性ニブル数を max_nib 以下に。"""
        vars32 = self.L[r] if half == "L" else self.Rh[r]
        ind = self.nibble_indicators(vars32)
        # ind の和 <= max_nib (逐次カウンタ, counted とは別に独立実装)
        n = len(ind)
        if max_nib >= n:
            return
        s = {}
        for i in range(1, n + 1):
            for j in range(1, min(i, max_nib + 1) + 1):
                (s[(i, j)],) = self.new()
        C = self.clauses
        C += [[-ind[0], s[(1, 1)]], [ind[0], -s[(1, 1)]]]
        for i in range(2, n + 1):
            x = ind[i - 1]
            C += [[-s[(i - 1, 1)], s[(i, 1)]], [-x, s[(i, 1)]], [s[(i - 1, 1)], x, -s[(i, 1)]]]
            for j in range(2, min(i, max_nib + 1) + 1):
                if (i - 1, j) in s:
                    C += [[-s[(i - 1, j)], s[(i, j)]], [-s[(i - 1, j - 1)], -x, s[(i, j)]],
                          [s[(i - 1, j)], s[(i - 1, j - 1)], -s[(i, j)]],
                          [s[(i - 1, j)], x, -s[(i, j)]]]
                else:
                    C += [[-s[(i - 1, j - 1)], -x, s[(i, j)]], [s[(i - 1, j - 1)], -s[(i, j)]],
                          [x, -s[(i, j)]]]
        C.append([-s[(n, max_nib + 1)]])

    def at_most(self, m, bounds=None):
        """
        counted の和 <= m を逐次カウンタで課す。
        bounds = {k: B[k]} (k < R) が与えられれば Matsui 型の枝刈りとして
        ラウンド 1..k の和 <= m - B[R-k] も課す (カウンタ補助変数の再利用)。
        """
        xs = self.counted
        n = len(xs)
        if m >= n:
            return
        s = {}
        for i in range(1, n + 1):
            for j in range(1, min(i, m + 1) + 1):
                (s[(i, j)],) = self.new()
        C = self.clauses
        C += [[-xs[0], s[(1, 1)]], [xs[0], -s[(1, 1)]]]
        for i in range(2, n + 1):
            x = xs[i - 1]
            C += [[-s[(i - 1, 1)], s[(i, 1)]], [-x, s[(i, 1)]], [s[(i - 1, 1)], x, -s[(i, 1)]]]
            for j in range(2, min(i, m + 1) + 1):
                if (i - 1, j) in s:
                    C += [[-s[(i - 1, j)], s[(i, j)]],
                          [-s[(i - 1, j - 1)], -x, s[(i, j)]],
                          [s[(i - 1, j)], s[(i - 1, j - 1)], -s[(i, j)]],
                          [s[(i - 1, j)], x, -s[(i, j)]]]
                else:   # j == i: s[i][i] = s[i-1][i-1] AND x
                    C += [[-s[(i - 1, j - 1)], -x, s[(i, j)]],
                          [s[(i - 1, j - 1)], -s[(i, j)]],
                          [x, -s[(i, j)]]]
        C.append([-s[(n, m + 1)]])
        if bounds:
            for k in range(1, self.R):
                if self.R - k not in bounds:
                    continue
                lim = m - bounds[self.R - k]
                nk = self.round_end[k - 1]
                if lim < 0:
                    C.append([])          # 充足不能
                elif (nk, lim + 1) in s:
                    C.append([-s[(nk, lim + 1)]])
        self.counter = s

    # -- 求解 -------------------------------------------------------------------
    def solve(self, extra=(), timeout=None):
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
            path = f.name
            cl = self.clauses + list(extra)
            f.write(f"p cnf {self.nv} {len(cl)}\n")
            for c in cl:
                f.write(" ".join(map(str, c)) + " 0\n")
        try:
            cmd = [find_kissat(), "-q"]
            if timeout:
                cmd.append(f"--time={int(timeout)}")
            out = subprocess.run(cmd + [path], capture_output=True, text=True).stdout
        finally:
            os.remove(path)
        if "s SATISFIABLE" in out:
            true = set()
            for line in out.splitlines():
                if line.startswith("v "):
                    true.update(int(t) for t in line[2:].split() if int(t) > 0)
            return True, true
        if "s UNSATISFIABLE" in out:
            return False, None
        return None, None                 # 時間切れ等

    # -- 解の取り出し -------------------------------------------------------------
    @staticmethod
    def val(vars_, model):
        v = 0
        for x in vars_:
            v = (v << 1) | (1 if x in model else 0)
        return v

    def extract(self, model):
        tr = {"cipher": "Splight", "rounds": self.R, "rounds_data": []}
        tr["input"] = [self.val(self.L[0], model), self.val(self.Rh[0], model)]
        total = 0
        nact = 0
        for r in range(1, self.R + 1):
            w = sum((2 + (1 if e in model else 0)) if a in model else 0 for a, e in self.act[r])
            na = sum(1 for a, _ in self.act[r] if a in model)
            total += w
            nact += na
            tr["rounds_data"].append({
                "r": r,
                "dL_in": self.val(self.L[r - 1], model), "dR_in": self.val(self.Rh[r - 1], model),
                "S1_out": self.val(self.S1[r], model), "L_out": self.val(self.LO[r], model),
                "S2_out": self.val(self.S2[r], model),
                "dL_out": self.val(self.L[r], model), "dR_out": self.val(self.Rh[r], model),
                "weight": w, "active": na})
        tr["output"] = [self.val(self.L[self.R], model), self.val(self.Rh[self.R], model)]
        tr["weight"] = total
        tr["active_sboxes"] = nact
        return tr

    def blocking_clause(self, model):
        """同じ特性 (全中間差分) を再び出さないための節。"""
        vs = list(self.L[0]) + list(self.Rh[0])
        for r in range(1, self.R + 1):
            vs += self.S1[r] + self.S2[r]
        return [-v if v in model else v for v in vs]


def h(x):
    return f"{x >> 16:04X} {x & 0xFFFF:04X}"


def print_trail(tr):
    print(f"{'r':>3} {'dL_r':>10} {'dR_r':>10} | {'S1 out':>10} {'L out':>10} {'S2 out':>10} "
          f"| {'act':>3} {'w':>3} {'log2 p':>7}")
    L, R = tr["input"]
    print(f"{0:>3} {h(L):>10} {h(R):>10} |")
    cum = 0
    for d in tr["rounds_data"]:
        cum += d["weight"]
        print(f"{d['r']:>3} {h(d['dL_out']):>10} {h(d['dR_out']):>10} | {h(d['S1_out']):>10} "
              f"{h(d['L_out']):>10} {h(d['S2_out']):>10} | {d['active']:>3} {d['weight']:>3} "
              f"{-cum:>7}")
    print(f"{tr['rounds']}-round characteristic: active S-boxes = {tr['active_sboxes']}, "
          f"p = 2^-{tr['weight']}")


# ----------------------------------------------------------------------------
# 下界 B[r] (Matsui 型) の逐次計算
# ----------------------------------------------------------------------------
def bounds_path(objective):
    return os.path.join(HERE, f"bounds_{objective}.json")


def load_bounds(objective):
    p = bounds_path(objective)
    if os.path.exists(p):
        return {int(k): v for k, v in json.load(open(p)).items()}
    return {}


def save_bounds(objective, b):
    json.dump({str(k): v for k, v in sorted(b.items())}, open(bounds_path(objective), "w"),
              indent=1)


def lower_bound(r, B):
    lb = B.get(r - 1, 0)
    for k in range(1, r):
        if k in B and r - k in B:
            lb = max(lb, B[k] + B[r - k])
    return lb


def min_search(r, objective, B, fix_in=None, fix_out=None, start=None, timeout=None,
               use_matsui=True, verbose=True):
    """w = start, start+1, ... と増やし最初に SAT となる w と特性を返す。"""
    w = lower_bound(r, B) if start is None else start
    unit = "active S-boxes" if objective == "active" else "weight"
    while True:
        m = SplightDC(r, objective)
        if fix_in:
            m.fix_state(0, *fix_in)
        if fix_out:
            m.fix_state(r, *fix_out)
        m.at_most(w, B if (use_matsui and not fix_in and not fix_out) else None)
        t0 = time.time()
        sat, model = m.solve(timeout=timeout)
        dt = time.time() - t0
        if verbose:
            st = {True: "SAT", False: "UNSAT", None: "UNKNOWN(timeout)"}[sat]
            print(f"  r={r:2d} {unit} <= {w:3d}: {st:16s} ({dt:8.1f} s, vars={m.nv}, "
                  f"clauses={len(m.clauses)})", flush=True)
        if sat is None:
            return None, None
        if sat:
            return w, m.extract(model)
        w += 1


def cmd_bounds(args):
    obj = "active" if args.active else "weight"
    verify_sbox_cnf()
    B = load_bounds(obj) if not args.fresh else {}
    print(f"objective = {obj}, 既知の下界: {B}")
    for r in range(1, args.rounds + 1):
        if r in B:
            continue
        w, tr = min_search(r, obj, B, timeout=args.timeout, use_matsui=not args.no_matsui)
        if w is None:
            print(f"r={r}: 時間切れのため中断")
            break
        B[r] = w
        save_bounds(obj, B)
        print_trail(tr)
        print("-" * 78, flush=True)
    print(f"\n{'r':>3} {'B[r]':>5}" + ("   (= 最小活性 S-box 数)" if args.active
                                      else "   (= 最小重み, 最良特性確率 2^-B[r])"))
    for r in sorted(B):
        print(f"{r:>3} {B[r]:>5}")


def parse_pair(s):
    if s is None:
        return None
    a, b = s.replace(" ", "").split(",")
    return int(a, 16), int(b, 16)


def cmd_search(args):
    obj = "active" if args.active else "weight"
    verify_sbox_cnf()
    fin, fout = parse_pair(args.input), parse_pair(args.output)
    if args.weight is None:
        B = load_bounds(obj)
        w, tr = min_search(args.rounds, obj, B, fin, fout, timeout=args.timeout)
        if w is None:
            print("時間切れ")
            return
        print(f"最小 {obj} = {w}")
    else:
        m = SplightDC(args.rounds, obj)
        if fin:
            m.fix_state(0, *fin)
        if fout:
            m.fix_state(args.rounds, *fout)
        m.at_most(args.weight)
        print(f"Solving: rounds={args.rounds}, {obj} <= {args.weight}, vars={m.nv}, "
              f"clauses={len(m.clauses)}")
        sat, model = m.solve(timeout=args.timeout)
        if not sat:
            print({False: "UNSAT", None: "UNKNOWN (timeout)"}[sat])
            return
        tr = m.extract(model)
    print_trail(tr)
    if args.json:
        json.dump(tr, open(args.json, "w"), indent=1)
        print(f"saved -> {args.json}")
    if args.enumerate:
        enumerate_trails(args, obj, fin, fout, tr)


def enumerate_trails(args, obj, fin, fout, first):
    """同じ制約の下で特性を最大 N 本列挙する (Kissat を毎回呼び直す素朴な方式)。"""
    limit = args.weight if args.weight is not None else first["weight" if obj == "weight"
                                                              else "active_sboxes"]
    m = SplightDC(args.rounds, obj)
    if fin:
        m.fix_state(0, *fin)
    if fout:
        m.fix_state(args.rounds, *fout)
    m.at_most(limit)
    blocks, trails = [], []
    while len(trails) < args.enumerate:
        sat, model = m.solve(extra=blocks, timeout=args.timeout)
        if not sat:
            if sat is None:
                print("timeout during enumeration")
            break
        tr = m.extract(model)
        trails.append(tr)
        blocks.append(m.blocking_clause(model))
    from collections import Counter
    hist = Counter(t["weight"] for t in trails)
    print(f"\n列挙: {len(trails)} 本 ({'打ち切り' if len(trails) >= args.enumerate else '完全'})")
    for w in sorted(hist):
        print(f"  weight {w}: {hist[w]} 本")
    if fin and fout:
        import math
        p = sum(2.0 ** -t["weight"] for t in trails)
        print(f"  固定した (ΔP, ΔC) に対する特性確率の和 = 2^{math.log2(p):.3f}")
    if args.json:
        base, ext = os.path.splitext(args.json)
        json.dump(trails, open(base + "_enum" + ext, "w"), indent=1)


def main():
    ap = argparse.ArgumentParser(description="Splight differential characteristic search (SAT)")
    sub = ap.add_subparsers(dest="cmd", required=True)

    b = sub.add_parser("bounds", help="r = 1, 2, ... の最小重み (または最小活性 S-box 数) を求める")
    b.add_argument("-r", "--rounds", type=int, required=True)
    b.add_argument("--active", action="store_true", help="重みでなく活性 S-box 数を数える")
    b.add_argument("--timeout", type=int, default=None, help="1 回の Kissat 呼び出しの秒数上限")
    b.add_argument("--fresh", action="store_true", help="保存済みの下界を使わない")
    b.add_argument("--no-matsui", action="store_true", help="Matsui 型枝刈りを使わない")
    b.set_defaults(func=cmd_bounds)

    s = sub.add_parser("search", help="特性を 1 本 (または列挙) 求める")
    s.add_argument("-r", "--rounds", type=int, required=True)
    s.add_argument("-w", "--weight", type=int, default=None,
                   help="重み (--active なら活性 S-box 数) の上限。省略時は最小値を探す")
    s.add_argument("--active", action="store_true")
    s.add_argument("--in", dest="input", default=None, help="入力差分 'ΔL,ΔR' (16 進)")
    s.add_argument("--out", dest="output", default=None, help="出力差分 'ΔL,ΔR' (16 進)")
    s.add_argument("--json", default=None, help="特性を JSON で保存")
    s.add_argument("--enumerate", type=int, default=0, help="特性を最大 N 本列挙")
    s.add_argument("--timeout", type=int, default=None)
    s.set_defaults(func=cmd_search)

    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
