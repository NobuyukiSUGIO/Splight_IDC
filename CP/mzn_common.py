"""Splight_ID.mzn を呼び出すドライバ群の共通部分。

MiniZinc 実行ファイルの探し方 (先に見つかったもの):
  1. --minizinc で与えたパス (AppImage でもよい)
  2. 環境変数 MINIZINC
  3. PATH 上の minizinc
  4. ~/Applications/MiniZincIDE-*.AppImage
AppImage は argv[0] を "minizinc" にして起動すると IDE ではなく minizinc
コマンドとして動く (AppRun が argv[0] の basename で実行ファイルを選ぶ)。
"""
import glob
import os
import shutil
import subprocess
import time

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL = os.path.join(HERE, "Splight_ID.mzn")
TABLES = os.path.join(HERE, "splight_tables.mzn")

STATUS_SAT, STATUS_UNSAT, STATUS_UNKNOWN, STATUS_ERROR = "SAT", "UNSAT", "UNKNOWN", "ERROR"


def find_minizinc(user=None):
    cands = []
    if user:
        cands.append(user)
    if os.environ.get("MINIZINC"):
        cands.append(os.environ["MINIZINC"])
    w = shutil.which("minizinc")
    if w:
        cands.append(w)
    cands += sorted(glob.glob(os.path.expanduser("~/Applications/MiniZincIDE-*.AppImage")),
                    reverse=True)
    for c in cands:
        c = shutil.which(c) or c
        if os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    raise SystemExit("minizinc が見つかりません。--minizinc か環境変数 MINIZINC で指定してください。")


def ensure_tables():
    if not os.path.exists(TABLES):
        subprocess.run(["python3", os.path.join(HERE, "gen_tables.py")], check=True)


def run_model(minizinc, params, solver="gecode", parallel=1, time_limit=0, all_solutions=False):
    """Splight_ID.mzn を params (dict: RND, MODE, NZ, MAXIN, MAXOUT, INPOS, OUTPOS) で実行。
    戻り値: (status, solutions(list of str), stdout, stderr, elapsed)"""
    ensure_tables()
    cmd = ["minizinc", "--solver", solver]
    if parallel > 1:
        cmd += ["-p", str(parallel)]
    if time_limit:
        cmd += ["--time-limit", str(int(time_limit * 1000))]
    if all_solutions:
        cmd += ["-a"]
    for k, v in params.items():
        if isinstance(v, bool):
            v = "true" if v else "false"
        cmd += ["-D", f"{k}={v}"]
    cmd.append(MODEL)
    t0 = time.time()
    try:
        r = subprocess.run(cmd, executable=minizinc, capture_output=True, text=True, cwd=HERE)
        rc, out, err = r.returncode, r.stdout, r.stderr
    except OSError as e:
        rc, out, err = -1, "", str(e)
    dt = time.time() - t0
    sols = [s.strip("\n") for s in out.split("----------")[:-1]] if "----------" in out else []
    if rc != 0:
        status = STATUS_ERROR
    elif sols:
        status = STATUS_SAT
    elif "=====UNSATISFIABLE=====" in out:
        status = STATUS_UNSAT
    else:
        status = STATUS_UNKNOWN
    printable = ["minizinc"] + cmd[1:]
    return status, sols, out, err, dt, " ".join(printable)


SPLITS = {"none": [0], "fw": [0, 1], "bw": [0, 2], "both": [0, 1, 2]}
SPLIT_NAME = {0: "base", 1: "split-fw", 2: "split-bw"}


def run_with_split(minizinc, params, split="both", **kw):
    """SPLIT=0 (場合分けなし) から順に試し, 最初に SAT になった方法で返す。
    戻り値: (status, method, solutions, stdout, stderr, elapsed_total, cmd)"""
    total = 0.0
    last = None
    for sp in SPLITS[split]:
        st, sols, out, err, dt, cmd = run_model(minizinc, dict(params, SPLIT=sp), **kw)
        total += dt
        last = (st, SPLIT_NAME[sp], sols, out, err, total, cmd)
        if st != STATUS_UNSAT:          # SAT / UNKNOWN / ERROR ならそこで止める
            return last
    return last


def parse_boundary(sol):
    """解の 'BOUNDARY a,b,...|c,d,...' 行から (入力 16 状態, 出力 16 状態) を取り出す。"""
    for line in sol.splitlines():
        if line.startswith("BOUNDARY"):
            a, b = line[len("BOUNDARY"):].split("|")
            return ([int(x) for x in a.split(",")], [int(x) for x in b.split(",")])
    raise ValueError("BOUNDARY line not found")


# ---- 表示 / 名前 -------------------------------------------------------------
def bit_name(p):
    return f"L{p}" if p < 32 else f"R{p - 32}"


def nib_name(q):
    return f"L[{q}]" if q < 8 else f"R[{q - 8}]"


def bit_to_words(p):
    """ビット位置 p (0 = L の MSB) -> (dl, dr)"""
    v = 1 << (63 - p)
    return v >> 32, v & 0xFFFFFFFF


def active_positions(states, mode):
    """境界の 16 状態から活性位置のリストを返す (bit: 0..63, nibble: 0..15)。"""
    if mode == "nibble":
        return [q for q, s in enumerate(states) if s != 0]
    pos = []
    for q, s in enumerate(states):
        assert 0 <= s <= 15, "bit モードの境界は厳密値 (状態 0..15)"
        for b in range(4):
            if (s >> (3 - b)) & 1:
                pos.append(4 * q + b)
    return pos


def states_to_words(states):
    """bit モードの境界 16 状態 (= ニブル値) -> (dl, dr)"""
    w = 0
    for s in states:
        w = (w << 4) | s
    return w >> 32, w & 0xFFFFFFFF
