#!/usr/bin/env python3
"""Splight 17R 不能差分鍵回復攻撃 (r_in=3, r_Δ=11, r_out=3) の境界詳細と健全性確認。
idc_attack_estimate.py の伝搬を再利用し, (1) 各ラウンドの活性ニブルと推測鍵ニブル,
(2) 実暗号の差分が truncated 境界集合に必ず入ること, を表示・検査する。"""
import importlib.util, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
def load(name, path):
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m); return m
est = load("est", os.path.join(HERE, "idc_attack_estimate.py"))
sp = est._m

def show(jin, jout, rin=3, rout=3):
    print(f"ID: R[{jin}] -/-> L[{jout}]  (r_in={rin}, r_out={rout})")
    La, Ra = set(), {jin}
    print(" plaintext side (backward from distinguisher input):")
    rows = []
    for r in range(rin):
        La, Ra, kn = est.dec_round(La, Ra)
        rows.append((rin - 1 - r, sorted(La), sorted(Ra), sorted(kn)))
    for rd, l, r_, k in reversed(rows):
        print(f"   round {rd}: key nibbles {k}   state before round: L={l} R={r_}")
    din = 4 * (len(La) + len(Ra))
    La2, Ra2 = {jout}, set()
    print(" ciphertext side (forward from distinguisher output):")
    for r in range(rout):
        La2, Ra2, kn = est.enc_round(La2, Ra2)
        print(f"   round {rin + 11 + r}: key nibbles {sorted(kn)}   state after: L={sorted(La2)} R={sorted(Ra2)}")
    dout = 4 * (len(La2) + len(Ra2))
    return (La, Ra), (La2, Ra2), din, dout

def active(w): return {i for i, n in enumerate(sp.nibbles(w)) if n}

def soundness(jin, jout, rin, rout, trials=20000):
    (Lin, Rin), (Lout, Rout), _, _ = show(jin, jout, rin, rout)
    bad = 0
    rk = lambda: [random.getrandbits(32) for _ in range(max(rin, rout))]
    for _ in range(trials):
        keys = rk()
        # 後退: 差分 (0, e_jin*v) を rin ラウンド逆に進めるには f の逆が必要 -> 前進で検査:
        # 平文差分 (ΔL,ΔR) を境界集合内で選び rin ラウンド前進した差分が (0,ΔR') 形か, ではなく
        # ここでは出力側のみ: 距離 0 の状態 (v at L[jout], 0) から rout ラウンド前進
        v = random.randrange(1, 16)
        L0 = v << (28 - 4 * jout); R0 = 0
        x = (random.getrandbits(32), random.getrandbits(32))
        a = (x[0], x[1]); b = (x[0] ^ L0, x[1] ^ R0)
        a2 = sp.encrypt_rounds(a[0], a[1], keys[:rout]); b2 = sp.encrypt_rounds(b[0], b[1], keys[:rout])
        if not (active(a2[0] ^ b2[0]) <= Lout and active(a2[1] ^ b2[1]) <= Rout): bad += 1
    print(f" 出力側 {rout}R 前進の健全性: 違反 {bad}/{trials}")
    return bad

if __name__ == "__main__":
    random.seed(1)
    bad = soundness(3, 2, 3, 3)
    sys.exit(1 if bad else 0)
