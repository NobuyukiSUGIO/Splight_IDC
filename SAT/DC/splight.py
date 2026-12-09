#!/usr/bin/env python3
"""Splight の参照実装 (SAT モデルとはコードを共有しない独立実装)。

仕様: Q. Zhou et al., "Splight: A Lightweight Block Cipher for Resource-Constrained
Embedded Devices", IEEE Trans. Computers 75(7), 2026.

  * 64 ビットブロック, Feistel 構造, 32 ラウンド, 128 ビット鍵, 32 ビット丸鍵
  * X_i^l = SHI^2( f(X_{i-1}^l, K_{i-1}) xor X_{i-1}^r ),  X_i^r = X_{i-1}^l   (式 (3))
  * f(x, K) = S( L( S(x) ) xor K )                                           (式 (5))
  * S : 4 ビット S-box を 8 個並列, L : 列 (x0..x3), (x4..x7) に行列 M (式 (9))
  * SHI^a : ニブル単位の左巡回シフト (a ニブル = 4a ビット)

ニブルの並び: 32 ビット語の最上位ニブルが x0, 最下位ニブルが x7 (式 (1)。
b0 が MSB)。論文表 VI の差分 "8000 0000" は x0 = 8 を意味する。

注意 (論文の誤植と判断した箇所):
  * 表 II の S-box は 0xB が 2 回現れ 0xC が無く全単射でない。本文で採用と明記された
    表 III の S3 = (A D C F 9 E 1 0 7 2 5 4 3 6 B 8) を用いる (表 II は index 2 が誤植)。
  * 式 (11) の M1 は式 (9) の M と整合しない (PDF 抽出の崩れの可能性)。ニブル単位の
    行列 M (式 (9), (22)) を正とする。
  * 論文にテストベクトルは無いので, 鍵スケジュール (key_schedule) は記述どおりの
    実装であり公式実装との一致は未確認。差分特性探索 (単一鍵) には使わない。
"""

SBOX = [0xA, 0xD, 0xC, 0xF, 0x9, 0xE, 0x1, 0x0, 0x7, 0x2, 0x5, 0x4, 0x3, 0x6, 0xB, 0x8]
SBOX_INV = [SBOX.index(y) for y in range(16)]

# M (式 (9)): y = M x,  x = (x0, x1, x2, x3)^T
M = [[1, 0, 1, 1],
     [1, 0, 0, 0],
     [0, 1, 1, 0],
     [1, 0, 1, 0]]

ROUNDS = 32
SHIFT_NIBBLES = 2


def nibbles(w):
    """32 ビット語 -> [x0, ..., x7] (x0 が最上位)"""
    return [(w >> (28 - 4 * i)) & 0xF for i in range(8)]


def word(ns):
    w = 0
    for n in ns:
        w = (w << 4) | n
    return w


def rotl32(w, bits):
    bits %= 32
    return ((w << bits) | (w >> (32 - bits))) & 0xFFFFFFFF


def s_layer(w):
    return word([SBOX[n] for n in nibbles(w)])


def mix_column(col):
    out = []
    for row in M:
        v = 0
        for coef, x in zip(row, col):
            if coef:
                v ^= x
        out.append(v)
    return out


def l_layer(w):
    ns = nibbles(w)
    return word(mix_column(ns[0:4]) + mix_column(ns[4:8]))


def f(x, k):
    return s_layer(l_layer(s_layer(x)) ^ k)


def encrypt_rounds(left, right, round_keys):
    """len(round_keys) ラウンドの暗号化。最終の入れ替え (式 (4)) は行わず (X^l, X^r) を返す。"""
    for k in round_keys:
        left, right = rotl32(f(left, k) ^ right, 4 * SHIFT_NIBBLES), left
    return left, right


def key_schedule(key128, rounds=ROUNDS):
    """式 (13)-(17) に従う丸鍵生成 (未検証, 上の注意を参照)。"""
    k = [(key128 >> (96 - 32 * i)) & 0xFFFFFFFF for i in range(4)]
    rks = []
    for i in range(1, rounds + 1):
        ns = nibbles(k[0])
        ns[3] = SBOX[ns[3]]
        ns[7] = SBOX[ns[7]]
        fk = rotl32(word(ns), 4)
        k0 = fk ^ k[1] ^ (i & 0x1F)
        k = [k0, k[2], k[3], k[0]]
        rks.append(k0)
    return rks


def encrypt(plaintext64, key128):
    left, right = plaintext64 >> 32, plaintext64 & 0xFFFFFFFF
    left, right = encrypt_rounds(left, right, key_schedule(key128))
    return (right << 32) | left      # Y = X_32^r || X_32^l


def ddt():
    t = [[0] * 16 for _ in range(16)]
    for a in range(16):
        for x in range(16):
            t[a][SBOX[x] ^ SBOX[x ^ a]] += 1
    return t


if __name__ == "__main__":
    assert sorted(SBOX) == list(range(16))
    # L の可逆性
    assert len({l_layer(w << 16) for w in range(1 << 16)}) == 1 << 16
    print("S-box DDT")
    for row in ddt():
        print(" ".join(f"{v:2d}" for v in row))
    print("encrypt(0, 0) =", f"{encrypt(0, 0):016X}  (参考値。公式テストベクトルは無い)")
