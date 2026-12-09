#!/usr/bin/env python3
"""CP (phase2_scan.py) で得た不能差分と SAT (../SAT/IDC/splight_idc.py) の結果を照合する。

SAT 版は DDT の非零遷移をすべて許すビット単位の差分特性モデルで (α, β) ごとに
「特性が 1 本も無い」(UNSAT) を判定しており, 単一の (α, β) については最も強い判定になる。
CP 版の抽象伝搬は健全 (実際に起こる差分は必ず状態に含まれる) なので,
    CP で不能  ⊆  SAT で不能
が成り立つはず。等号が成り立てば CP 版が SAT 版と同じ不能差分をすべて捉えたことになる。

例:
  python3 compare_sat.py results/ids_r11_nibble_split-both.json ../SAT/IDC/id_nibble_r11.json
  python3 compare_sat.py results/ids_r11_bit_split-both.json    ../SAT/IDC/id_bit_r11.json
"""
import json
import sys


def bitpos(dl, dr):
    v = (dl << 32) | dr
    assert v and v & (v - 1) == 0, "1 ビット差分のみ対応"
    return 63 - (v.bit_length() - 1)


def keyset(d):
    out = {}
    for p in d["pairs"]:
        if d["mode"] == "bit":
            k = (bitpos(*p["in"]), bitpos(*p["out"]))
        else:
            k = (p["in_nibbles"][0], p["out_nibbles"][0]) if "in_nibbles" in p else (p["i"], p["j"])
        out[k] = p
    return out


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    cp, sat = (json.load(open(f)) for f in sys.argv[1:3])
    assert cp["mode"] == sat["mode"] and cp["rounds"] == sat["rounds"], "mode / rounds が違う"
    A, B = keyset(cp), keyset(sat)
    print(f"{cp['rounds']} ラウンド, mode={cp['mode']}")
    print(f"  CP : {len(A)} 組  (split={cp.get('split')}, domain={cp.get('domain')})")
    print(f"  SAT: {len(B)} 組")
    only_cp, only_sat = sorted(set(A) - set(B)), sorted(set(B) - set(A))
    if only_cp:
        print(f"  !! CP のみ (健全性に反する, 要調査): {only_cp}")
    if only_sat:
        print(f"  SAT のみ (CP の抽象伝搬では示せない): {len(only_sat)} 組 {only_sat[:20]}")
    methods = {}
    for k, p in A.items():
        methods[p.get("method", "?")] = methods.get(p.get("method", "?"), 0) + 1
    print(f"  CP の内訳: {methods}")
    if not only_cp and not only_sat:
        print("  ==> 一致 (CP = SAT)")
    sys.exit(1 if only_cp else 0)


if __name__ == "__main__":
    main()
