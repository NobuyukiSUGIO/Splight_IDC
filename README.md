# Splight_IDC

Source code and results for the impossible differential analysis of the lightweight block cipher
Splight (Q. Zhou et al., IEEE Trans. Computers, 2026): search for impossible differentials by CP and SAT,
and a complexity estimate of a key-recovery attack.

| Directory | Contents |
|---|---|
| `CP/` | MiniZinc (Gecode) model, Phase 1 (longest rounds) / Phase 2 ((i, j) scan), independent checker, results |
| `SAT/IDC/` | SAT search (python-sat / CaDiCaL), independent verification (Kissat), attack complexity estimate |
| `SAT/DC/` | Reference implementation `splight.py` and the bit-wise differential model `splight_dc.py` used by the above |

## Results
* The longest impossible differentials (one active bit / nibble on each side) have **11 rounds**; none for 12 rounds.
* 11 rounds: 64 bit-wise and 4 truncated ones (`R[3]-/->L[2]`, `R[3]-/->L[7]`, `R[7]-/->L[3]`, `R[7]-/->L[6]`).
  CP and SAT agree exactly (`CP/compare_sat.py`).
* Key-recovery estimate (conservative nibble-level boundary; not implemented on a reduced-round version):
  * Boura et al. framework (`SAT/IDC/ESTIMATE.md`, `idc_attack_estimate.py`, `attack_detail.py`):
    17 rounds (3+11+3), data 2^63, time 2^112.5, memory 2^88 pairs.
  * With the framework of Wang and Zhang (Des. Codes Cryptogr. 94:45, 2026) (`SAT/IDC/ESTIMATE_OPT.md`, `idc_attack_optimized.py`):
    17 rounds (4+11+2), data 2^61.2, time **2^106.7**, memory 2^88.2 pairs; or time 2^108.4 with memory **2^51.8** pairs
    by guessing part of the key early.
  * 18 rounds or more (the configurations evaluated) is slower than exhaustive search in both models (>= 2^135.1).

## Usage
See `CP/README.md` and `SAT/IDC/README.md`. Requirements: Python 3, MiniZinc (Gecode), `python-sat`, `kissat` (for verification).

```sh
cd CP  && python3 phase2_scan.py --mode nibble -r 11
cd SAT/IDC && python3 splight_idc.py nibble -r 11 --json id_nibble_r11.json
cd SAT/IDC && python3 idc_attack_estimate.py
cd SAT/IDC && python3 idc_attack_optimized.py
```

## Notes
* The S-box is S3 of Table III (Table II of the paper is not a bijection); the linear layer is M of Eq. (9).
* The key schedule in `SAT/DC/splight.py` is not verified against official test vectors and is not used by the searches.
