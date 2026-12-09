# Splight の不能差分特性探索 (制約プログラミング, MiniZinc)

Q. Zhou et al., "Splight: A Lightweight Block Cipher for Resource-Constrained Embedded Devices",
IEEE Trans. Computers に対し, SAND の CP による不能差分探索
(`../../SAND/CP/SAND_IDA`: Phase 1 / Phase 2) と同じ枠組みで不能差分特性を探索するプログラム一式。

## 1. 方法

### 1.1 miss-in-the-middle (SAND と同じ)
* 入力差分から前方 (U) に, 出力差分から後方 (L) に差分パターンを **決定的に** 伝搬する。
* どこかの位置 (ラウンド r の L, R, 第 1 S 層出力 S1, 線形層出力 M, f 出力 F, XOR 後 T) で
  前方と後方の差分集合が交わらなければ, その (入力差分, 出力差分) は不能差分。
* Feistel なので後方でも f は順方向に計算し, R 側を XOR で戻す (f の逆関数は不要)。

### 1.2 抽象領域 (SAND からの変更点)
SAND はビットごとに {0, 1, ?} を持たせた。SAND の G-box は AND ベースでビット値が残るが,
Splight は汎用の 4 ビット S-box を使うため, ビット単位の {0,1,?} だけでは
「活性 (非零) だがビット値は不明」が `????` (零を含む) に潰れ, 典型的な矛盾 (零 vs 非零) を検出できない。
そこでニブルごとに

    状態 = (ビットパターン {0,1,?}^4, 非零フラグ nz)

を 1 つの整数で表す (`gen_tables.py`)。S-box と XOR の遷移は「具体的な差分集合に演算を施し,
それを含む最小の状態に丸める」ことで厳密に (best abstraction として) 計算しテーブル制約にする。
到達可能な状態は 27 個だけ。たとえば S-box は入力差分 1 に対して出力 `0??1`,
入力差分 2 に対して `???0`(非零) と, ビット単位の情報も保持する。

* `NZ=true` (既定): 上の領域
* `NZ=false`: 非零フラグを捨てた SAND 型のビット単位 {0,1,?} 伝搬 (比較用)

なお Python で「ニブルごとに差分集合を丸めずにそのまま持つ」伝搬 (ニブル単位の非関係的伝搬の上限)
を試しても結果は本領域と同じだった。つまり本領域はニブル単位の決定的伝搬としては最良である。

### 1.3 場合分け (split)
ニブル単位の伝搬ではニブル間の相関が失われる。そこで (Sasaki–Todo 型の考え方で)
途中のあるニブルについて, 取りうる値 v ごとに伝搬をやり直し, **すべての v で矛盾** するなら
不能差分とする拡張を CP モデルに入れた (`SPLIT=1`: 前方側のニブル, `SPLIT=2`: 後方側)。
分割位置 (ラウンド, 左右, ニブル) はソルバが選び, v = 0..15 ごとに伝搬のコピーを持つ。
`SPLIT=0` が SAND と同じ純粋な miss-in-the-middle。

## 2. ファイル

| ファイル | 内容 |
|---|---|
| `Splight_ID.mzn` | CP モデル本体 (前方/後方伝搬, 境界, 中間矛盾, 場合分け) |
| `splight_tables.mzn` | `gen_tables.py` が生成するテーブル (状態, S-box/XOR 遷移, 矛盾表 DISJ, 所属表 MEM) |
| `gen_tables.py` | 上のテーブルの生成 |
| `phase1_rounds.py` | Phase 1: 入出力を自由にしてラウンド数を増やし, 最長の不能差分を探す (`--all` で全列挙) |
| `phase2_scan.py` | Phase 2: 入力位置 i, 出力位置 j を固定して全組合せを走査 (SAND の (i, j) 走査に相当, 並列実行) |
| `mzn_common.py` | MiniZinc の検出・実行・出力解析 |
| `abstract_ref.py` | 検証用の独立実装 (MiniZinc もテーブルも使わない): 実暗号での健全性テスト, 全走査, JSON の再判定 |
| `compare_sat.py` | CP の結果と SAT 版 (`../SAT/IDC`) の結果の照合 |
| `results/` | 実行結果 |

## 3. 使い方

### 3.1 MiniZinc
`minizinc` が PATH に無ければ, ドライバは `~/Applications/MiniZincIDE-*.AppImage` を
argv[0]="minizinc" で起動して使う (AppImage はこれで minizinc コマンドとして動く)。
別の場所なら `--minizinc /path/to/minizinc` か環境変数 `MINIZINC` で指定する。
AppImage を直接使う場合は, 次のようにシンボリックリンクを作ると `minizinc` コマンドになる:

    ln -s ~/Applications/MiniZincIDE-2.9.7-x86_64.AppImage ~/bin/minizinc

既定のソルバは Gecode (この問題は決定的伝搬が主で, 場合分けモデルでは CP-SAT より 1 桁速かった)。
`--solver cp-sat`, `--solver chuffed` も使える。

### 3.2 モデルを直接解く
パラメータは `-D` で与える (既定値: `RND=11 MODE=2 NZ=true MAXIN=1 MAXOUT=1 INPOS=-1 OUTPOS=-1 SPLIT=0`)。

    # 11 ラウンド, 活性ニブル 1 個ずつの切詰不能差分を 1 つ探す
    minizinc --solver gecode Splight_ID.mzn -D RND=11
    # 全列挙
    minizinc --solver gecode -a Splight_ID.mzn -D RND=11
    # bit モード: 入力 R の LSB (p=63), 出力 L のビット 27 を固定
    minizinc --solver gecode Splight_ID.mzn -D RND=11 -D MODE=1 -D INPOS=63 -D OUTPOS=27
    # 前方の場合分けを使う
    minizinc --solver gecode Splight_ID.mzn -D RND=11 -D INPOS=11 -D OUTPOS=7 -D SPLIT=1

* `MODE=1` (bit): 入出力とも厳密な差分値。`MAXIN`/`MAXOUT` はハミング重みの上限。位置 p = 0..63
  (0..31 = 左半分 L の MSB..LSB, 32..63 = 右半分 R)。`../SAT/IDC` の名前 "L27" は p=27, "R31" は p=63。
* `MODE=2` (nibble): 入出力とも活性ニブルの位置だけを指定する切詰差分 (活性ニブルの値は任意の非零)。
  位置 q = 0..15 (0..7 = L[0..7], 8..15 = R[0..7]。L[0] が最上位ニブル)。

出力の表示文字: 16 進数字 = 差分が厳密に確定, `*` = 非零確定 (値は不定), `?` = 零を含みうる。
`clashes` に矛盾の位置と前方/後方の状態 (`????+` は非零確定の `????`) が出る。

### 3.3 Phase 1 (最長ラウンドの探索)

    python3 phase1_rounds.py --mode nibble --all --json results/phase1_nibble_base.json
    python3 phase1_rounds.py --mode bit --json results/phase1_bit_base.json
    python3 phase1_rounds.py --mode bit --bw --json results/phase1_bit_bw.json     # SAND 型
    python3 phase1_rounds.py --mode nibble --split both --rmin 11 --rmax 12         # 場合分けあり

### 3.4 Phase 2 ((i, j) 全組合せ)

    python3 phase2_scan.py --mode nibble -r 11            # 16 x 16 = 256 組
    python3 phase2_scan.py --mode bit    -r 11 --workers 16   # 64 x 64 = 4096 組 (数十分)

`--split both` (既定) では各 (i, j) について, 場合分けなし → 前方の場合分け → 後方の場合分け の順に試し,
どれで示せたかを記録する。`--split none` で SAND と同じ純粋な miss-in-the-middle のみ。

### 3.5 検証

    python3 abstract_ref.py soundness -r 11 --trials 3000      # 実暗号での健全性テスト
    python3 abstract_ref.py scan -r 12 --rmin 9 --mode bit --split both
    python3 abstract_ref.py check -v results/ids_r11_nibble_split-both.json
    python3 compare_sat.py results/ids_r11_nibble_split-both.json ../SAT/IDC/id_nibble_r11.json
    python3 compare_sat.py results/ids_r11_bit_split-both.json    ../SAT/IDC/id_bit_r11.json

* `soundness`: `../SAT/DC/splight.py` (参照実装) で平文対を実際に暗号化し, 全ラウンド・全中間値の
  具体的な差分が前方 (入力差分から) と後方 (実際の出力差分から) の両方の状態に含まれることを確かめる。
  伝搬規則 (S-box, 行列 M, 巡回の向き, Feistel の配線) が暗号と一致していることの確認。
* `compare_sat.py`: SAT 版は DDT の非零遷移を全部許す差分特性モデルで「特性が 1 本も無い」を判定しており,
  1 組の (α, β) については最も強い判定。CP の伝搬は健全なので「CP で不能 ⊆ SAT で不能」が成り立つはず。

## 4. 結果

11 ラウンドが最長で, 12 ラウンドは見つからない (活性ビット/ニブル 1 個ずつの範囲)。

| 実行 | 結果 |
|---|---|
| Phase 1 nibble (場合分けなし, 全列挙) | 9R: 88 組, 10R: 22 組, 11R: 2 組, 12R: なし |
| Phase 1 bit (非零フラグあり) | 11R まで, 12R: なし |
| Phase 1 bit (SAND 型 {0,1,?} のみ) | 9R まで, 10R: なし |
| Phase 2 nibble 11R (16x16) | 4 組 (base 2, split-fw 2) |
| Phase 2 bit 11R (64x64) | 64 組 (base 32, split-fw 32), 所要 約 7800 s (16 workers) |

`compare_sat.py` で SAT 版 (`../SAT/IDC`) と照合し, bit 64 組・nibble 4 組とも **完全一致**。
nibble の 4 組: `R[3]-/->L[2]`, `R[3]-/->L[7]`, `R[7]-/->L[3]`, `R[7]-/->L[6]`。
12 ラウンド (場合分けあり) は 1203 秒で打ち切り (UNKNOWN)。

## 5. 注意
* S-box は論文 表 III の S3 (`A D C F 9 E 1 0 7 2 5 4 3 6 B 8`) を用いた (表 II は全単射でなく誤植と判断。
  `../SAT/DC/splight.py` の注記を参照)。線形層は式 (9) の行列 M, 巡回は SHI^2 (2 ニブル左巡回)。
* 鍵 XOR は差分に影響しないので単一鍵の不能差分探索では鍵スケジュールを使わない。
* CP モデルで UNSAT になっても「不能差分が存在しない」ことの証明ではない (この抽象伝搬で示せないだけ)。
  逆に SAT (= 不能差分) は伝搬の健全性により正しい不能差分である。
