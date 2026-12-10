include "globals.mzn";
include "splight_tables.mzn";   % gen_tables.py が生成

%==============================================================================
% Splight 不能差分特性探索 (miss-in-the-middle, 制約プログラミング)
%
% SAND の CP モデル (SAND_IDA/Phase1, Phase2) と同じ枠組み:
%   * 入力差分から前方 (U: upper) に, 出力差分から後方 (L: lower) に
%     差分パターンを「決定的に」伝搬する。
%   * どこかの位置で前方と後方のパターンが両立しない (矛盾) なら, その
%     (入力差分, 出力差分) は不能差分。
% 違い: SAND はビットごとに {0,1,?} を持たせたが, Splight は 4 ビット S-box を
% 使うので, ニブルごとの状態番号 (pattern {0,1,?}^4 + 非零フラグ nz) で表す。
% 詳細は gen_tables.py と README.md を参照。use_nz = false で SAND と同じ
% ビット単位 {0,1,?} だけの伝搬になる (比較用)。
%
% Splight (64 ビット Feistel, 32 ラウンド, ニブル x0 が MSB):
%   X_{i+1}^l = SHI^2( f(X_i^l, K_i) xor X_i^r ),   X_{i+1}^r = X_i^l
%   f(x, K)   = S( L( S(x) ) xor K )                 (鍵 XOR は差分に影響しない)
%   L         : 列 (x0..x3), (x4..x7) に M を掛ける
%               y0 = x0^x2^x3, y1 = x0, y2 = x1^x2, y3 = x0^x2
%   SHI^2     : ニブル単位で 2 つ左巡回 (new[j] = old[(j+2) mod 8])
%
% ラウンド r (0..rounds-1) の変数 (ニブル j = 0..7):
%   L[r,j], R[r,j]   ラウンド入力
%   A[r,j] = S(L[r,j])           第 1 S 層の出力
%   B[r,.] = M(A[r,.])           線形層の出力
%   F[r,j] = S(B[r,j])           f の出力
%   T[r,j] = F[r,j] xor R[r,j]   巡回前
%   L[r+1,j] = T[r,(j+2) mod 8], R[r+1,j] = L[r,j]
%
% 位置番号:
%   ビット p (0..63) : 0..31 が左半分 L の MSB..LSB, 32..63 が右半分 R の MSB..LSB
%                      (../SAT/IDC の名前 "L27" は p=27, "R31" は p=63)
%   ニブル q (0..15) : 0..7 が L[0..7], 8..15 が R[0..7]
%==============================================================================

% パラメータは -D で上書きする (例: -D RND=11 -D MODE=1 -D INPOS=63)
opt int: RND;    int: rounds = RND default 11;

% 1: bit    (入出力とも厳密な差分値, ハミング重みで制限)
% 2: nibble (入出力とも活性ニブルの位置のみ指定する切詰差分)
opt int: MODE;   int: mode = MODE default 2;

% true : (pattern, nz) 領域 (既定)   false: SAND 型のビット単位 {0,1,?} のみ
opt bool: NZ;    bool: use_nz = NZ default true;

% 入力・出力の活性数の上限 (bit モード: ハミング重み, nibble モード: 活性ニブル数)
opt int: MAXIN;  int: max_in  = MAXIN default 1;
opt int: MAXOUT; int: max_out = MAXOUT default 1;

% 入力・出力の位置固定 (-1: 自由)。bit モードでは 0..63, nibble モードでは 0..15。
% 固定したときは, その 1 ビット (1 ニブル) だけが活性な差分になる。
opt int: INPOS;  int: in_pos  = INPOS default -1;
opt int: OUTPOS; int: out_pos = OUTPOS default -1;

% 場合分け (case split)。0: なし (SAND と同じ純粋な miss-in-the-middle)
%   1: 前方の途中のあるニブル (位置はソルバが選ぶ) を取りうる値 v ごとに場合分けし,
%      v で前方伝搬をやり直したすべての場合で後方と矛盾すれば不能差分とする
%   2: 同じことを後方側のニブルで行う
% ニブル単位の非関係的な伝搬ではニブル間の相関が失われるが, 場合分けで一部を取り戻す。
opt int: SPLIT;  int: split = SPLIT default 0;

constraint assert(mode in 1..3, "mode must be 1 (bit), 2 (nibble) or 3 (free)");
constraint assert(split in 0..2, "SPLIT must be 0, 1 or 2");
constraint assert(rounds >= 1, "rounds >= 1");
constraint assert(in_pos  >= -1 /\ in_pos  < (if mode = 1 then 64 else 16 endif), "in_pos out of range");
constraint assert(out_pos >= -1 /\ out_pos < (if mode = 1 then 64 else 16 endif), "out_pos out of range");

% 活性ニブルを表す状態 (bw 領域には非零フラグが無いので '????' を使う。
% '????' は零も含むので, これで矛盾が出れば活性 (非零) の場合も当然不能)
int: ACTV = if use_nz then ACT else UNK endif;

%------------------------------------------------------------------------------
% 演算の抽象遷移
%------------------------------------------------------------------------------
predicate sbox(var ST: a, var ST: b) =
  if use_nz then table([a, b], S_NZ) else table([a, b], S_BW) endif;

predicate xor2(var ST: a, var ST: b, var ST: c) =
  if use_nz then table([a, b, c], X_NZ) else table([a, b, c], X_BW) endif;

% f 関数 (S - M - S)。前方・後方で共通に使う。
predicate f_layer(array[int] of var ST: x, array[int] of var ST: a,
                  array[int] of var ST: b, array[int] of var ST: y) =
  forall(j in 0..7)(sbox(x[j], a[j])) /\
  forall(c in 0..1)(
    let { int: o = 4*c } in
      xor2(a[o],   a[o+2], b[o+3]) /\       % y3 = x0 ^ x2
      xor2(b[o+3], a[o+3], b[o])   /\       % y0 = x0 ^ x2 ^ x3
      b[o+1] = a[o]                /\       % y1 = x0
      xor2(a[o+1], a[o+2], b[o+2])          % y2 = x1 ^ x2
  ) /\
  forall(j in 0..7)(sbox(b[j], y[j]));

function int: rot(int: j) = (j + 2) mod 8;

%------------------------------------------------------------------------------
% 前方 (U)
%------------------------------------------------------------------------------
array[0..rounds,   0..7] of var ST: LU;
array[0..rounds,   0..7] of var ST: RU;
array[0..rounds-1, 0..7] of var ST: AU;
array[0..rounds-1, 0..7] of var ST: BU;
array[0..rounds-1, 0..7] of var ST: FU;
array[0..rounds-1, 0..7] of var ST: TU;

constraint forall(r in 0..rounds-1)(
  f_layer(row(LU, r), row(AU, r), row(BU, r), row(FU, r)) /\
  forall(j in 0..7)(
    xor2(FU[r,j], RU[r,j], TU[r,j]) /\
    LU[r+1,j] = TU[r,rot(j)] /\
    RU[r+1,j] = LU[r,j]
  )
);

%------------------------------------------------------------------------------
% 後方 (L)。Feistel なので f は順方向に計算し, R 側を XOR で戻す。
%------------------------------------------------------------------------------
array[0..rounds,   0..7] of var ST: LL;
array[0..rounds,   0..7] of var ST: RL;
array[0..rounds-1, 0..7] of var ST: AL;
array[0..rounds-1, 0..7] of var ST: BL;
array[0..rounds-1, 0..7] of var ST: FL;
array[0..rounds-1, 0..7] of var ST: TL;

constraint forall(r in 0..rounds-1)(
  forall(j in 0..7)(LL[r,j] = RL[r+1,j]) /\
  f_layer(row(LL, r), row(AL, r), row(BL, r), row(FL, r)) /\
  forall(j in 0..7)(
    TL[r,rot(j)] = LL[r+1,j] /\
    xor2(TL[r,j], FL[r,j], RL[r,j])
  )
);

%------------------------------------------------------------------------------
% 境界 (入力差分 = (LU[0], RU[0]), 出力差分 = (LL[rounds], RL[rounds]))
%------------------------------------------------------------------------------
array[0..15] of var ST: DIN  = array1d(0..15, [LU[0,j] | j in 0..7] ++ [RU[0,j] | j in 0..7]);
array[0..15] of var ST: DOUT = array1d(0..15, [LL[rounds,j] | j in 0..7] ++ [RL[rounds,j] | j in 0..7]);

% 1 ビット / 1 ニブルだけ活性な境界を固定する
predicate fix_boundary(array[0..15] of var ST: d, int: pos) =
  if mode = 1 then
    forall(q in 0..15)(
      d[q] = if q = pos div 4 then EXACT[8 div pow(2, pos mod 4)] else ZERO endif)
  else
    forall(q in 0..15)(d[q] = if q = pos then ACTV else ZERO endif)
  endif;

% mode 3 (free): 境界は 27 状態を自由に取れる (活性数の上限なし)。必要なのは
%   「差分が確実に非零」 = いずれかのニブルが非零フラグ付きの状態 (厳密値 1..F, '*' 系)
%   であることだけ。零を含む境界は (零差分が自明に不能になるため) 許さない。
set of int: NZSTATES = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,22,24,25};
predicate free_boundary(array[0..15] of var ST: d, int: maxact) =
  if mode = 3 then
    exists(q in 0..15)(d[q] in NZSTATES)
  elseif mode = 1 then
    forall(q in 0..15)(d[q] in 0..15) /\
    let { int: m = min(maxact, 64) } in
      sum(q in 0..15)(HW[d[q]]) in 1..m
  else
    forall(q in 0..15)(d[q] in {ZERO, ACTV}) /\
    sum(q in 0..15)(bool2int(d[q] != ZERO)) in 1..min(maxact, 16)
  endif;

constraint if in_pos  >= 0 then fix_boundary(DIN,  in_pos)  else free_boundary(DIN,  max_in)  endif;
constraint if out_pos >= 0 then fix_boundary(DOUT, out_pos) else free_boundary(DOUT, max_out) endif;

%------------------------------------------------------------------------------
% 中間での矛盾 (miss-in-the-middle)
%   位置ごとに DISJ[前方, 後方] = 1 (両者の差分集合が交わらない) を数える。
%   kind: 0=L, 1=R, 2=A(S 出力), 3=B(M 出力), 4=F(f 出力), 5=T(XOR 後)
%------------------------------------------------------------------------------
array[0..5, 0..rounds, 0..7] of var 0..1: clash;
constraint forall(r in 0..rounds, j in 0..7)(
  clash[0,r,j] = DISJ[LU[r,j], LL[r,j]] /\
  clash[1,r,j] = DISJ[RU[r,j], RL[r,j]]
);
constraint forall(r in 0..rounds-1, j in 0..7)(
  clash[2,r,j] = DISJ[AU[r,j], AL[r,j]] /\
  clash[3,r,j] = DISJ[BU[r,j], BL[r,j]] /\
  clash[4,r,j] = DISJ[FU[r,j], FL[r,j]] /\
  clash[5,r,j] = DISJ[TU[r,j], TL[r,j]]
);
constraint forall(k in 2..5, j in 0..7)(clash[k,rounds,j] = 0);

var int: n_clash = sum(clash);

%------------------------------------------------------------------------------
% 場合分け (split = 1: 前方, 2: 後方)
%   分割位置 hit[r,h,j] (ラウンド r の状態の半分 h (0=L,1=R) のニブル j) を 1 つ選ぶ。
%   値 v = 0..15 ごとに, 分割側の伝搬のコピー (CL, CR, CA, CB, CF, CT) を作り,
%   分割位置だけ厳密値 v に置き換えて伝搬し直す。
%     valid[v] : v が分割位置の (置き換え前の) 状態の差分集合に含まれる
%     cclash[v]: コピーと反対側の伝搬が矛盾する
%   すべての v で valid[v] -> cclash[v] なら不能差分 (どの値でも矛盾するため)。
%------------------------------------------------------------------------------
set of int: V = if split > 0 then 0..15 else {} endif;
set of int: RR = if split > 0 then 0..rounds else {} endif;

array[RR, 0..1, 0..7] of var bool: hit;
array[V, 0..rounds, 0..7] of var ST: PL;      % 置き換え前 (伝搬で得た) 状態
array[V, 0..rounds, 0..7] of var ST: PR;
array[V, 0..rounds, 0..7] of var ST: CL;      % 置き換え後の状態
array[V, 0..rounds, 0..7] of var ST: CR;
array[V, 0..rounds-1, 0..7] of var ST: CA;
array[V, 0..rounds-1, 0..7] of var ST: CB;
array[V, 0..rounds-1, 0..7] of var ST: CF;
array[V, 0..rounds-1, 0..7] of var ST: CT;
array[V] of var bool: valid;
array[V] of var bool: cclash;

predicate override(var bool: h, var ST: pre, var ST: post, int: v) =
  (h -> post = EXACT[v]) /\ (not h -> post = pre);

constraint if split > 0 then
  sum(r in RR, h in 0..1, j in 0..7)(bool2int(hit[r,h,j])) = 1 /\
  forall(v in V)(
    forall(r in 0..rounds, j in 0..7)(
      override(hit[r,0,j], PL[v,r,j], CL[v,r,j], v) /\
      override(hit[r,1,j], PR[v,r,j], CR[v,r,j], v) /\
      (hit[r,0,j] -> valid[v] = (MEM[PL[v,r,j], v] = 1)) /\
      (hit[r,1,j] -> valid[v] = (MEM[PR[v,r,j], v] = 1))
    ) /\
    (valid[v] -> cclash[v])
  )
else true endif;

% 前方コピー
constraint if split = 1 then
  forall(v in V)(
    forall(j in 0..7)(PL[v,0,j] = LU[0,j] /\ PR[v,0,j] = RU[0,j]) /\
    forall(r in 0..rounds-1)(
      f_layer(row3(CL, v, r), row3(CA, v, r), row3(CB, v, r), row3(CF, v, r)) /\
      forall(j in 0..7)(
        xor2(CF[v,r,j], CR[v,r,j], CT[v,r,j]) /\
        PL[v,r+1,j] = CT[v,r,rot(j)] /\
        PR[v,r+1,j] = CL[v,r,j]
      )
    ) /\
    cclash[v] = exists(r in 0..rounds, j in 0..7)(
      DISJ[CL[v,r,j], LL[r,j]] = 1 \/ DISJ[CR[v,r,j], RL[r,j]] = 1 \/
      (r < rounds /\ (DISJ[CA[v,r,j], AL[r,j]] = 1 \/ DISJ[CB[v,r,j], BL[r,j]] = 1 \/
                      DISJ[CF[v,r,j], FL[r,j]] = 1 \/ DISJ[CT[v,r,j], TL[r,j]] = 1)))
  )
else true endif;

% 後方コピー (L_r = R_{r+1}; f は置き換え後の L_r で計算し, R_r = T xor F)
constraint if split = 2 then
  forall(v in V)(
    forall(j in 0..7)(PL[v,rounds,j] = LL[rounds,j] /\ PR[v,rounds,j] = RL[rounds,j]) /\
    forall(r in 0..rounds-1)(
      forall(j in 0..7)(PL[v,r,j] = CR[v,r+1,j]) /\
      f_layer(row3(CL, v, r), row3(CA, v, r), row3(CB, v, r), row3(CF, v, r)) /\
      forall(j in 0..7)(
        CT[v,r,rot(j)] = CL[v,r+1,j] /\
        xor2(CT[v,r,j], CF[v,r,j], PR[v,r,j])
      )
    ) /\
    cclash[v] = exists(r in 0..rounds, j in 0..7)(
      DISJ[LU[r,j], CL[v,r,j]] = 1 \/ DISJ[RU[r,j], CR[v,r,j]] = 1 \/
      (r < rounds /\ (DISJ[AU[r,j], CA[v,r,j]] = 1 \/ DISJ[BU[r,j], CB[v,r,j]] = 1 \/
                      DISJ[FU[r,j], CF[v,r,j]] = 1 \/ DISJ[TU[r,j], CT[v,r,j]] = 1)))
  )
else true endif;

function array[int] of var ST: row3(array[int, int, int] of var ST: X, int: v, int: r) =
  array1d(0..7, [X[v, r, j] | j in 0..7]);

% 不能差分の条件: 場合分けなしで矛盾 (split=0), または場合分けで矛盾 (split>0)
constraint if split = 0 then n_clash >= 1 else true endif;

%------------------------------------------------------------------------------
solve :: seq_search([
    int_search([DIN[q]  | q in 0..15], input_order, indomain_min),
    int_search([DOUT[q] | q in 0..15], input_order, indomain_min)])
  satisfy;

%------------------------------------------------------------------------------
% 出力: 表示文字は 厳密値=16 進, '*'=非零確定, '?'=零を含みうる
%------------------------------------------------------------------------------
function string: half(array[int] of var ST: v) =
  join("", [DISP[fix(v[j])] | j in index_set(v)]);

array[0..5] of string: KIND = array1d(0..5, ["L", "R", "S1", "M", "F", "T"]);

output ["ID: rounds=\(rounds) mode=" ++ (if mode = 1 then "bit" else "nibble" endif)
        ++ " domain=" ++ (if use_nz then "nz" else "bw" endif) ++ "\n"];
output ["IN : " ++ half([DIN[q] | q in 0..7]) ++ " " ++ half([DIN[q] | q in 8..15]) ++ "\n"];
output ["OUT: " ++ half([DOUT[q] | q in 0..7]) ++ " " ++ half([DOUT[q] | q in 8..15]) ++ "\n"];
output ["round  forward(L R)        backward(L R)\n"];
output [ "  " ++ format(2, r) ++ "   "
         ++ half([LU[r,j] | j in 0..7]) ++ " " ++ half([RU[r,j] | j in 0..7]) ++ "   "
         ++ half([LL[r,j] | j in 0..7]) ++ " " ++ half([RL[r,j] | j in 0..7]) ++ "\n"
       | r in 0..rounds];
output ["clashes: \(n_clash)\n"];
output [ "  round \(r) " ++ KIND[k] ++ "[\(j)]: fw=" ++ PAT[fix(
             [LU[r,j], RU[r,j],
              if r < rounds then AU[r,j] else 0 endif, if r < rounds then BU[r,j] else 0 endif,
              if r < rounds then FU[r,j] else 0 endif, if r < rounds then TU[r,j] else 0 endif][k+1])]
         ++ " bw=" ++ PAT[fix(
             [LL[r,j], RL[r,j],
              if r < rounds then AL[r,j] else 0 endif, if r < rounds then BL[r,j] else 0 endif,
              if r < rounds then FL[r,j] else 0 endif, if r < rounds then TL[r,j] else 0 endif][k+1])]
         ++ "\n"
       | k in 0..5, r in 0..rounds, j in 0..7 where fix(clash[k,r,j]) = 1];
output [ if split > 0 then
           "split(" ++ (if split = 1 then "forward" else "backward" endif) ++ "): "
           ++ concat([ "round \(r) " ++ ["L","R"][h+1] ++ "[\(j)]"
                      | r in RR, h in 0..1, j in 0..7 where fix(hit[r,h,j]) ])
           ++ ", values = {" ++ join(",", [ DISP[v] | v in V where fix(valid[v]) ]) ++ "}"
           ++ ", base clashes = \(n_clash)\n"
         else "" endif ];
output ["BOUNDARY " ++ join(",", [show(DIN[q]) | q in 0..15]) ++ " | "
        ++ join(",", [show(DOUT[q]) | q in 0..15]) ++ "\n"];
