import Fp

open Fp Prolog

def pre : String := "#use fp
#op 65 left _+_
#op 60 right _++_
#op 50 none _<_
#op 30 none pick_when_or_

nat ::= z | s[nat]
list[T] ::= nil | cons[T, list[T]]
bool ::= true | false

_+_ :: nat, nat -> nat
z + N = N
s[M] + N = s[M + N]

_++_ :: list[A], list[A] -> list[A]
nil ++ K = K
cons[X, L] ++ K = cons[X, L ++ K]

"

/-- 通る例: ソースと、問い合わせの値。 -/
def good : List (String × String × List String) := [
  ("足し算", "?- 1 + 2 + 3", ["6"]),
  ("連結", "?- cons[1, nil] ++ cons[2, nil] ++ nil", ["cons[1, cons[2, nil]]"]),
  ("呼び出しのない式", "?- s[2]", ["3"]),
  ("構成子の中の呼び出し", "?- cons[1 + 1, nil ++ nil]", ["cons[2, nil]"]),
  ("union の場合分け", "size :: nat | list[nat] -> nat
size[z] = z
size[s[N]] = s[N]
size[nil] = z
size[cons[X, L]] = s[size[L]]
?- size[5]
?- size[cons[7, cons[8, nil]]]", ["5", "2"]),
  ("呼び出しは内側から、左から", "double :: nat -> nat
double[N] = N + N
?- double[double[1] + double[2]]", ["12"]),
  ("変数の名前がぶつからない", "g :: nat -> nat
g[Tmp1] = s[Tmp1 + Tmp1] + Tmp1
?- g[2]", ["7"]),
  ("mixfix の名前", "pick _ when _ or _ :: A, bool, A -> A
pick X when true or Y = X
pick X when false or Y = Y
?- pick 1 when false or 2 + 3", ["5"]),
  ("引数の数が違う同じ名前", "f :: nat -> nat
f[N] = f[N, N]
f :: nat, nat -> nat
f[M, N] = M + N
?- f[4]
?- f[4, 1]", ["8", "5"]),
  ("呼び合う関数", "isEven :: nat -> bool
isEven[z] = true
isEven[s[N]] = isOdd[N]
isOdd :: nat -> bool
isOdd[z] = false
isOdd[s[N]] = isEven[N]
?- isEven[7]", ["false"]),
  ("数で書いたパターン", "p :: nat -> nat
p[0] = 9
p[s[N]] = N
?- p[0]", ["9"]),
  ("部分型の結果", "evenN ::= z | s[s[evenN]]
dbl :: nat -> evenN
dbl[z] = z
dbl[s[N]] = s[s[dbl[N]]]
?- dbl[2] + 1", ["5"]),
  ("let", "f :: nat -> nat
f[N] = let X = N + 1 in let Y = X + X in X + Y
?- f[2]
?- let X = 1 + 1 in X + X", ["9", "4"]),
  ("let の名前は内側が勝つ", "f :: nat -> nat
f[N] = let N = N + 1 in N + N
?- f[2]", ["6"]),
  ("let で形を開く", "hd :: list[nat] -> nat
hd[L] = let cons[X, K] = cons[7, L] in X
?- hd[nil]", ["7"]),
  ("if", "_<_ :: nat, nat -> bool
M < z = false
z < s[N] = true
s[M] < s[N] = M < N
max :: nat, nat -> nat
max[M, N] = if M < N then N else M
?- max[2, 5]
?- max[5, 2]", ["5", "5"]),
  ("上から順に試す", "isZero :: nat -> nat
isZero[z] = 1
isZero[N] = 0
?- isZero[0]
?- isZero[3]", ["1", "0"]),
  ("深い所と 2 つ目の入力まで順に試す", "f :: nat, nat -> nat
f[s[z], N] = 1
f[M, s[s[z]]] = 2
f[M, N] = 3
?- f[1, 2]
?- f[0, 2]
?- f[2, 2]
?- f[2, 3]
?- f[0, 0]", ["1", "2", "2", "3", "3"]),
  ("変数の case はその場で分ける", "f :: nat, nat -> nat
f[M, N] = M + (case N of z => 5 | s[K] => K)
?- f[1, 0]
?- f[1, 3]", ["6", "3"]),
  ("途中の結果の case と、その後の計算", "f :: nat, nat -> nat
f[M, N] = (case M + N of z => 7 | s[K] => K) + N
?- f[0, 0]
?- f[2, 3]", ["7", "7"]),
  ("入れ子の case と、上から順の場合", "f :: nat -> nat
f[N] = case N + 1 of s[z] => 9 | s[K] => (case K + K of s[s[z]] => 8 | R => R) | R => 0
?- f[0]
?- f[1]
?- f[3]", ["9", "8", "6"]),
  ("場合の中の再帰", "half :: nat -> nat
half[N] = case N of s[s[M]] => s[half[M]] | K => 0
cnt :: nat -> nat
cnt[z] = 0
cnt[s[N]] = case N + N of z => 1 | R => s[cnt[N]]
?- half[7]
?- cnt[4]", ["3", "4"]),
  -- 補助の関数から 2 つの部分に再帰する（入力ごと渡す形になる）
  ("場合ごとに違う部分への再帰", "t[A] ::= leaf[A] | cond[nat, t[A], t[A]]
f :: t[A], A -> A
f[leaf[X], Y] = X
f[cond[N, L, R], Y] = case N + N of z => f[L, Y] | K => f[R, Y]
?- f[cond[1, leaf[5], cond[0, leaf[6], leaf[7]]], 9]", ["6"]),
  ("多相の補助の関数", "last :: A, list[A] -> A
last[X, L] = case L ++ nil of nil => X | cons[Y, K] => last2[Y, K]
last2 :: A, list[A] -> A
last2[X, nil] = X
last2[X, cons[Y, K]] = last2[Y, K]
?- last[1, cons[2, cons[3, nil]]]", ["3"]),
  ("union の結果の case", "g :: nat -> nat | list[nat]
g[z] = cons[4, nil]
g[N] = N
f :: nat -> nat
f[N] = case g[N] of cons[X, L] => X | nil => 0 | K => K + 1
?- f[0]
?- f[2]", ["4", "3"]),
  ("if を構成子として宣言すれば、そちらになる", "e ::= n[nat] | if e then e else e
f :: e -> nat
f[n[N]] = N
f[if A then B else C] = f[B]
?- f[if n[1] then n[2] else n[3]]", ["2"]),
  ("組を返し、受ける", "divmod2 :: nat -> nat, nat
divmod2[z] = 0, 0
divmod2[s[N]] = let Q, R = divmod2[N] in case R of z => (Q, 1) | K => (s[Q], 0)
back :: nat -> nat
back[N] = let Q, R = divmod2[N] in Q + Q + R
?- divmod2[7]
?- back[7]
?- let Q, R = divmod2[7] in R + Q
?- let _, R = divmod2[6] in R", ["3, 1", "7", "4", "0"]),
  ("組の一部だけを使う", "p :: nat -> nat, nat
p[N] = N + 1, N
f :: nat -> nat
f[N] = case p[N] of (s[s[A]], B) => A | (A, B) => B + 5
g :: nat -> nat, nat
g[N] = p[N]
?- f[0]
?- f[3]
?- g[1]", ["5", "2", "2, 1"]),
  ("2 つの値を一度に分ける", "min :: nat, nat -> nat
min[M, N] = case (M, N) of (z, B) => 0 | (A, z) => 0 | (s[A], s[B]) => s[min[A, B]]
?- min[3, 2]", ["2"]),
  ("入力の型の索引を使う", "type ev[nat]

---------------- evZ
ev[z]

ev[N]
---------------- evS
ev[s[s[N]]]

idx :: D : ev[N] -> nat
idx[D] = N
idx2 :: D : ev[N], M : nat -> nat
idx2[D, M] = case M + M of z => N | K => K + N
?- idx[evS[evS[evZ]]]
?- idx2[evS[evZ], 0]
?- idx2[evS[evZ], 1]", ["4", "2", "4"]),
  ("fun は外の変数を使える", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
f :: nat, nat -> list[nat]
f[M, N] = let K = M + N in map[fun X => X + K, cons[M, cons[N, nil]]]
?- f[1, 2]", ["cons[4, cons[5, nil]]"]),
  ("名前、部分適用、構成子、_ を渡す", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
?- map[2 + _, cons[1, nil]]
?- map[s, cons[1, nil]]
?- map[_ + 2, cons[1, nil]]
?- map[cons[7, _], cons[cons[1, nil], nil]]
?- map[cons[_, nil], cons[7, nil]]", ["cons[3, nil]", "cons[2, nil]", "cons[3, nil]", "cons[cons[7, cons[1, nil]], nil]", "cons[cons[7, nil], nil]"]),
  ("入力の順を入れ替える fun", "foldr :: F : (A, B -> B), Z : B, L : list[A] -> B
foldr[F, Z, nil] = Z
foldr[F, Z, cons[X, L]] = F[X, foldr[F, Z, L]]
sub1 :: nat, nat -> nat
sub1[z, N] = z
sub1[s[M], z] = s[M]
sub1[s[M], s[N]] = sub1[M, N]
flip :: F : (A, B -> C), Y : B, X : A -> C
flip[F, Y, X] = F[X, Y]
?- flip[sub1, 1, 5]
?- foldr[fun X Y => sub1[Y, X], 9, cons[1, cons[2, nil]]]
?- flip[flip[sub1], 5, 1]
?- let G = sub1[5] in G[2]
ap2 :: F : (A, B -> C), X : A, Y : B -> C
ap2[F, X, Y] = let G = F[X] in G[Y]
?- ap2[sub1, 5, 2]
?- ap2[fun X Y => sub1[Y, X], 2, 5]", ["4", "6", "4", "3", "3", "3"]),
  ("結果の型に決まらない所がある問い合わせ", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
?- map[fun X => nil, cons[1, nil]]", ["cons[nil, nil]"]),
  ("fun の入力の形で分ける", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
f :: list[(nat | bool)] -> list[nat]
f[L] = map[fun X => (case X of true => 1 | false => 0 | N => N + 5), L]
?- f[cons[true, cons[3, cons[false, nil]]]]", ["cons[1, cons[8, cons[0, nil]]]"]),
  ("fun の中の途中の結果の case", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
f :: nat, list[nat] -> list[nat]
f[N, L] = map[fun X => (case X + N of z => 9 | s[K] => K + N), L]
?- f[0, cons[0, cons[2, nil]]]
?- f[1, cons[0, cons[2, nil]]]", ["cons[9, cons[1, nil]]", "cons[1, cons[3, nil]]"]),
  ("fun に受け取った関数を使う", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
mapAll :: F : (A -> B), L : list[list[A]] -> list[list[B]]
mapAll[F, L] = map[map[F], L]
two :: F : (A -> A), L : list[A] -> list[A]
two[F, L] = map[fun X => F[F[X]], L]
pre2 :: F : (A, A -> A), L : list[A], X : A -> list[A]
pre2[F, L, X] = map[F[X], L]
?- mapAll[fun X => X + 1, cons[cons[1, nil], cons[nil, nil]]]
?- two[s, cons[1, nil]]
?- pre2[_+_, cons[1, nil], 4]", ["cons[cons[2, nil], cons[nil, nil]]", "cons[3, nil]", "cons[5, nil]"]),
  ("let で名前を付けた関数を 2 度使う", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
f :: nat -> nat
f[N] = let G = fun X => (let Y = X + N in Y + Y) in G[G[1]]
g :: nat -> list[nat]
g[N] = let G = N + _ in map[G, cons[G[0], nil]]
?- f[1]
?- g[3]", ["10", "cons[6, nil]"]),
  ("fun の入力に型を書く", "foldr :: F : (A, B -> B), Z : B, L : list[A] -> B
foldr[F, Z, nil] = Z
foldr[F, Z, cons[X, L]] = F[X, foldr[F, Z, L]]
?- foldr[fun X (R : list[nat]) => R ++ cons[X, nil], nil, cons[1, cons[2, nil]]]", ["cons[2, cons[1, nil]]"]),
  ("結果の型から fun の型を決める", "foldr :: F : (A, B -> B), Z : B, L : list[A] -> B
foldr[F, Z, nil] = Z
foldr[F, Z, cons[X, L]] = F[X, foldr[F, Z, L]]
rev :: list[A] -> list[A]
rev[L] = foldr[fun X R => R ++ cons[X, nil], nil, L]
?- rev[cons[1, cons[2, nil]]]", ["cons[2, cons[1, nil]]"]),
  ("組を返す関数を受け取る", "f :: F : (nat -> nat, nat), N : nat -> nat
f[F, N] = let A, B = F[N] in A + B
?- f[fun X => (X, X + 1), 3]", ["7"]),
  ("関数を受け取る関数を渡す", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
app :: G : ((A -> B), list[A] -> list[B]), F : (A -> B), L : list[A] -> list[B]
app[G, F, L] = G[F, L]
?- app[map, s, cons[1, nil]]
?- app[map, fun X => X + 2, cons[1, nil]]", ["cons[2, nil]", "cons[3, nil]"]),
  ("証明を返す fun", "type even[nat]
type odd[nat]

---------------- evZ
even[z]

odd[N]
---------------- evS
even[s[N]]

even[N]
---------------- odS
odd[s[N]]

type parity[nat]

even[N]
---------------- isEven
parity[N]

odd[N]
---------------- isOdd
parity[N]

type allP[list[nat]]

---------------- allNil
allP[nil]

parity[X]   allP[L]
---------------- allCons
allP[cons[X, L]]

flip :: D : parity[N] -> parity[s[N]]
flip[isEven[D]] = isOdd[odS[D]]
flip[isOdd[D]] = isEven[evS[D]]
par :: N : nat -> parity[N]
par[z] = isEven[evZ]
par[s[N]] = flip[par[N]]
all :: F : (N : nat -> parity[N]), L : list[nat] -> allP[L]
all[F, nil] = allNil
all[F, cons[X, L]] = allCons[F[X], all[F, L]]
all1 :: L : list[nat] -> allP[L]
all1[L] = all[fun N => par[N], L]
all2 :: L : list[nat] -> allP[L]
all2[L] = all[fun N => (case N of z => isEven[evZ] | s[M] => flip[par[M]]), L]
?- all1[cons[1, nil]]
?- all2[cons[1, nil]]
?- all[par, cons[0, nil]]", ["allCons[isOdd[odS[evZ]], allNil]", "allCons[isOdd[odS[evZ]], allNil]", "allCons[isEven[evZ], allNil]"]),
  ("規則と、暗黙の入力のある関数を渡す", "type even[nat]
type odd[nat]

---------------- evZ
even[z]

odd[N]
---------------- evS
even[s[N]]

even[N]
---------------- odS
odd[s[N]]

type parity[nat]

even[N]
---------------- isEven
parity[N]

odd[N]
---------------- isOdd
parity[N]

type allP[list[nat]]

---------------- allNil
allP[nil]

parity[X]   allP[L]
---------------- allCons
allP[cons[X, L]]

flip :: D : parity[N] -> parity[s[N]]
flip[isEven[D]] = isOdd[odS[D]]
flip[isOdd[D]] = isEven[evS[D]]
par :: N : nat -> parity[N]
par[z] = isEven[evZ]
par[s[N]] = flip[par[N]]
all :: F : (N : nat -> parity[N]), L : list[nat] -> allP[L]
all[F, nil] = allNil
all[F, cons[X, L]] = allCons[F[X], all[F, L]]
tw :: F : (parity[M] -> parity[s[M]]), D : parity[N] -> parity[s[s[N]]]
tw[F, D] = F[F[D]]
od :: F : (even[M] -> odd[s[M]]), D : even[N] -> odd[s[N]]
od[F, D] = F[D]
f :: D : parity[N] -> parity[s[s[N]]]
f[D] = tw[fun E => flip[E], D]
g :: D : even[N] -> odd[s[N]]
g[D] = od[odS, D]
?- tw[flip, isEven[evZ]]
?- f[isEven[evZ]]
?- g[evZ]", ["isEven[evS[odS[evZ]]]", "isEven[evS[odS[evZ]]]", "odS[evZ]"]),
  ("並べて書く適用", "three :: nat -> (nat -> (nat -> list[nat]))
three[A] = fun B => (fun C => cons[A, cons[B, cons[C, nil]]])
f :: nat, nat -> list[nat]
f[M, N] = three M (N + 1) 7
g :: nat, nat -> list[nat]
g[M, N] = let F = three[M] in let G = F[N] in G[9]
h :: nat, nat -> list[nat]
h[M, N] = let F = fun X Y Z => three[Z, Y, X] in let G = F[M] in G[N, 5]
?- s z
?- f[1, 2]
?- g[1, 2]
?- h[1, 2]", ["1", "cons[1, cons[3, cons[7, nil]]]", "cons[1, cons[2, cons[9, nil]]]", "cons[5, cons[2, cons[1, nil]]]"]),
  ("受け取った関数が関数を返す", "ap :: F : (A -> (B -> C)), X : A, Y : B -> C
ap[F, X, Y] = let G = F[X] in G[Y]
f :: nat, nat -> nat
f[M, N] = ap[fun X => (fun Y => X + Y + Y), M, N]
ap3 :: F : (nat -> (nat -> (nat -> list[nat]))), N : nat -> list[nat]
ap3[F, N] = F[N, N + 1, N + 2]
g :: nat -> list[nat]
g[N] = ap3[fun X => (fun Y => (fun Z => cons[X, cons[Y, cons[Z, nil]]])), N]
?- f[1, 2]
?- ap[_+_, 1, 2]
?- g[1]", ["5", "3", "cons[1, cons[2, cons[3, nil]]]"]),
  ("受け取った関数をデータに入れて、また渡す", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
hd :: A, list[A] -> A
hd[D, nil] = D
hd[D, cons[X, L]] = X
put :: F : (nat -> nat), L : list[(nat -> nat)] -> list[(nat -> nat)]
put[F, L] = cons[F, L]
put2 :: G : (nat -> nat), L : list[(nat -> nat)] -> list[(nat -> nat)]
put2[G, L] = put[fun X => G[G[X]], put[G, L]]
f :: nat, list[nat] -> list[nat]
f[N, L] = let F = hd[s, put2[_ + N, nil]] in map[F, L]
?- f[2, cons[1, nil]]
?- put2[_ + 3, nil]
?- (hd[s, put2[_ + 3, nil]]) 1", ["cons[5, nil]", "cons[fun X => (_ + 3) ((_ + 3) X), cons[_ + 3, nil]]", "7"]),
  ("数か関数か（場合は、後で作る関数も受ける）", "v ::= z | s[nat] | (nat -> nat)
go :: v -> nat
go[z] = 7
go[s[N]] = N
go[F] = F[10]
f :: nat -> nat
f[N] = go[N + _] + go[fun X => X + X + N] + go[N]
?- f[0]
?- f[3]
?- go[s]", ["37", "38", "11"]),
  ("値のない関数の型", "go :: list[(nat -> nat)], nat -> nat
go[nil, X] = X
go[cons[F, L], X] = F[X]
?- go[nil, 3]", ["3"]),
  ("関数の値が関数の値を持つ", "rep :: nat, K : (nat -> nat) -> (nat -> nat)
rep[z, K] = K
rep[s[N], K] = rep[N, fun X => K[X + 1]]
c ::= idc | after[(nat -> nat), c]
runc :: c, nat -> nat
runc[idc, X] = X
runc[after[F, K], X] = runc[K, F[X]]
build :: nat -> c
build[z] = idc
build[s[N]] = after[_ + N, build[N]]
f :: nat, nat -> nat
f[M, N] = runc[build[M], N] + rep[M, _ + 5, N]
?- f[3, 1]", ["13"]),
  ("証明を返す関数をデータに入れる", "type even[nat]
type odd[nat]

---------------- evZ
even[z]

odd[N]
---------------- evS
even[s[N]]

even[N]
---------------- odS
odd[s[N]]

prf ::= prf[(N : nat -> even[N] | odd[N])]
flip :: D : even[N] | odd[N] -> even[s[N]] | odd[s[N]]
flip[evZ] = odS[evZ]
flip[evS[D]] = odS[evS[D]]
flip[odS[D]] = evS[odS[D]]
par :: N : nat -> even[N] | odd[N]
par[z] = evZ
par[s[N]] = flip[par[N]]
use :: P : prf, N : nat -> even[N] | odd[N]
use[prf[F], N] = F[N]
step :: D : even[N] -> (even[M] -> odd[s[M]])
step[D] = fun E => odS[E]
?- use[prf[par], 2]
?- use[prf[fun N => par[N]], 1]
?- step[evZ, evZ]", ["evS[odS[evZ]]", "odS[evZ]", "odS[evZ]"]),
  -- 翻訳が補助の関数の入力から落とす変数があっても、検証できる
  ("使わない let と、入れ子の途中の結果", "f :: nat, nat -> nat
f[M, N] = case M + M of z => 1 | s[K] => (let W = N in 2)
g :: nat, nat -> nat
g[M, N] = let U = M + N in let V = N in case U + N of z => V | s[K] => (case K + M of z => N | s[J] => (let W = U in J))
h2 :: nat -> nat, nat
h2[z] = 0, 0
h2[s[N]] = let P = h2[N] in P
h :: nat, nat -> nat, nat
h[M, N] = let A, B = h2[N] in (case A + M of z => (B, A) | s[X] => (X, B))
?- f[1, 5]
?- g[1, 2]
?- h[2, 2]", ["2", "4", "1, 0"]),
  ("問い合わせの if と case", "?- case 1 + 1 of z => 1 | N => N
?- if true then 1 + 1 else nil
?- case 0 + 0 of z => (1, 2) | N => (N, N)
?- if true then nil ++ nil else nil", ["2", "2", "1, 2", "nil"]),
  -- 節が付け方ごとに増える union でも、見える値は 1 つ
  ("同じ判断の union", "type le[nat, nat]

---------------- leZ
le[z, N]

le[M, N]
---------------- leS
le[s[M], s[N]]

leSS :: D : le[M, N] | le[N, M] -> le[s[M], s[N]] | le[s[N], s[M]]
leSS[leZ] = leS[leZ]
leSS[leS[E]] = leS[leS[E]]
leTotal :: M : nat, N : nat -> le[M, N] | le[N, M]
leTotal[z, N] = leZ
leTotal[s[M], z] = leZ
leTotal[s[M], s[N]] = leSS[leTotal[M, N]]
?- leTotal[2, 1]
?- leTotal[0, 0]", ["leS[leZ]", "leZ"])]

/-- 断る例と、エラーに入っているはずの文。 -/
def bad : List (String × String × String) := [
  ("組の数が足りない", "f :: nat -> nat, nat
f[N] = N", "20 行の等式: 結果は 2 個ですが、1 個あります"),
  ("組を引数にする", "f :: nat -> nat, nat
f[N] = N, N
g :: nat -> nat
g[N] = s[f[N]]", "組はここには書けません"),
  ("組を受ける数", "f :: nat -> nat, nat
f[N] = N, N
g :: nat -> nat
g[N] = let A, B, C = f[N] in A", "3 個の組で受けますが、値は 2 個です"),
  ("let の中の組の括弧", "f :: nat -> nat, nat
f[N] = let A = N + 1 in A, A", "括弧に入れます"),
  ("証明が違う組", "type even[nat]

---------------- evZ
even[z]

f :: N : nat -> M : nat, even[M]
f[N] = N, evZ", "型に合いません"),
  ("届かない等式", "f :: nat -> nat
f[N] = 1
f[z] = 2", "21:1: 'f' のこの等式には、どの入力も届きません"),
  ("届かない場合", "f :: nat -> nat
f[N] = case N + 1 of K => 1 | z => 2", "この場合には、どの値も届きません"),
  ("数と z は同じ", "p :: nat -> nat
p[0] = 1
p[z] = 2
p[s[N]] = N", "どの入力も届きません"),
  ("同じ変数が 2 度ある等式の後", "eq :: nat, nat -> nat
eq[N, N] = 1
eq[M, N] = 0", "残りの場合を分けられません"),
  ("case の足りない場合", "f :: nat -> nat
f[N] = case N + 1 of z => 1", "20 行の case: 入力 s[_]"),
  ("case の場合の型", "f :: nat -> nat
f[N] = case N + 1 of z => 1 | K => nil", "型に合いません"),
  ("if の条件の型", "f :: nat -> nat
f[N] = if N + 1 then 1 else 2", "この場合の形 true が、値の型に合いません。値の型は nat です"),
  ("case の外で場合の変数を使う", "f :: nat -> nat
f[N] = (case N of z => 1 | s[K] => K) + K", "右辺の変数 'K' が左辺にありません"),
  ("止まらない case", "f :: nat -> nat
f[N] = case N + 1 of z => 1 | K => f[K]", "小さくなる入力が見つかりません"),
  ("足りない場合", "p :: nat -> nat
p[s[N]] = N", "合う等式がありません"),
  ("止まらない", "loop :: nat -> nat
loop[N] = loop[N]", "小さくなる入力が見つかりません"),
  ("型が合わない（元の式で言う）", "p :: nat -> nat
p[N] = cons[N + N, nil]", "cons[(N + N), nil]"),
  ("入力の型が合わない", "p :: list[nat] -> nat
p[L] = L + 1", "行の等式"),
  ("右辺だけの変数", "p :: nat -> nat
p[N] = M", "右辺の変数 'M' が左辺にありません"),
  ("左辺の呼び出し", "p :: nat -> nat
p[M + N] = M", "パターンの中では、関数 '_+_' を呼べません"),
  ("型の中の呼び出し", "type even[nat]
p :: N : nat -> even[N + N]", "型の中では、関数 '_+_' を呼べません"),
  ("規則の中の呼び出し", "type even[nat]

---------------- ev
even[N + N]", "規則の中では、関数 '_+_' を呼べません"),
  ("型の宣言がない", "p[N] = N", "型の宣言がありません"),
  ("入力の数", "p :: nat -> nat
p[N] = p[N, N]", "入力は 1 個ですが、2 個あります"),
  ("入力のない関数", "two = 2", "入力のない関数は、まだ書けません"),
  ("構成子と同じ名前", "s :: nat -> nat
s[N] = N", "構成子の名前なので"),
  ("関数を値として渡す", "p :: nat -> nat
p[N] = N
?- cons[p, nil]", "型の宣言のどこかに"),
  ("関数を返す型で、関数を返さない", "ap :: N : nat -> (nat -> nat)
ap[N] = N", "'N' は関数ではありません"),
  ("関数を返す等式の左辺", "ap :: nat -> (nat -> nat)
ap[M, N] = M", "入力は 1 個ですが、左辺に 2 個あります"),
  ("関数を返す式", "ap :: N : nat -> nat
ap[N] = N + _", "ここの値の型 nat は、関数の型ではありません"),
  ("型の変数のある関数のリスト", "ap :: L : list[(A -> A)] -> nat
ap[L] = 0", "型の変数 'A' のある関数の型は、データに入れられません"),
  ("型の変数のある関数をデータに入れる", "ap :: F : (A -> B), L : list[(nat -> nat)] -> list[(nat -> nat)]
ap[F, L] = cons[F, L]", "20 行で、'ap' の 1 番目の入力の関数をデータに入れるため"),
  ("外の変数に依存する関数の型", "type even[nat]
ap :: N : nat -> list[(even[N] -> nat)]
ap[N] = nil", "外の変数 'N' は使えません"),
  ("証明を使う関数をデータに入れる", "type even[nat]

---------------- evZ
even[z]

ap :: D : even[N] -> list[(nat -> even[z])]
ap[D] = cons[fun N => (case D of evZ => evZ), nil]", "証明など"),
  ("データに入れた関数の型", "ap :: nat -> list[(nat -> nat)]
ap[N] = cons[fun X => cons[X, nil], nil]", "型に合いません"),
  ("データに入れた関数の入力の数", "ap :: nat -> list[(nat -> nat)]
ap[N] = cons[_+_, nil]", "残りの入力は 1 個ではありません"),
  ("どの関数の型にも合わない", "two ::= two[(nat -> nat), (bool -> nat)]
?- cons[fun X => cons[X, nil], nil]", "(nat -> nat), (bool -> nat) の、どれにも合いません"),
  -- 型 d の値を d の関数に入れて、止まらない計算を作る
  ("自分に渡す関数", "d ::= d[(d -> d)]
self :: d -> d
self[X] = case X of d[F] => F[X]
w :: nat -> d
w[N] = d[fun X => self[X]]
?- self[w[0]]", "データに入れた関数 (d -> d) の呼び出し"),
  ("データの関数から自分を呼ぶ", "d ::= d[(d -> nat)]
w :: d -> nat
w[d[F]] = F[d[F]]
?- w[d[w]]", "小さくなる入力が見つかりません"),
  ("エラーに中の名前を出さない", "f :: list[(nat -> nat)] -> nat
f[L] = case L of cons[s, K] => 1 | X => 0", "値の型は list[(nat -> nat)] です"),
  ("関数を構成子に入れる", "ap :: N : nat -> list[nat]
ap[N] = cons[fun X => X, nil]", "ここの値の型 nat は、関数の型ではありません"),
  ("関数を場合に分ける", "ap :: N : nat -> nat
ap[N] = case N + _ of s[X] => 1 | X => 2", "場合に分けられません"),
  ("関数でないものを呼ぶ", "ap :: N : nat -> nat
ap[N] = N[1]", "'N' は関数ではありません"),
  ("関数の入力の数", "ap :: F : (nat -> nat), N : nat -> nat
ap[F, N] = F[N, N]", "入力は 1 個ですが、2 個あります"),
  ("fun の入力の数", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
?- map[fun X Y => X, cons[1, nil]]", "この fun の入力は 2 個です"),
  ("fun の本体の型", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
f :: L : list[nat] -> list[nat]
f[L] = map[fun X => cons[X, nil], L]", "型に合いません"),
  ("fun の入力の足りない場合", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
?- map[fun s[X] => X, cons[1, nil]]", "22 行の fun"),
  ("fun の入力の型が決まらない", "foldr :: F : (A, B -> B), Z : B, L : list[A] -> B
foldr[F, Z, nil] = Z
foldr[F, Z, cons[X, L]] = F[X, foldr[F, Z, L]]
?- foldr[fun X R => R ++ cons[X, nil], nil, cons[1, nil]]", "fun (X : nat) =>"),
  ("fun の書いた型が違う", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
?- map[fun (X : bool) => X, cons[1, nil]]", "書いた型と合いません"),
  ("fun の書き方", "?- fun 1", "fun X => 式"),
  ("自分を fun の中で呼ぶ", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
t ::= node[list[t]]
mirror :: t -> t
mirror[node[L]] = node[map[fun X => mirror[X], L]]", "停止が確かめられません"),
  ("型の合わない関数を渡す", "map :: F : (A -> B), L : list[A] -> list[B]
map[F, nil] = nil
map[F, cons[X, L]] = cons[F[X], map[F, L]]
f :: L : list[bool] -> list[nat]
f[L] = map[s, L]", "型に合いません"),
  ("問い合わせの変数", "?- X + 1", "変数は書けません"),
  ("関数でないものの適用", "?- s z z", "'s[z]' は関数ではありません")]

def eval (slow : Bool) (l : Loaded) : List String :=
  l.queries.map fun (t, k, q) =>
    match k, q with
    | .expr v, some q => match UDep.elabQuery l.src.env q with
      | .ok q =>
        let r := PrologMercury.runBest l.program q (slow := slow)
        if recheck l q r then "再検査で誤り" else
        match valueOf l v q r with
        | .ok u => l.show u
        | .error e => s!"エラー: {e}"
      | .error e => s!"エラー: {e}"
    | _, _ => l.showTree t

/-- 問い合わせのゴールの答え（手で書いた述語と比べる）。 -/
def rawAnswers (env : UDep.Env) (program : Prolog.Program) (qs : List Prolog.Query) : List (List (List String)) :=
  qs.map fun q => match UDep.elabQuery env q with
    | .ok q => (PrologMercury.runBest program q).answers.map fun (_, vs) => vs.map fun v => Prolog.show' [] v
    | .error e => [[e]]

/-- 手で書いた述語。`examples/nat.mf` の関数と同じもの。 -/
def byHand : String := "#use udep
nat ::= z | s[nat]
list[T] ::= nil | cons[T, list[T]]
plus :: nat, nat -> nat
plus[z, N, N]
plus[s[M], N, s[R]] :- plus[M, N, R]
times :: nat, nat -> nat
times[z, N, z]
times[s[M], N, R] :- times[M, N, K], plus[N, K, R]
app :: list[A], list[A] -> list[A]
app[nil, K, K]
app[cons[X, L], K, cons[X, R]] :- app[L, K, R]
rev :: list[A] -> list[A]
rev[nil, nil]
rev[cons[X, L], R] :- rev[L, K], app[K, cons[X, nil], R]
fact :: nat -> nat
fact[z, 1]
fact[s[N], R] :- fact[N, K], times[s[N], K, R]
size :: nat | list[nat] -> nat
size[z, z]
size[s[N], s[N]]
size[nil, z]
size[cons[X, L], s[R]] :- size[L, R]
?- times[2, 3, A], plus[1, A, B]
?- rev[cons[1, cons[2, cons[3, nil]]], A]
?- fact[4, A]
?- size[5, A], size[cons[7, cons[8, nil]], B], plus[A, B, C]
"

/-! 等式の意味そのままの評価器: 上から順に、初めに合った等式を使う。翻訳を通さずに、翻訳した述語と比べる。 -/

/-- 値。関数は、環境と入力のパターンと式（`fun`）か、名前と先頭の入力。 -/
inductive V where
  | node (l : Mixfix.Label) (cs : List V)
  | clo (env : List (String × V)) (ps : List Mixfix.Tree) (body : Mixfix.Tree)
  | part (name : String) (args : List V)
  deriving Inhabited

partial def V.dump : V → String
  | .node l cs => (Mixfix.Hedge.node () l [] : Mixfix.Hedge Unit).dump ++ "[" ++ ",".intercalate (cs.map dump) ++ "]"
  -- 関数の値は、呼んだ結果で比べる
  | .clo .. | .part .. => "<fun>"

partial def matchV (b : List (String × V)) : Mixfix.Tree → V → Option (List (String × V))
  | .node _ (.mix "_:_") [p, _], v => matchV b p v
  | .node _ (.sym "_") [], _ => some b
  | .node _ l ps, v =>
    let isVar := match l with | .sym n => isVarName n && ps.isEmpty | _ => false
    match l, v with
    | .sym n, _ =>
      if isVar then match b.lookup n with
        | some u => if u.dump == v.dump then some b else none
        | none => some ((n, v) :: b)
      else inside l ps v
    | _, _ => inside l ps v
where
  inside (l : Mixfix.Label) (ps : List Mixfix.Tree) (v : V) : Option (List (String × V)) := match v with
    | .node l' vs => if l == l' && ps.length == vs.length then (ps.zip vs).foldlM (fun b (p, v) => matchV b p v) b else none
    | _ => none

/-- 関数の値（`fun`、入力の足りない名前、`_` のある式）の意味も、ここで別に書く。 -/
partial def refEval (ns : Names) (es : List Eqn) (b : List (String × V)) (t : Mixfix.Tree) : Option V := do
  let .node sp l cs := t
  match l, cs with
  | .sym "let_in_", [bind, body] =>
    let (x, e) ← binding? bind
    refEval ns es (← matchV' b x (← refEval ns es b e)) body
  | .sym "case_of_", [e, as] =>
    let v ← refEval ns es b e
    (UDep.bars as).firstM fun
      | .node _ (.sym "_=>_") [p, e] => do refEval ns es (← matchV' b p v) e
      | _ => none
  | .sym "fun_", [.node _ _ [xs, e]] => return .clo b (spaced xs) e
  | .sym "if_then_else_", [c, x, y] =>
    if cs.any isHole then refHoles else
    match ← refEval ns es b c with
    | .node (.sym "true") [] => refEval ns es b x
    | .node (.sym "false") [] => refEval ns es b y
    -- `if` を構成子として宣言した例
    | c => return .node l [c, ← refEval ns es b x, ← refEval ns es b y]
  | .mix "__", [f, a] => applyV (← refEval ns es b f) [← refEval ns es b a]
  | .mix "_,_", _ => return .node l (← cs.mapM (refEval ns es b))
  | .sym n, _ =>
    if cs.any isHole then refHoles else
    if isVarName n && cs.isEmpty then b.lookup n else
    let vs ← cs.mapM (refEval ns es b)
    if isVarName n then applyV (← b.lookup n) vs else call n vs
  | _, _ => none
where
  -- 内側の名前が勝つ
  matchV' (b : List (String × V)) (p : Mixfix.Tree) (v : V) : Option (List (String × V)) :=
    (matchV [] p v).map (· ++ b)
  -- `_` を順に、新しい名前の入力にする
  refHoles : Option V := match t with
    | .node sp l cs =>
      let (cs', ps) := cs.foldl (fun (cs', ps) c =>
        if isHole c then
          let x : Mixfix.Tree := .node sp (.sym s!"Hole{ps.length}") []
          (cs' ++ [x], ps ++ [x])
        else (cs' ++ [c], ps)) (([], []) : List Mixfix.Tree × List Mixfix.Tree)
      some (.clo b ps (.node sp l cs'))
  call (n : String) (vs : List V) : Option V :=
    if ns.ctors.contains (n, vs.length) then some (.node (.sym n) vs) else
    -- 関数を返す関数は、左辺の入力を渡した値に、残りの入力を渡す
    match ns.fn? n vs.length with
    | some f => (apply (es.filter fun e => e.fn.name == n && e.fn.arity == f.arity) (vs.take f.given)).bind fun v =>
        if f.given < vs.length then applyV v (vs.drop f.given) else some v
    | none => if ns.partialUse n vs.length || ns.rules.contains n then
        (if ns.rules.contains n then some (.node (.sym n) vs) else some (.part n vs)) else some (.node (.sym n) vs)
  applyV (f : V) (vs : List V) : Option V := match f with
    | .part n as => call n (as ++ vs)
    | .clo env ps e =>
      if ps.length < vs.length then (applyV f (vs.take ps.length)).bind fun g => applyV g (vs.drop ps.length) else
      -- 入力が足りなければ、残りを入力に取る関数
      if vs.length < ps.length then
        ((ps.zip vs).foldlM (fun b (p, v) => matchV b p v) []).map fun b' => .clo (b' ++ env) (ps.drop vs.length) e
      else ((ps.zip vs).foldlM (fun b (p, v) => matchV b p v) []).bind fun b' => refEval ns es (b' ++ env) e
    | .node .. => none
  apply (fs : List Eqn) (vs : List V) : Option V :=
    let r : Option (Option V) := fs.findSome? fun e => match e.lhs with
      | .node _ _ ps => ((ps.zip vs).foldlM (fun b (p, v) => matchV b p v) []).map fun b => refEval ns es b e.rhs
    r.join

partial def toV (clos : List String) : Term → Option V
  | .node _ l as => do
    if let .sym n := l then if clos.contains n then return .clo [] [] (.node ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ (.sym n) [])
    return .node l (← as.mapM (toV clos))
  | .var _ => none

/-- 型に入る入力を並べて、素朴な評価器と翻訳した述語を比べる。調べた数と、違った例。 -/
def compare (text : String) (files : List (String × String)) (l : Loaded) : Nat × List String := Id.run do
  let .ok (_, trees, _) := UDep.readTrees text files "fp" | return (0, ["読めない"])
  let .ok sp := split trees | return (0, ["読めない"])
  let env := l.src.env
  let clos := l.clos.map (·.ctor)
  let fnNames := l.fnTys.map (·.1)
  -- データの関数の型を含むか
  let rec mentions (fuel : Nat) (t : Term) : Bool := match fuel, t with
    | fuel + 1, .node _ l as => (match l with
        | .sym n => fnNames.contains n || (env.datas.find? (·.name == n)).any fun d => d.alts.any (mentions fuel)
        | _ => false) || as.any (mentions fuel)
    | _, _ => false
  let mut n := 0
  let mut bad := []
  for f in sp.names.fns do
    unless sp.eqns.any fun e => e.fn.name == f.name && e.fn.arity == f.arity do continue
    let some q := env.sigs.find? fun s => UDep.plainName s.name == f.name && s.ins.length == f.arity | continue
    -- 関数を受け取る関数は、呼ぶ側の関数と問い合わせで比べる
    if q.ins.any fun a => (UDep.predTy? a.ty).isSome || mentions 4 a.ty then continue
    -- 判断を入力に取る関数は、並べられないので飛ばす
    unless q.impl.isEmpty do continue
    -- 型の変数は nat にする
    let nat := Term.node none (.sym "nat") []
    let inputs := q.ins.map fun a => (UDep.Sem.enum env 13 (a.ty.sub fun _ => nat)).take 12
    let tuples := (inputs.foldr (fun xs acc => xs.flatMap fun x => acc.map (x :: ·)) [[]]).take 150
    for ts in tuples do
      let goal := Term.node none (.sym q.name) (ts ++ (List.range f.outs).map .var)
      let .ok g := UDep.elabQuery env { goal, names := (List.range f.outs).map (s!"R{·}") } | continue
      let got := ((PrologMercury.runBest l.program g).answers.map fun (_, vs) =>
        toV clos (showTup (tup ((vs.take f.outs).map (UDep.hide env)))))
      let want := (ts.mapM (toV clos)).bind fun vs => refEval.call sp.names sp.eqns f.name vs
      n := n + 1
      unless want.isSome && !got.isEmpty && got.all (fun v => v.map (·.dump) == want.map (·.dump)) do
        bad := s!"{l.show goal}: {got.map (·.map (·.dump))} / {want.map (·.dump)}" :: bad
      -- 定理が使う意味（`Fp/Meaning.lean`）も、同じ値になる
      if (l.checked.E.fn? q.name).isSome then
        let v := Core.evalF l.checked.E 1000000 (.call q.name (Core.vals ts))
        unless (v.bind fun v => toV clos (showTup v)).map (·.dump) == want.map (·.dump) do
          bad := s!"{l.show goal}: 意味の評価器 {v.map (l.show ·)} / {want.map (·.dump)}" :: bad
  return (n, bad)

/-- 検証した関数の節を 1 つずつ壊して、検証器が断るかを調べる。壊した数と、通ってしまったもの。 -/
def breakClauses (l : Loaded) : Nat × List String := Id.run do
  let E := l.checked.E
  let A := l.checked.A
  let mut n := 0
  let mut bad := []
  for c in l.program do
    let .node sp (.sym f) as := c.head | continue
    unless Core.known E A f do continue
    -- 出力を変える
    let out := Term.node sp (.sym f) (as.dropLast ++ [.node none (.sym "s") [as.getLast?.getD (.var 0)]])
    -- 本体のゴールを 1 つ消す。別の関数を呼ぶ
    let drops := (List.range c.body.length).map fun i => { c with body := c.body.eraseIdx i }
    let others := (List.range c.body.length).map fun i => { c with body := c.body.modify i other }
    for c' in { c with head := out } :: drops ++ others do
      n := n + 1
      -- 消しても意味が変わらないのは、値を使わないゴールだけ
      let unused := c'.body.length < c.body.length || c'.head.same c.head
      let same := unused && usesAll c c'
      if Core.clauseB E A c' && !same then bad := s!"{f}: {l.show c'.head}" :: bad
  return (n, bad)
where
  other : Term → Term
    | .node sp (.sym _) as => .node sp (.sym "other") as
    | g => g
  -- 消した（変えた）ゴールの出力が、ほかで使われていない
  usesAll (c c' : Prolog.Clause) : Bool :=
    let gone := c.body.filter fun g => !c'.body.any (·.same g)
    gone.all fun g => match g with
      | .node _ _ as => match as.getLast? with
        | some (.var v) => ((c.head :: c.body).flatMap Term.vars).count v == 1
        | _ => false
      | _ => false

/-- 重なった節（`isZero[N, 0]` が `isZero[z]` にも合う）を断る。 -/
def overlap : Bool :=
  let sym (n : String) (as : List Term := []) := Term.node none (.sym n) as
  let eqs : Core.Arms := .cons (.con "#in" [.con "z" []]) (.con "yes" .nil) (.cons (.con "#in" [.var "N"]) (.con "no" .nil) .nil)
  let E : Core.Eqs := [Core.FnDef.mk "isZero" 1 1 eqs]
  let c (i o : Term) : Prolog.Clause := { name := "", head := sym "isZero" [i, o], body := [], nvars := 1 }
  Core.checkB [c (sym "z") (sym "yes"), c (sym "s" [.var 0]) (sym "no")] E [] &&
    !Core.checkB [c (sym "z") (sym "yes"), c (.var 0) (sym "no")] E []

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def main : IO UInt32 := do
  let mut fails := 0
  let mut compared := 0
  let mut verified := 0
  let mut broken := 0
  unless overlap do fails := fails + 1; IO.println "✗ 検証器: 重なった節"
  let dirs : List System.FilePath := ["lib", "../lean-union-dependent/lib", "../lean-mixfix/lib"]
  let files ← UDep.collectFiles "examples" dirs pre
  for (name, body, want) in good do
    match load (pre ++ body) files with
    | .error es => fails := fails + 1; IO.println s!"✗ {name}: {es}"
    | .ok l =>
      let (n, diff) := compare (pre ++ body) files l
      compared := compared + n
      unless diff.isEmpty do fails := fails + 1; IO.println s!"✗ {name}: 等式の意味と違う: {diff.take 3}"
      verified := verified + l.checked.E.length
      unless l.checked.failed.isEmpty do fails := fails + 1; IO.println s!"✗ {name}: 翻訳を検証できない: {l.checked.failed}"
      let (k, passed) := breakClauses l
      broken := broken + k
      unless passed.isEmpty do fails := fails + 1; IO.println s!"✗ {name}: 壊した節が検証を通る: {passed.take 3}"
      for slow in [false, true] do
        let got := eval slow l
        if got != want then fails := fails + 1; IO.println s!"✗ {name}（slow = {slow}）: {got}"
  for (name, body, want) in bad do
    match load (pre ++ body) files with
    | .ok _ => fails := fails + 1; IO.println s!"✗ {name}: 通ってしまった"
    | .error es =>
      let msg := "\n".intercalate es
      unless has msg want do fails := fails + 1; IO.println s!"✗ {name}: エラーの文が違う: {msg}"
      if has msg "Tmp" then fails := fails + 1; IO.println s!"✗ {name}: 途中の変数が見える: {msg}"
  -- 例のファイル。値と、手で書いた述語との比較
  let text ← IO.FS.readFile "examples/nat.mf"
  match load text files, UDep.parseSource byHand files with
  | .ok l, .ok src =>
    let got := eval false l
    if got != ["7", "cons[3, cons[2, cons[1, nil]]]", "24", "7"] then
      fails := fails + 1; IO.println s!"✗ nat.mf: {got}"
    let rep := UDep.checkAll src
    -- 途中の変数の番号の付き方は違うので、最後の値で比べる
    let last (xs : List (List (List String))) := xs.map (·.map fun vs => vs.getLast?)
    let a := last (rawAnswers l.src.env l.program l.src.queries)
    let b := last (rawAnswers src.env (src.rules ++ rep.program) src.queries)
    unless rep.errors.isEmpty && a.length == 4 && a == b do
      fails := fails + 1; IO.println s!"✗ 手で書いた述語と違う: {a} {b} {rep.errors}"
  | .error es, _ => fails := fails + 1; IO.println s!"✗ nat.mf: {es}"
  | _, .error e => fails := fails + 1; IO.println s!"✗ 手で書いた述語: {e}"
  match load (← IO.FS.readFile "examples/calc.mf") files with
  | .ok l => for slow in [false, true] do
      unless eval slow l == ["6", "stuck", "7"] do
        fails := fails + 1; IO.println s!"✗ calc.mf: {eval slow l}"
  | .error es => fails := fails + 1; IO.println s!"✗ calc.mf: {es}"
  for (f, want) in [("arith", ["3, plusS[plusS[plusZ]]", "3, plusS[plusZ], plusS[plusS[plusZ]]", "5", "plus[2, 1, R]"]),
      ("union", ["odS[evS[odS[evZ]]]", "leS[leZ]", "4, evS[odS[evS[odS[evZ]]]]", "2, odS[evS[odS[evS[odS[evZ]]]]]"]),
      ("higher", ["cons[2, cons[3, nil]]", "cons[4, cons[5, nil]]", "6", "cons[1, cons[2, nil]]", "cons[3, nil]",
        "cons[cons[11, nil], cons[cons[12, nil], nil]]", "7", "cons[true, cons[2, nil]]", "cons[1, cons[2, nil]]", "cons[cons[2, nil], nil]", "cons[3, cons[2, cons[1, nil]]]"]),
      ("closure", ["3", "cons[2, nil]", "7", "7", "28", "7", "13", "cons[fun X => 1 + X, cons[fun X => 2 + X, nil]]", "36",
        "cons[5, cons[4, nil]]", "10", "16", "13", "4", "10"])] do
    match load (← IO.FS.readFile s!"examples/{f}.mf") files with
    | .ok l => for slow in [false, true] do
        unless eval slow l == want do fails := fails + 1; IO.println s!"✗ {f}.mf: {eval slow l}"
    | .error es => fails := fails + 1; IO.println s!"✗ {f}.mf: {es}"
  match load (← IO.FS.readFile "examples/even.mf") files with
  | .ok l => unless eval false l == ["odS[evS[odS[evZ]]]", "even[4]", "odS[evS[odS[evZ]]]", "odS[evS[odS[evZ]]]", "2"] do
      fails := fails + 1; IO.println s!"✗ even.mf: {eval false l}"
  | .error es => fails := fails + 1; IO.println s!"✗ even.mf: {es}"
  for f in ["nat", "even", "calc", "arith", "union", "higher", "closure"] do
    let text ← IO.FS.readFile s!"examples/{f}.mf"
    if let .ok l := load text files then
      let (n, diff) := compare text files l
      compared := compared + n
      verified := verified + l.checked.E.length
      unless l.checked.failed.isEmpty do fails := fails + 1; IO.println s!"✗ {f}.mf: 翻訳を検証できない: {l.checked.failed}"
      unless diff.isEmpty do fails := fails + 1; IO.println s!"✗ {f}.mf: 等式の意味と違う: {diff.take 3}"
  IO.println s!"素朴な評価器と比べた入力: {compared} 個"
  IO.println s!"翻訳を検証した関数（問い合わせの式も）: {verified} 個、断った壊した節: {broken} 個"
  IO.println s!"{good.length + bad.length + 9} 件中 {fails} 件失敗"
  return if fails == 0 then 0 else 1
