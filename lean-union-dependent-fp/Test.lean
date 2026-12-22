import Fp

open Fp Prolog

def pre : String := "#use fp
#op 65 left _+_
#op 60 right _++_
#op 30 none if_then_else_

nat ::= z | s[nat]
list[T] ::= nil | cons[T, list[T]]
bool ::= tru | fls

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
  ("mixfix の名前", "if _ then _ else _ :: bool, A, A -> A
if tru then X else Y = X
if fls then X else Y = Y
?- if fls then 1 else 2 + 3", ["5"]),
  ("引数の数が違う同じ名前", "f :: nat -> nat
f[N] = f[N, N]
f :: nat, nat -> nat
f[M, N] = M + N
?- f[4]
?- f[4, 1]", ["8", "5"]),
  ("呼び合う関数", "isEven :: nat -> bool
isEven[z] = tru
isEven[s[N]] = isOdd[N]
isOdd :: nat -> bool
isOdd[z] = fls
isOdd[s[N]] = isEven[N]
?- isEven[7]", ["fls"]),
  ("数で書いたパターン", "p :: nat -> nat
p[0] = 9
p[s[N]] = N
?- p[0]", ["9"]),
  ("部分型の結果", "evenN ::= z | s[s[evenN]]
dbl :: nat -> evenN
dbl[z] = z
dbl[s[N]] = s[s[dbl[N]]]
?- dbl[2] + 1", ["5"]),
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
  ("重なる等式", "isZero :: nat -> nat
isZero[z] = 1
isZero[N] = z", "isZero[0] に両方が当てはまります"),
  ("数と z の重なり", "p :: nat -> nat
p[0] = 1
p[z] = 2
p[s[N]] = N", "重なります"),
  ("2 つ目の入力まで見た重なり", "f :: nat, nat -> nat
f[z, N] = N
f[M, z] = M
f[s[M], s[N]] = z", "f[z, z] に両方が当てはまります"),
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
p[M + N] = M", "等式の左のパターンの中では、関数 '_+_' を呼べません"),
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
?- cons[p, nil]", "段 4"),
  ("関数を受け取る", "ap :: F : (nat -> nat), N : nat -> nat
ap[F, N] = F[N]", "段 4"),
  ("問い合わせの変数", "?- X + 1", "変数は書けません"),
  ("書かない適用", "?- s z", "f[X, Y] と書きます")]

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

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def main : IO UInt32 := do
  let mut fails := 0
  let dirs : List System.FilePath := ["lib", "../lean-union-dependent/lib", "../lean-mixfix/lib"]
  let files ← UDep.collectFiles "examples" dirs pre
  for (name, body, want) in good do
    match load (pre ++ body) files with
    | .error es => fails := fails + 1; IO.println s!"✗ {name}: {es}"
    | .ok l =>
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
  match load (← IO.FS.readFile "examples/even.mf") files with
  | .ok l => unless (eval false l).head? == some "odS[evS[odS[evZ]]]" do
      fails := fails + 1; IO.println s!"✗ even.mf: {eval false l}"
  | .error es => fails := fails + 1; IO.println s!"✗ even.mf: {es}"
  IO.println s!"{good.length + bad.length + 3} 件中 {fails} 件失敗"
  return if fails == 0 then 0 else 1
