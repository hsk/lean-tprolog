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
  ("問い合わせの case", "?- case 1 of z => 1 | N => N", "問い合わせの中にはまだ書けません"),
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

/-! 等式の意味そのままの評価器: 上から順に、初めに合った等式を使う。翻訳を通さずに、翻訳した述語と比べる。 -/

abbrev V := Mixfix.Hedge Unit

partial def matchV (b : List (String × V)) : Mixfix.Tree → V → Option (List (String × V))
  | .node _ (.mix "_:_") [p, _], v => matchV b p v
  | .node _ l ps, v@(.node _ l' vs) =>
    match l, ps with
    | .sym "_", [] => some b
    | .sym n, [] =>
      if isVarName n then match b.lookup n with
        | some u => if u == v then some b else none
        | none => some ((n, v) :: b)
      else if l == l' && vs.isEmpty then some b else none
    | _, _ => if l == l' && ps.length == vs.length then (ps.zip vs).foldlM (fun b (p, v) => matchV b p v) b else none

partial def refEval (es : List Eqn) (b : List (String × V)) (t : Mixfix.Tree) : Option V := do
  let .node _ l cs := t
  match l, cs with
  | .sym "let_in_", [bind, body] =>
    let (x, e) ← binding? bind
    refEval es (← matchV' b x (← refEval es b e)) body
  | .sym "case_of_", [e, as] =>
    let v ← refEval es b e
    (UDep.bars as).firstM fun
      | .node _ (.sym "_=>_") [p, e] => do refEval es (← matchV' b p v) e
      | _ => none
  | .sym "if_then_else_", [c, x, y] =>
    match ← refEval es b c with
    | .node _ (.sym "true") [] => refEval es b x
    | .node _ (.sym "false") [] => refEval es b y
    -- `if` を構成子として宣言した例
    | c => return .node () l [c, ← refEval es b x, ← refEval es b y]
  | .mix "_,_", _ => return .node () l (← cs.mapM (refEval es b))
  | .sym n, _ =>
    if isVarName n && cs.isEmpty then b.lookup n else
    let vs ← cs.mapM (refEval es b)
    match es.filter fun e => e.fn.name == n && e.fn.arity == vs.length with
    | [] => return .node () l vs
    | fs => apply fs vs
  | _, _ => none
where
  -- 内側の名前が勝つ
  matchV' (b : List (String × V)) (p : Mixfix.Tree) (v : V) : Option (List (String × V)) :=
    (matchV [] p v).map (· ++ b)
  apply (fs : List Eqn) (vs : List V) : Option V :=
    let r : Option (Option V) := fs.findSome? fun e => match e.lhs with
      | .node _ _ ps => ((ps.zip vs).foldlM (fun b (p, v) => matchV b p v) []).map fun b => refEval es b e.rhs
    r.join

partial def toV : Term → Option V
  | .node _ l as => do return .node () l (← as.mapM toV)
  | .var _ => none

/-- 型に入る入力を並べて、素朴な評価器と翻訳した述語を比べる。調べた数と、違った例。 -/
def compare (text : String) (files : List (String × String)) (l : Loaded) : Nat × List String := Id.run do
  let .ok (_, trees, _) := UDep.readTrees text files "fp" | return (0, ["読めない"])
  let .ok sp := split trees | return (0, ["読めない"])
  let env := l.src.env
  let mut n := 0
  let mut bad := []
  for f in sp.names.fns do
    unless sp.eqns.any fun e => e.fn.name == f.name && e.fn.arity == f.arity do continue
    let some q := env.sigs.find? fun s => UDep.plainName s.name == f.name && s.ins.length == f.arity | continue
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
        toV (showTup (tup ((vs.take f.outs).map (UDep.hide env)))))
      let want := (ts.mapM toV).bind fun vs => refEval.apply sp.eqns (sp.eqns.filter fun e => e.fn.name == f.name && e.fn.arity == f.arity) vs
      n := n + 1
      unless want.isSome && !got.isEmpty && got.all (fun v => v.map (·.dump) == want.map (·.dump)) do
        bad := s!"{l.show goal}: {got.map (·.map (·.dump))} / {want.map (·.dump)}" :: bad
  return (n, bad)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def main : IO UInt32 := do
  let mut fails := 0
  let mut compared := 0
  let dirs : List System.FilePath := ["lib", "../lean-union-dependent/lib", "../lean-mixfix/lib"]
  let files ← UDep.collectFiles "examples" dirs pre
  for (name, body, want) in good do
    match load (pre ++ body) files with
    | .error es => fails := fails + 1; IO.println s!"✗ {name}: {es}"
    | .ok l =>
      let (n, diff) := compare (pre ++ body) files l
      compared := compared + n
      unless diff.isEmpty do fails := fails + 1; IO.println s!"✗ {name}: 等式の意味と違う: {diff.take 3}"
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
      ("union", ["odS[evS[odS[evZ]]]", "leS[leZ]", "4, evS[odS[evS[odS[evZ]]]]", "2, odS[evS[odS[evS[odS[evZ]]]]]"])] do
    match load (← IO.FS.readFile s!"examples/{f}.mf") files with
    | .ok l => for slow in [false, true] do
        unless eval slow l == want do fails := fails + 1; IO.println s!"✗ {f}.mf: {eval slow l}"
    | .error es => fails := fails + 1; IO.println s!"✗ {f}.mf: {es}"
  match load (← IO.FS.readFile "examples/even.mf") files with
  | .ok l => unless eval false l == ["odS[evS[odS[evZ]]]", "even[4]", "odS[evS[odS[evZ]]]", "odS[evS[odS[evZ]]]", "2"] do
      fails := fails + 1; IO.println s!"✗ even.mf: {eval false l}"
  | .error es => fails := fails + 1; IO.println s!"✗ even.mf: {es}"
  for f in ["nat", "even", "calc", "arith", "union"] do
    let text ← IO.FS.readFile s!"examples/{f}.mf"
    if let .ok l := load text files then
      let (n, diff) := compare text files l
      compared := compared + n
      unless diff.isEmpty do fails := fails + 1; IO.println s!"✗ {f}.mf: 等式の意味と違う: {diff.take 3}"
  IO.println s!"素朴な評価器と比べた入力: {compared} 個"
  IO.println s!"{good.length + bad.length + 6} 件中 {fails} 件失敗"
  return if fails == 0 then 0 else 1
