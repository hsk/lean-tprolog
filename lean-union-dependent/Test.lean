import UDep
import PrologFast
import PrologMercury

open UDep Prolog Mixfix

def header : String := "#use udep
nat ::= zero | succ[nat]
list[T] ::= nil | cons[T, list[T]]
type plus[nat, nat, nat]

---------------- plusZ
plus[zero, N, N]

plus[M, N, R]
---------------- plusS
plus[succ[M], N, succ[R]]

type eq[nat, nat]

---------------- refl
eq[N, N]

type ev[nat]
type od[nat]

---------------- evZ
ev[zero]

od[N]
---------------- evS
ev[succ[N]]

ev[N]
---------------- odS
od[succ[N]]

type le[nat, nat]

---------------- leZ
le[zero, N]

le[M, N]
---------------- leS
le[succ[M], succ[N]]

evenV ::= zero | succ[oddV]
oddV ::= succ[evenV]

q :: N : nat -> plus[N, zero, N]
q[zero, plusZ]
q[succ[M], plusS[D]] :- q[M, D]
"

def run (files : List (String × String)) (body : String) : Except String Report := do
  let src ← (UDep.parseSource (header ++ body) files).mapError toString
  return checkAll src

/-- 通るべき証明。 -/
def good : List (String × String) := [
  ("n + 0 = n", ""),
  ("同じ項で呼ぶ（順位で減らす）", "p :: N : nat -> plus[N, zero, N]
p[zero, plusZ]
p[succ[M], plusS[D]] :- r[M, D]
r :: N : nat -> plus[N, zero, N]
r[N, D] :- p[N, D]"),
  ("規則の前提に値の型を書く", "type isEv[nat]

X : evenV
---------------- byV
isEv[X]

p :: N : evenV -> isEv[N]
p[N, byV]"),
  ("Σ の出力", "p :: M : nat, N : nat -> R : nat, plus[M, N, R]
p[zero, N, N, plusZ]
p[succ[M], N, succ[R], plusS[D]] :- p[M, N, R, D]"),
  ("索引を証人にする", "p :: D : plus[M, N, R] -> S : nat, plus[M, N, S]
p[D, R, D]"),
  ("節のない否定", "p :: eq[zero, succ[N]] -> bot"),
  ("od[zero] は空", "p :: od[zero] -> bot"),
  ("索引の単一化", "p :: eq[A, B] -> eq[succ[A], succ[B]]
p[refl, refl]"),
  ("暗黙の引数を書く", "p :: N : nat -> plus[zero, N, N]
p[N, plusZ[N]]"),
  ("union の除去", "p :: D : ev[N] | od[N] -> ev[succ[N]] | od[succ[N]]
p[evZ, odS[evZ]]
p[evS[D], odS[evS[D]]]
p[odS[D], evS[odS[D]]]"),
  ("索引の違う union", "p :: D : le[M, N] | le[N, M] -> le[succ[M], succ[N]] | le[succ[N], succ[M]]
p[leZ, leS[leZ]]
p[leS[E], leS[leS[E]]]"),
  ("union への部分型", "p :: D : ev[N] -> ev[N] | od[N]
p[D, D]"),
  ("値の部分型", "p :: N : evenV -> nat
p[N, N]"),
  ("値の union", "p :: N : evenV | oddV -> nat
p[N, N]"),
  ("型の引数の共変", "p :: L : list[evenV] -> list[nat]
p[L, L]"),
  ("細分から判断", "p :: N : evenV -> ev[N]
p[zero, evZ]
p[succ[succ[N]], evS[odS[D]]] :- p[N, D]"),
  ("どの N にも証明を返す述語を渡す", "app :: F : (N : nat -> plus[N, zero, N]), X : nat -> plus[X, zero, X]
app[F, X, D] :- call[F, X, D]
p :: N : nat -> plus[N, zero, N]
p[N, D] :- app[q, N, D]"),
  ("後で型を書いた述語を呼ぶ", "p :: N : nat -> nat
p[N, M] :- r[N, M]
r :: N : nat -> nat
r[N, N]"),
  ("前の定理を使う", "p :: N : nat -> plus[succ[N], zero, succ[N]]
p[N, plusS[D]] :- q[N, D]"),
  ("構成子で作る入力は、変数の入力の後に検査する（暗黙の引数の型を確かめるため）", "val2 ::= zero | succ[val2]
type value2[nat]

V : val2
---------------- vl2
value2[V]

type isz2[nat]

---------------- iz2
isz2[zero]

q :: D : isz2[E], V : value2[E] -> isz2[E]
q[D, vl2, D]
p :: D : isz2[E] -> isz2[E]
p[iz2, R] :- q[iz2, vl2, R]"),
  ("値の型の交差は union に分配する（両向き）", "ev2 ::= zero | succ[od2]
od2 ::= succ[ev2]
d1 :: X : nat & (ev2 | od2) -> (nat & ev2) | (nat & od2)
d1[X, X]
d2 :: X : (nat & ev2) | (nat & od2) -> nat & (ev2 | od2)
d2[X, X]"),
  ("深い場合分け（網羅の木の深さの上限は、頭のパターンの深さに合わせる）", "deep :: N : nat -> nat
deep[zero, zero]
deep[succ[zero], zero]
deep[succ[succ[zero]], zero]
deep[succ[succ[succ[zero]]], zero]
deep[succ[succ[succ[succ[zero]]]], zero]
deep[succ[succ[succ[succ[succ[zero]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[zero]]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[succ[zero]]]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[succ[succ[zero]]]]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[succ[succ[succ[zero]]]]]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[succ[succ[succ[succ[zero]]]]]]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[succ[succ[succ[succ[succ[zero]]]]]]]]]]], zero]
deep[succ[succ[succ[succ[succ[succ[succ[succ[succ[succ[succ[succ[M]]]]]]]]]]]], M]"),
  ("頭の判断の注釈は、判断の規則ごとの節に展開する（違う判断の union を変数で受ける）", "sw :: R : ev[N] | od[N] -> od[N] | ev[N]
sw[(S : ev[N]), S]
sw[(S : od[N]), S]"),
  ("出力にだけ出てくる「ある」の変数は、出力の導出の型で決まる", "pred :: D : ev[succ[N]] -> M : nat, od[M]
pred[evS[D], M, D]
half :: D : le[succ[M], N] -> K : nat, le[M, K]
half[leS[D], K, D]")]

def bad : List (String × String × String) := [
  ("union の片側を選ぶ注釈に値の型は書けない", "p :: N : nat | ev[zero] -> nat
p[(X : nat), X]
p[(X : ev[zero]), zero]", "判断の型だけに書けます"),
  ("出力にだけ出てくる変数でも、導出の型と違う値は断る", "p :: D : le[succ[M], N] -> K : nat, le[M, K]
p[leS[D], zero, D]", "型に合いません"),
  ("規則の前提の値の型を満たさない", "type isEv[nat]

X : evenV
---------------- byV
isEv[X]

r :: N : nat -> isEv[N]
r[N, byV]", "出力 byV が型に合いません"),
  ("どの N でもは言えない述語を渡す", "app :: F : (N : nat -> plus[N, zero, N]), X : nat -> plus[X, zero, X]
app[F, X, D] :- call[F, X, D]
qq :: N : nat -> plus[zero, zero, zero]
qq[N, plusZ]
p :: N : nat -> plus[N, zero, N]
p[N, D] :- app[qq, N, D]", "型に合いません"),
  ("自分を述語の引数に渡す", "app :: F : (A -> B), X : A -> B
app[F, X, Y] :- call[F, X, Y]
p :: N : nat -> nat
p[N, M] :- app[p, N, M]", "停止が確かめられません"),
  ("述語の型の入力がある述語の網羅性", "m :: F : (A -> B), L : list[A] -> list[B]
m[F, nil, nil]", "合う節がありません"),
  ("受け取った述語を、型の狭い述語に渡す", "m :: F : (A -> B), L : list[A] -> list[B]
m[F, nil, nil]
m[F, cons[X, L], cons[Y, R]] :- call[F, X, Y], m[F, L, R]
tw :: F : (A -> A), L : list[A] -> list[A]
tw[F, L, R] :- m[F, L, L1], m[F, L1, R]
bad :: F : (A -> B), L : list[A] -> list[B]
bad[F, L, R] :- tw[F, L, R]", "求める型: (?A -> ?A)"),
  ("先に渡した述語の型が合わない", "m :: F : (A -> B), L : list[A] -> list[B]
m[F, nil, nil]
m[F, cons[X, L], cons[Y, R]] :- call[F, X, Y], m[F, L, R]
two :: M : nat, N : nat -> nat
two[M, N, M]
bad :: L : list[list[nat]] -> list[list[nat]]
bad[L, R] :- m[m[two], L, R]", "m に先に渡した入力 two が型に合いません"),
  ("出力の型を広げた述語を渡す", "pos ::= succ[nat]
app :: F : (nat -> pos), X : nat -> pos
app[F, X, Y] :- call[F, X, Y]
id :: N : nat -> nat
id[N, N]
p :: N : nat -> pos
p[N, M] :- app[id, N, M]", "app の入力 id が型に合いません"),
  ("受け取った述語を、出力の狭い型として渡す", "pos ::= succ[nat]
app :: F : (nat -> pos), X : nat -> pos
app[F, X, Y] :- call[F, X, Y]
p :: F : (nat -> nat), N : nat -> pos
p[F, N, M] :- app[F, N, M]", "app の入力 F が型に合いません"),
  ("述語を受け取る述語に、型の合わない述語を渡す", "m :: F : (A -> B), L : list[A] -> list[B]
m[F, nil, nil]
m[F, cons[X, L], cons[Y, R]] :- call[F, X, Y], m[F, L, R]
two :: M : nat, N : nat -> nat
two[M, N, M]
bad :: G : ((nat -> nat), list[nat] -> list[nat]), L : list[nat] -> list[nat]
bad[G, L, R] :- call[G, two, L, R]", "call の入力 two が型に合いません"),
  ("述語を受け取らない述語を、述語を受け取る述語として渡す", "app :: G : ((A -> B), list[A] -> list[B]), F : (A -> B), L : list[A] -> list[B]
app[G, F, L, R] :- call[G, F, L, R]
rev :: L : list[nat] -> list[nat]
rev[L, L]
s :: N : nat -> nat
s[N, succ[N]]
p :: L : list[nat] -> list[nat]
p[L, R] :- app[rev, s, L, R]", "app の入力 rev が型に合いません"),
  ("3 段の述語の型", "h :: H : (((A -> B), list[A] -> list[B]), (A -> B), list[A] -> list[B]), L : list[nat] -> list[nat]
h[H, L, L]", "2 段までです"),
  ("中の述語の型に名前", "app :: G : ((N : nat -> nat), nat -> nat), X : nat -> nat
app[G, X, X]", "名前を付けられません"),
  ("値の型と判断の型で同じ名前", "ev ::= zero | succ[succ[ev]]", "ev はもう型として定義されています"),
  ("述語でない変数を call する", "p :: N : nat -> nat
p[N, M] :- call[N, M]", "述語の型ではありません"),
  ("型の合わない述語を渡す", "app :: F : (A -> B), X : A -> B
app[F, X, Y] :- call[F, X, Y]
two :: M : nat, N : nat -> nat
two[M, N, M]
p :: N : nat -> nat
p[N, M] :- app[two, N, M]", "渡した述語: two :: M : nat, N : nat -> nat"),
  ("述語の型の表示", "app :: F : (A -> B), X : A -> B
app[F, X, Y] :- call[F, X, Y]
two :: M : nat, N : nat -> nat
two[M, N, M]
p :: N : nat -> nat
p[N, M] :- app[two, N, M]", "求める型: (nat -> ?A)"),
  ("引数の数で分けた名前の表示", "m :: F : (A -> B), L : list[A] -> list[B]
m[F, nil, nil]
m[F, cons[X, L], cons[Y, R]] :- call[F, X, Y], m[F, L, R]
m :: F : (A, B -> C), L : list[A], K : list[B] -> list[C]
m[F, nil, nil, nil]", "m（引数 4 個）: 入力"),
  ("取り込むファイルがない", "#import nothere", "nothere.mf が見つかりません"),
  ("相互再帰で小さくならない", "p :: N : nat -> plus[N, zero, N]
p[N, D] :- r[N, D]
r :: N : nat -> plus[N, zero, N]
r[N, D] :- p[N, D]", "呼び合う述語"),
  ("偽の結論", "p :: N : nat -> plus[N, zero, succ[N]]
p[zero, plusZ]
p[succ[M], plusS[D]] :- p[M, D]", "型に合いません"),
  ("節が足りない", "p :: N : nat -> plus[N, zero, N]
p[zero, plusZ]", "合う節がありません"),
  ("止まらない", "p :: N : nat -> nat
p[N, M] :- p[N, M]", "小さくなる入力"),
  ("空でない型から偽", "p :: eq[zero, zero] -> bot", "合う節がありません"),
  ("すべてが偶数", "p :: N : nat -> ev[N]
p[zero, evZ]
p[succ[M], evS[D]] :- p[M, D]", "型に合いません"),
  ("値の決まらない出力", "p :: N : nat -> M : nat
p[N, M]", "値の決まっていない"),
  ("Σ の証人を偽る", "p :: M : nat -> R : nat, plus[M, zero, R]
p[M, zero, D] :- q[M, D]", "型に合いません"),
  ("索引を勝手に決める", "p :: N : nat, M : nat -> eq[N, M]
p[N, M, refl]", "型に合いません"),
  ("存在の中身は固定", "r :: M : nat -> R : nat, plus[M, zero, R]
r[zero, zero, plusZ]
r[succ[M], succ[R], plusS[D]] :- r[M, R, D]
p :: M : nat -> eq[M, zero]
p[M, refl] :- r[M, R, D]", "型に合いません"),
  ("暗黙の引数を偽る", "p :: N : nat -> plus[zero, N, N]
p[N, plusZ[zero]]", "型に合いません"),
  ("型の変数は固定", "p :: L : list[T] -> list[nat]
p[L, L]", "型に合いません"),
  ("型の変数で場合分け", "p :: L : list[T] -> nat
p[cons[zero, L], zero]
p[nil, zero]", "型に合いません"),
  ("出力に形", "p :: N : nat -> plus[N, zero, N]
p[N, plusS[D]] :- q[N, plusS[D]]", "変数にします"),
  ("型のない述語", "p :: N : nat -> nat
p[N, M] :- s[N, M]", "型のない述語"),
  ("union の片方を忘れる", "p :: D : ev[N] | od[N] -> nat
p[evZ, zero]
p[evS[D], zero]", "odS"),
  ("union を片方と取り違える", "p :: D : le[M, N] | le[N, M] -> le[M, N]
p[D, D]", "型に合いません"),
  ("索引の違う union の片方だけ正しい", "p :: D : le[M, N] | le[N, M] -> le[succ[M], succ[N]]
p[leZ, leS[leZ]]
p[leS[E], leS[leS[E]]]", "型に合いません"),
  ("部分型の向き", "p :: N : nat -> evenV
p[N, N]", "型に合いません"),
  ("値の union の取り違え", "p :: N : evenV | oddV -> evenV
p[N, N]", "型に合いません"),
  ("細分の取り違え", "r :: N : evenV -> ev[N]
r[zero, evZ]
r[succ[succ[N]], evS[odS[D]]] :- r[N, D]
p :: N : oddV -> ev[N]
p[N, D] :- r[N, D]", "型に合いません")]

def main : IO UInt32 := do
  let files := [("udep", ← IO.FS.readFile "lib/udep.mf")]
  let mut fails := 0
  let mut semInputs := 0
  let mut certOk := 0
  let mut realN := 0
  let mut certNg : List String := []
  let mut queriesOk := 0
  let mut sameOk := 0
  let mut recheck : List Sem.Verdict := []
  let mut forged := 0
  for (name, body) in good do
    match run files body with
    | .ok r =>
      unless r.errors.isEmpty do
        fails := fails + 1; IO.println s!"✗ {name}: 通るはずが {r.errors}"
      if let .ok src := UDep.parseSource (header ++ body) files then
        let P := src.rules ++ r.program
        let (gs, ng) := Sem.genProg src.env P
        if ng.isEmpty && Sem.progB src.env P {} gs then certOk := certOk + src.env.sigs.length
        else certNg := certNg ++ [s!"{name} {ng}"]
    | .error e => fails := fails + 1; IO.println s!"✗ {name}: 読めない {e}"
  for (name, body, word) in bad do
    match run files body with
    | .ok r =>
      unless r.errors.any (fun e => (e.splitOn word).length > 1) do
        fails := fails + 1; IO.println s!"✗ {name}: 「{word}」のエラーが出ない {r.errors}"
    | .error e =>
      -- 読み込みで断るのも、言葉が合えばよい
      unless (s!"{e}".splitOn word).length > 1 do fails := fails + 1; IO.println s!"✗ {name}: 読めない {e}"
  -- 数: `3` は `s[s[s[z]]]` の略記。答えも数で出す。型の定義に数があれば、数は構成子の名前
  let answers (body : String) : List String :=
    match UDep.parseSource ("#use udep\n" ++ body) files with
    | .error e => [toString e]
    | .ok src =>
      let r := checkAll src
      r.errors ++ src.queries.flatMap fun q => match elabQuery src.env q with
        | .error e => [toString e]
        | .ok q' => (PrologMercury.runBest (src.rules ++ r.program) q').answers.flatMap
            fun (_, vals) => vals.map fun v => show' src.ops (src.showNums (hide src.env v))
  let half := "nat ::= z | s[nat]\ntype half[nat, nat]\n\n------ h0\nhalf[0, 0]\n\nhalf[N, M]\n------ hS\nhalf[s[s[N]], s[M]]\n\n"
  for (name, body, want) in [
      ("数で書いて数で出す", half ++ "?- half[6, N, _]", ["3"]),
      ("数がなければ、そのまま出す", "nat ::= z | s[nat]\ntype p[nat, nat]\n\n------ pI\np[N, N]\n\n?- p[s[z], N, _]", ["s[z]"]),
      ("数が構成子の名前", "nat ::= z | s[nat]\nbit ::= 0 | 1\ntype flip[bit, bit]\n\n------ f0\nflip[0, 1]\n\n?- flip[0, B, _]", ["1"])] do
    let got := (answers body).take 1
    unless got == want do fails := fails + 1; IO.println s!"✗ {name}: {got}"
  -- 例のファイルは全部通る
  for path in ["examples/nat.mf", "examples/arith.mf", "examples/logic.mf", "examples/list.mf", "examples/union.mf", "examples/mutual.mf", "examples/maplist.mf", "examples/forall.mf", "examples/normal.mf", "examples/safety.mf", "examples/kay.mf", "examples/calc.mf", "examples/fib.mf", "examples/copl/nat.mf", "examples/copl/compare.mf", "examples/copl/natexp.mf", "examples/copl/ml1.mf", "examples/copl/ml2.mf", "examples/copl/ml3.mf", "examples/copl/ml4.mf", "examples/copl/ml5.mf", "examples/copl/contml1.mf", "examples/copl/lazyml3.mf", "examples/copl/typingml4.mf", "examples/copl/polytypingml4.mf", "examples/copl/ml4safety.mf", "examples/copl/contequiv.mf", "examples/copl/ml4det.mf"] ++ ["examples/copl/infix/compare.mf", "examples/copl/infix/contequiv.mf", "examples/copl/infix/contml1.mf", "examples/copl/infix/lazyml3.mf", "examples/copl/infix/ml1.mf", "examples/copl/infix/ml2.mf", "examples/copl/infix/ml3.mf", "examples/copl/infix/ml4.mf", "examples/copl/infix/ml4det.mf", "examples/copl/infix/ml4safety.mf", "examples/copl/infix/ml5.mf", "examples/copl/infix/nat.mf", "examples/copl/infix/natexp.mf", "examples/copl/infix/polytypingml4.mf", "examples/copl/infix/typingml4.mf"] do
    let text ← IO.FS.readFile path
    let files := files ++ (← UDep.collectFiles ((System.FilePath.mk path).parent.getD ".") ["lib", "../lean-mixfix/lib"] text)
    match UDep.parseSource text files with
    | .ok src =>
      let r := checkAll src
      unless r.errors.isEmpty do fails := fails + 1; IO.println s!"✗ {path}: {r.errors}"
      unless Sem.wfB src.env do fails := fails + 1; IO.println s!"✗ {path}: 環境が WF、WFK を満たさない"
      unless Sem.rulesB src.env do fails := fails + 1; IO.println s!"✗ {path}: 規則の前提に判断でないものがある"
      -- 答えの再検査: 既定の実行系の答えはどれも通り、導出の根の規則を取り替えた偽の答えは通らない
      for q in src.queries do
        if let .ok q' := elabQuery src.env q then
          for (_, vals) in (PrologMercury.runBest (src.rules ++ r.program) q').answers do
            for (c, v) in Sem.checkAnswer src.env q' vals do
              recheck := v :: recheck
              if v == .bad then
                fails := fails + 1; IO.println s!"✗ {path}: 再検査を通らない答え {(show' src.ops (hide src.env c.term)).take 120}"
              if let (true, .ok, .node sp l as) := (c.judg, v, c.term) then
                for k in src.env.ktors do
                  if Mixfix.Label.sym k.name != l && k.nimpl + k.args.length == as.length then
                    forged := forged + 1
                    if ({ c with term := .node sp (.sym k.name) as }).verdict src.env == .ok then
                      fails := fails + 1; IO.println s!"✗ {path}: 偽の導出 {k.name} が再検査を通る"
      -- CoPL の例の問い合わせは、期待する値を入れてあるので、どれも答えが 1 つ以上ある
      if path.startsWith "examples/copl/" then
        for q in src.queries do
          match elabQuery src.env q with
          | .error e => fails := fails + 1; IO.println s!"✗ {path}: 問い合わせ {e}"
          | .ok q' =>
            let res := PrologFast.runQuery (src.rules ++ r.program) q' (limit := 1)
            unless res.events.any (fun | .answer .. => true | _ => false) do
              fails := fails + 1
              IO.println s!"✗ {path}: 答えのない問い合わせ {(show' src.ops q.goal q.names).take 120}"
            queriesOk := queriesOk + 1
            -- 素直な実行系（lean-prolog）と同じ答えか。素直な版は深い項で 1 歩が重い（歩数 2000 で 58 秒、2GB）ので、歩数を 300 に絞り、打ち切ったら比べない
            let slow := runQuery (src.rules ++ r.program) q' (limit := 1) (fuel := 300)
            if !slow.truncated then
              if PrologFast.sameAnswers slow.answers res.answers then sameOk := sameOk + 1
              else
                fails := fails + 1
                IO.println s!"✗ {path}: 素直な実行系と答えが違う {(show' src.ops q.goal q.names).take 120}"
      -- 物差し: 証明できた述語を、並べた入力で実行して、出力が型に入るかを見る
      let ho := usesHO src.env src.clauses
      for p in src.env.sigs.filter (!ho.contains ·.name) do
        let (n, bad) := Sem.testValid src.env (src.rules ++ r.program) src.ops p
        semInputs := semInputs + n
        for b in bad do fails := fails + 1; IO.println s!"✗ 物差し {path}: {b}"
      -- `F ⊩ φ` から `φ` を読める（`holds_of_real` の条件）
      for q in src.env.sigs do
        for (b, pt) in (Sem.formOf q).reals do
          unless Sem.realReadyB b pt do
            fails := fails + 1; IO.println s!"✗ {path} {q.name}: ⊩ の条件を満たさない"
          realN := realN + 1
      -- 証明書: 作って核で確かめる
      let P := src.rules ++ r.program
      let (gs, ng) := Sem.genProg src.env P
      if ng.isEmpty && Sem.progB src.env P {} gs then certOk := certOk + src.env.sigs.length
      else certNg := certNg ++ [s!"{path} {ng}"]
    | .error e => fails := fails + 1; IO.println s!"✗ {path}: {e}"
  -- 述語の型を論理式として読む（Curry–Howard。`holds_of_progB` で真と示した）
  let formulas := [("union.mf", "leTotal", "∀ M N. (M ∈ nat ∧ N ∈ nat) → le[M, N] ∨ le[N, M]"),
    ("union.mf", "doubleEven", "nat → ∃ M. M ∈ nat ∧ even[M]"),
    ("forall.mf", "allParity",
      "∀ F L. (F ⊩ (∀ N. N ∈ nat → parity[N]) ∧ L ∈ list[nat]) → allP[L]"),
    ("maplist.mf", "mapTwice", "∀ F A. (F ⊩ (A → A) ∧ list[A]) → list[A]")]
  for (file, n, want) in formulas do
    match UDep.parseSource (← IO.FS.readFile s!"examples/{file}") files with
    | .ok src =>
      match src.env.sigs.find? (·.name == n) with
      | some q =>
        let got := (Sem.formOf q).show src.ops q.names (showTy src.ops q.names)
        unless Sem.logSigB q && got == want do fails := fails + 1; IO.println s!"✗ 論理式 {n}: {got}"
      | none => fails := fails + 1; IO.println s!"✗ 論理式 {n} がない"
    | .error e => fails := fails + 1; IO.println s!"✗ {e}"
  -- 物差しが反例を見つけること（検査器を通さずに、偽の述語を調べる）
  let wrong := "p :: N : nat -> ev[N]
p[N, evZ]"
  match UDep.parseSource (header ++ wrong) files with
  | .ok src =>
    let some p := src.env.sigs.find? (·.name == "p") | IO.println "✗ 物差しの例が読めない"
    let elabd := src.clauses.filterMap fun c =>
      if symName c.head == some "p" then (checkClause src.env src.ops 99 c).toOption else none
    let raw : Prolog.Program := src.clauses.map fun c =>
      { name := "", head := c.head, body := c.body, nvars := c.names.length }
    let prog := src.rules ++ (if elabd.isEmpty then raw else elabd.flatten)
    let (_, bad) := Sem.testValid src.env prog src.ops p
    if bad.isEmpty then fails := fails + 1; IO.println "✗ 物差しが偽の述語の反例を見つけない"
  | .error e => IO.println s!"✗ {e}"
  -- 証明書が作れない時の理由（検査器の後で節を 1 つ落として、作成器に渡す）
  match run files "" , UDep.parseSource header files with
  | .ok r, .ok src =>
    let P := src.rules ++ r.program.filter fun c => match c.head with
      | .node _ (.sym "q") as => !(as.head?.any fun t => symName t == some "zero")
      | _ => true
    let (_, bad, _, why) := Sem.genProgInfo src.env P
    let ws := (why.lookup "q").getD []
    unless bad.contains "q" && ws.any (fun w => (w.splitOn "行き詰まった入力の形: N = zero").length > 1) do
      fails := fails + 1; IO.println s!"✗ 証明書が作れない理由: {bad} {why}"
  | _, _ => fails := fails + 1; IO.println "✗ 証明書が作れない理由の例が読めない"
  IO.println s!"核が確かめた述語: {certOk} 個"
  IO.println s!"⊩ の条件を確かめた箇所: {realN} 個"
  for n in certNg do fails := fails + 1; IO.println s!"✗ 証明書が作れない: {n}"
  IO.println s!"物差しで確かめた入力: {semInputs} 個"
  IO.println s!"答えを確かめた問い合わせ（CoPL）: {queriesOk} 個（素直な実行系と同じ答えを確かめた: {sameOk} 個）"
  let nv (v : Sem.Verdict) := (recheck.filter (· == v)).length
  IO.println s!"再検査した答え: {nv .ok} 個（変数が残る {nv .hole} 個、大きい {nv .big} 個、断った偽の導出 {forged} 個）"
  IO.println s!"{good.length + bad.length + 8} 件中 {fails} 件失敗"
  return if fails == 0 then 0 else 1
