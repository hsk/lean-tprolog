import UDep

open UDep Prolog Mixfix

def header : String := "#use udep
nat ::= zero | succ[nat]
list[T] ::= nil | cons[T, list[T]]
even ::= zero | succ[odd]
odd ::= succ[even]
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
  ("Σ の出力", "p :: M : nat, N : nat -> R : nat, plus[M, N, R]
p[zero, N, N, plusZ]
p[succ[M], N, succ[R], plusS[D]] :- p[M, N, R, D]"),
  ("union の除去", "p :: D : ev[N] | od[N] -> ev[succ[N]] | od[succ[N]]
p[evZ, odS[evZ]]
p[evS[D], odS[evS[D]]]
p[odS[D], evS[odS[D]]]"),
  ("節のない否定", "p :: eq[zero, succ[N]] -> bot"),
  ("od[zero] は空", "p :: od[zero] -> bot"),
  ("索引の単一化", "p :: eq[A, B] -> eq[succ[A], succ[B]]
p[refl, refl]"),
  ("値の部分型", "p :: N : even -> nat
p[N, N]"),
  ("型の引数の共変", "p :: L : list[even] -> list[nat]
p[L, L]"),
  ("値の union", "p :: N : even | odd -> nat
p[N, N]"),
  ("交差型", "p :: N : even & nat -> even
p[N, N]"),
  ("前の定理を使う", "p :: N : nat -> plus[succ[N], zero, succ[N]]
p[N, plusS[D]] :- q[N, D]")]

/-- 断るべき証明と、エラーに含まれる語。 -/
def bad : List (String × String × String) := [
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
  ("union の片方を忘れる", "p :: D : ev[N] | od[N] -> nat
p[evZ, zero]
p[evS[D], zero]", "odS"),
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
  ("部分型の向き", "p :: N : nat -> even
p[N, N]", "型に合いません"),
  ("型の変数は固定", "p :: L : list[T] -> list[nat]
p[L, L]", "型に合いません"),
  ("型の変数で場合分け", "p :: L : list[T] -> nat
p[cons[zero, L], zero]
p[nil, zero]", "型 list"),
  ("出力に形", "p :: N : nat -> plus[N, zero, N]
p[N, plusS[D]] :- q[N, plusS[D]]", "変数にします"),
  ("後の述語", "p :: N : nat -> nat
p[N, M] :- r[N, M]
r :: N : nat -> nat
r[N, N]", "後で型を書いた"),
  ("型のない述語", "p :: N : nat -> nat
p[N, M] :- s[N, M]", "型のない述語")]

def main : IO UInt32 := do
  let files := [("udep", ← IO.FS.readFile "lib/udep.mf")]
  let mut fails := 0
  for (name, body) in good do
    match run files body with
    | .ok r => unless r.errors.isEmpty do
        fails := fails + 1; IO.println s!"✗ {name}: 通るはずが {r.errors}"
    | .error e => fails := fails + 1; IO.println s!"✗ {name}: 読めない {e}"
  for (name, body, word) in bad do
    match run files body with
    | .ok r =>
      unless r.errors.any (fun e => (e.splitOn word).length > 1) do
        fails := fails + 1; IO.println s!"✗ {name}: 「{word}」のエラーが出ない {r.errors}"
    | .error e => fails := fails + 1; IO.println s!"✗ {name}: 読めない {e}"
  -- 例のファイルは全部通る
  for path in ["examples/nat.mf", "examples/arith.mf", "examples/logic.mf", "examples/list.mf"] do
    let text ← IO.FS.readFile path
    match UDep.parseSource text files with
    | .ok src =>
      let r := checkAll src
      unless r.errors.isEmpty do fails := fails + 1; IO.println s!"✗ {path}: {r.errors}"
    | .error e => fails := fails + 1; IO.println s!"✗ {path}: {e}"
  IO.println s!"{good.length + bad.length + 4} 件中 {fails} 件失敗"
  return if fails == 0 then 0 else 1
