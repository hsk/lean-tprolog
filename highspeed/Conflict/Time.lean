import Conflict.Fix

/-!
# 元の版と変えた版の比べ

問い合わせごとに、答えが同じかを解釈系（lean-prolog-fast）で確かめ、C の版で 1 つ目の答えまでの時間を測る。
2 つの版を交互に測った中央値。
-/
namespace Conflict
open PrologMercury
open Prolog (Term Clause Program)

/-- 問い合わせごとの実行ファイル（使った C の作り方の名前も）。 -/
def binary (src : Prolog.Source) (q : Prolog.Query) : IO (Option (String × System.FilePath)) := do
  let (P, cs) := compileQueries src.program [(q.names.length, q.goal, dropOf q)]
  if let some (.ok c) := cs.head? then
    if let some b ← Native.binaryFor (C.program P [(0, c)] none) then return some ("Mercury 方式", b)
  if let some (c, _, _) := Var.program src.program [(0, q.names.length, q.goal)] then
    if let some b ← Native.binaryFor c then return some ("論理変数あり", b)
  return none

/-- 1 つ目の答えまでの時間（ns）。 -/
def bench (b : System.FilePath) (reps : Nat) : IO Float := do
  let r ← IO.Process.output { cmd := b.toString, args := #["bench", toString reps, "1"] }
  let ws := ((r.stdout.splitOn "\n").headD "").splitOn " "
  return (((ws[1]?.getD "").toNat?).getD 0).toFloat

def median (xs : List Float) : Float := (xs.mergeSort (· ≤ ·))[xs.length / 2]!

def showUs (x : Float) : String :=
  let n := (x / 10).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100} μs"

def ratio (a b : Float) : String :=
  let n := (a / b * 100).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- 答えの比べ: 1 つ目が同じか、全部が同じか。答えは 1000 個まで。 -/
def sameAnswers (a b : Prolog.Source) (q r : Prolog.Query) : Bool × Bool × Nat × Nat :=
  let ans (s : Prolog.Source) (q : Prolog.Query) := (PrologFast.runQuery s.program q 1000 100000000).answers
  let x := ans a q
  let y := ans b r
  (PrologFast.sameAnswers (x.take 1) (y.take 1), x.length == y.length && PrologFast.sameAnswers x y, x.length, y.length)

/-- 比べて表示する。1 つ目の答えが違えば偽。 -/
def compare (a b : Prolog.Source) : IO Bool := do
  let mut good := true
  if a.queries.length != b.queries.length then IO.println "問い合わせの数が違う"; return false
  for (q, r) in a.queries.zip b.queries do
    IO.println s!"?- {Prolog.show' a.ops q.goal q.names}"
    let (one, all, m, n) := sameAnswers a b q r
    if !one then good := false
    IO.println s!"  答え: {if all then s!"全部同じ（{m} 個）" else if one then s!"1 つ目は同じ、全部では {m} 個 → {n} 個" else "✗ 1 つ目の答えが違う"}"
    let ta ← IO.asTask (prio := .dedicated) (binary a q)
    let tb ← IO.asTask (prio := .dedicated) (binary b r)
    match ← IO.ofExcept (← IO.wait ta), ← IO.ofExcept (← IO.wait tb) with
    | some (ka, x), some (kb, y) =>
      -- 1 回の測定が 0.1 秒くらいになる回数
      let t0 ← bench x 20
      let reps := max 20 (min 200000 (1.0e8 / (max t0 100)).toUInt64.toNat)
      let mut xs := []
      let mut ys := []
      for _ in [0:7] do
        xs := (← bench x reps) :: xs
        ys := (← bench y reps) :: ys
      let (p, q) := (median xs, median ys)
      IO.println s!"  時間: {showUs p}（{ka}） → {showUs q}（{kb}）  {ratio p q} 倍速い"
    | _, _ => IO.println "  時間: C にできない"
  return good

end Conflict
