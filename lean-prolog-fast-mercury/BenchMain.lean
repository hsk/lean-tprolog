import Prolog
import PrologMercury
open Prolog PrologMercury

/-!
# vsbench: ほかの処理系との比べに使う測定（`bench/run.py` が呼ぶ）

`vsbench 例.mf 回数`: 最初の問い合わせについて、すべての答えを探し尽くす 1 回の時間（ns）を 1 行ずつ出す。

- `fast`: lean-prolog-fast（束縛の配列と巻き戻しの解釈系）。整数の計算と `!` を C にする前は、これで実行していた
- `lean`: Lean の中の Mercury 方式（翻訳できる時だけ）
- `binary 種類 パス`: C にした実行ファイル。`パス bench 回数` で測る
-/

@[noinline] def once (f : Unit → Nat) : IO Nat := return f ()

def timeIt (reps : Nat) (f : Unit → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut n := 0
  for _ in [0:reps] do n ← once f
  return ((← IO.monoNanosNow) - t0) / reps |> (·, n)

def main (args : List String) : IO UInt32 := do
  let [path, reps] := args | IO.eprintln "使い方: vsbench 例.mf 回数"; return 2
  let src ← Prolog.load path
  let some q := src.queries.head? | return 1
  let p := src.program
  let (t, n) ← timeIt reps.toNat! fun _ => (PrologFast.runQuery p q 1000000000 1000000000).answers.length
  IO.println s!"fast {t} {n}"
  let code := compileQuery p q.names.length q.goal
  if let .ok (P, c) := code then
    let (t, n) ← timeIt reps.toNat! fun _ => (exec {} P c 1000000000).size
    IO.println s!"lean {t} {n}"
    let (P, cs) := compileQueries p [(q.names.length, q.goal, #[])]
    if let some (.ok c) := cs.head? then
      if let some b ← Native.binaryFor (C.program P [(0, c)] none) then IO.println s!"binary moded {b}"
  else if let some (c, _, _) := Var.program p [(0, q.names.length, q.goal)] then
    if let some b ← Native.binaryFor c then IO.println s!"binary var {b}"
  return 0
