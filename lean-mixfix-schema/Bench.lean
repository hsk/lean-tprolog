import MixfixSchema
import MixfixSchema.Up

/-! スキーマの検査の速度: `lake exe bench`。後戻りする `accepts` と、下から計算する `acceptsUp`。 -/
open Mixfix Mixfix.Schema

def leaf (n : String) : Pat := .node () (.sym n) []

/-- `run` を繰り返して、1 回あたりのミリ秒を返す。 -/
def time (run : Unit → Bool) : IO Float := do
  let mut n := 0
  let start ← IO.monoNanosNow
  let mut now := start
  while n < 3 || now - start < 200000000 do
    let _ ← IO.lazyPure run
    n := n + 1
    now ← IO.monoNanosNow
  return (now - start).toFloat / n.toFloat / 1000000

def ms (x : Float) : String :=
  let n := (x * 1000).toUInt64.toNat
  s!"{n / 1000}.{n % 1000 / 100}{n % 100 / 10}{n % 10}"

def main : IO Unit := do
  -- 最悪の場合: 最初の選択肢が深くまで当てはまってから外れる
  let g : Grammar := [("a", [.node () (.mix "f") [leaf "a", leaf "c"], .node () (.mix "f") [leaf "a", leaf "d"], leaf "x"])]
  IO.println "a ::= f[a, c] | f[a, d] | x、木は f[…f[x, d]…, d]（ミリ秒）"
  IO.println "深さ\t後戻り\t下から"
  for d in [10, 14, 18, 20] do
    let t := (List.range d).foldl (fun t _ => .node () (.mix "f") [t, leaf "d"]) (leaf "x")
    let a ← time fun _ => accepts g "a" t
    let b ← time fun _ => acceptsUp g "a" t
    IO.println s!"{d}\t{ms a}\t{ms b}"
  IO.println "\n下からだけ（深さを増やす）"
  for d in [1000, 2000, 4000] do
    let t := (List.range d).foldl (fun t _ => .node () (.mix "f") [t, leaf "d"]) (leaf "x")
    IO.println s!"{d}\t{ms (← time fun _ => acceptsUp g "a" t)}"
  -- ふつうの場合: m ::= int | m + m | m * m に、長い和
  let m : Grammar := [("m", [leaf "int", .node () (.mix "_+_") [leaf "m", leaf "m"],
      .node () (.mix "_*_") [leaf "m", leaf "m"]])]
  IO.println "\nm ::= int | m + m | m * m、1 + 2 * 3 + … の右結合の和（ミリ秒）"
  IO.println "項の数\t後戻り\t下から"
  for k in [1000, 2000, 4000] do
    let t := (List.range k).foldl (fun t _ =>
      .node () (.mix "_+_") [.node () (.mix "_*_") [leaf "2", leaf "3"], t]) (leaf "1")
    let a ← time fun _ => accepts m "m" t
    let b ← time fun _ => acceptsUp m "m" t
    IO.println s!"{k}\t{ms a}\t{ms b}"
