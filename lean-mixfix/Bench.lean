import Mixfix

/-! 速度の測定: `lake exe bench`。比較の相手は、同じ字句解析を使い、
演算子をコードに直接書いた再帰下降のパーサ。 -/
open Mixfix

namespace Fixed

def binary : String → Option (Nat × Nat × Nat × String)
  -- (優先順位, 左の下限, 右の下限, 見出し)
  | "=" => some (50, 51, 51, "_=_")
  | "+" => some (65, 65, 66, "_+_")
  | "-" => some (65, 65, 66, "_-_")
  | "*" => some (70, 70, 71, "_*_")
  | "/" => some (70, 70, 71, "_/_")
  | _ => none

mutual
partial def expr (min : Nat) : List Token → Option (Tree × List Token)
  | t :: rest =>
    if t.text == "(" then
      match expr 0 rest with
      | some (e, _ :: rest) => loop min e 1025 rest
      | _ => none
    else loop min (.node t.span (.sym t.text) []) 1025 rest
  | [] => none
partial def loop (min : Nat) (left : Tree) (level : Nat) : List Token → Option (Tree × List Token)
  | t :: rest =>
    match binary t.text with
    | some (p, l, r, name) =>
      if p < min || level < l then some (left, t :: rest) else
      match expr r rest with
      | some (e, rest) => loop min (.node ⟨left.ann.start, e.ann.stop⟩ (.mix name) [left, e]) p rest
      | none => none
    | none => some (left, t :: rest)
  | [] => some (left, [])
end

end Fixed

partial def size : Tree → Nat
  | .node _ _ cs => cs.foldl (fun n c => n + size c) 1

/-- `run` を繰り返して、1 回あたりのミリ秒を返す。 -/
def time (run : Unit → Nat) : IO Float := do
  let mut total := 0
  let mut n := 0
  let start ← IO.monoNanosNow
  let mut now := start
  while n < 3 || now - start < 200000000 do
    total := total + (← IO.lazyPure run)
    n := n + 1
    now ← IO.monoNanosNow
  if total == 0 then throw (IO.userError "結果が空です（失敗している）")
  return (now - start).toFloat / n.toFloat / 1000000

def ms (x : Float) : String :=
  let n := (x * 100).toUInt64.toNat
  s!"{n / 100}.{n % 100 / 10}{n % 10}"

def line : String := "a + b * (c - d) / e = f"

def main : IO Unit := do
  let std ← IO.FS.readFile "lib/std.mf"
  let .ok (table, _) := parseProgram std | throw (IO.userError "std.mf が読めません")
  let .ok (tiny, _) := parseProgram
      "#op 50 none _=_\n#op 65 left _+_\n#op 65 left _-_\n#op 70 left _*_\n#op 70 left _/_"
    | throw (IO.userError "宣言が読めません")
  IO.println "1 つの長い式（ミリ秒）。字句解析は別に測る"
  IO.println "語の数\t字句解析\t固定\t表(演算子5)\t表(std)\t表(std、List で探す)"
  for k in [1000, 2000, 4000, 8000, 16000] do
    let src := " + ".intercalate (List.replicate k "a * (b - c)")
    let .ok toks := lex src | throw (IO.userError "字句解析の失敗")
    let eof : Pos := ⟨1, src.length + 1⟩
    let l ← time fun _ => match lex src with | .ok t => t.length | .error _ => 0
    let f ← time fun _ => match Fixed.expr 0 toks with | some (t, []) => size t | _ => 0
    let run (ops : Lookup) : Nat :=
      match expr ops (fuelFor toks) 0 ⟨toks, eof⟩ with | .ok (t, _) => size t | .error _ => 0
    let a ← time fun _ => run tiny.index
    let b ← time fun _ => run table.index
    let c ← time fun _ => run table.lookup
    IO.println s!"{toks.length}\t{ms l}\t\t{ms f}\t{ms a}\t\t{ms b}\t\t{ms c}"
  IO.println "\nたくさんの項目を持つファイル全体（ミリ秒、std の表）"
  IO.println "項目の数\t空行なし\t空行あり"
  for k in [500, 1000, 2000, 4000] do
    let measure (sep : String) : IO Float := do
      let src := sep.intercalate (List.replicate k line)
      time fun _ => match parseProgram src table with | .ok (_, ts) => ts.length | .error _ => 0
    IO.println s!"{k}\t\t{ms (← measure "\n")}\t\t{ms (← measure "\n\n")}"
