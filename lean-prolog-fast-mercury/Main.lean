import Prolog
import PrologMercury
open Prolog (Term Program Query)

/-- 実行の途中でデータベースを書き換えるか、ファイルを使う（問い合わせの順に意味がある）。 -/
partial def updates : Term → Bool
  | .var _ => false
  | .node _ l as => (match l with
    | .sym s => ["assertz", "asserta", "retract", "readFile", "writeFile", "appendFile"].contains s
    | _ => false) || as.any updates

/-- `--native` で、まとめて C にする問い合わせ。`:-` の指示は除く。 -/
def native (p : Program) (qs : Array Query) : IO (Array (Option Prolog.Result)) := do
  if p.any (fun c => c.body.any updates) || qs.any (updates ·.goal) then return #[]
  let idx := (List.range qs.size).filter fun i => !qs[i]!.directive
  let rs ← PrologMercury.Native.solveAll p (idx.map fun i => qs[i]!).toArray
  let mut out := qs.map fun _ => none
  for (i, r) in idx.zip rs.toList do out := out.set! i r
  return out

/-- lean-prolog の `lprolog` と同じ。実行は速いものを選ぶ。`--slow` で素直な版、`--native` で C に翻訳して実行する。 -/
def main (args : List String) : IO UInt32 :=
  Prolog.cli ["--slow", "--native"] (fun opts db q limit tracing files =>
    PrologMercury.runBest db q limit (tracing := tracing) (files := files) (slow := opts.contains "--slow"))
    args fun opts p qs => if opts.contains "--native" && !opts.contains "--slow" && !opts.contains "-t" then native p qs else return #[]
