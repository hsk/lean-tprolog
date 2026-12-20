import UDep
import PrologFast
open UDep Prolog Mixfix

/-!
# SWI-Prolog との比べ

`lake exe swibench 例.mf 出力.pl`

例のファイルを読み、実行するプログラム（規則の節と補った節）と問い合わせを、標準の Prolog の構文で
`出力.pl` に書き出す。同じ問い合わせを速い実行系（lean-prolog-fast）で実行し、問い合わせごとの時間を出す。
`swipl 出力.pl` は、同じ問い合わせの時間を出す（最初の答えが出るまで。`limit := 1` と同じ）。
-/

/-- Prolog の名前（必要なら引用符で囲む）。 -/
def plAtom (s : String) : String :=
  let plain := (s.front.isLower) && s.toList.all fun c => c.isAlphanum || c == '_'
  if plain || s.toInt?.isSome || s == "[]" || s == "!" then s
  else "'" ++ (s.replace "\\" "\\\\" |>.replace "'" "\\'") ++ "'"

partial def plTerm (v : String) : Term → String
  | .var n => s!"{v}{n}"
  | .node _ (.mix "_,_") [a, b] => s!"({plTerm v a}, {plTerm v b})"
  | .node _ (.mix "_=_") [a, b] => s!"({plTerm v a} = {plTerm v b})"
  | .node _ l [] => plAtom (lname l)
  | .node _ l as => s!"{plAtom (lname l)}({", ".intercalate (as.map (plTerm v))})"
where
  lname : Label → String
    | .sym s => s
    | .mix p => p
    | .rule r => r

def plClause (c : Clause) : String :=
  match c.body with
  | [] => s!"{plTerm "V" c.head}."
  | bs => s!"{plTerm "V" c.head} :- {", ".intercalate (bs.map (plTerm "V"))}."

/-- `f ()` を計算する時間（ナノ秒）。 -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← (pure (f ()) : IO α)
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

def main (args : List String) : IO UInt32 := do
  let [path, out] := args | IO.eprintln "使い方: swibench 例.mf 出力.pl"; return 2
  let text ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] ("#use udep\n" ++ text)
  let src ← match UDep.parseSource text files with
    | .ok s => pure s
    | .error e => IO.eprintln s!"{path}:{e}"; return 1
  let r := checkAll src
  let program := src.rules ++ r.program
  let mut pl := ":- style_check(-discontiguous).\n:- style_check(-singleton).\n"
  for c in program do pl := pl ++ plClause c ++ "\n"
  let mut i := 0
  let mut total := 0
  for q in src.queries do
    match elabQuery src.env q with
    | .error e => IO.eprintln s!"問い合わせ {i}: {e}"
    | .ok q' =>
      pl := pl ++ s!"q({i}) :- {plTerm "Q" q'.goal}.\n"
      let (n, dt) ← timed fun _ => (PrologFast.runQuery program q' (limit := 1)).answers.length
      total := total + dt
      IO.println s!"{i} {dt / 1000} us 答え {n}"
    i := i + 1
  pl := pl ++ s!"
run(I) :- statistics(cputime, T0), (q(I) -> A = 1 ; A = 0), statistics(cputime, T1),
  T is round((T1 - T0) * 1000000), format(\"~w ~w us 答え ~w~n\", [I, T, A]).
main :- forall(between(0, {i - 1}, I), run(I)).
:- initialization(main, main).
"
  IO.FS.writeFile out pl
  IO.println s!"合計 {total / 1000} us"
  return 0
