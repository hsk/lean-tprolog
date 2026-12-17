import Prolog

open Prolog Mixfix

def lib : IO (List (String × String)) := do
  return [("prolog", ← IO.FS.readFile "lib/prolog.mf"),
          ("std", ← IO.FS.readFile "../lean-mixfix/lib/std.mf")]

/-- 問い合わせごとの出力の行。 -/
def run (body : String) : IO (Except String (List (List String))) := do
  let files ← lib
  let text := "#use prolog\n" ++ body
  match parseSource text files, parseProgram text [] (fun n => List.lookup n files) with
  | .ok src, .ok (ops, _) =>
    for c in src.program do
      if let .error e := checkClause src.modes c then return .error e
    return .ok (src.queries.map fun q => answerLines ops q (runQuery src.program q))
  | .error e, _ => return .error (toString e)
  | _, .error e => return .error (toString e)

def cases : List (String × String × List (List String)) := [
  ("単一化", "eq[X, X]\n?- eq[f[A, b], f[a, B]]", [["A = a, B = b"]]),
  ("出現検査", "eq[X, X]\n?- eq[Y, f[Y]]", [["いいえ"]]),
  ("後戻り", "p[a]\np[b]\n?- p[X]", [["X = a", "X = b"]]),
  ("カット", "p[a] :- !\np[b]\n?- p[X]\n?- p[b]", [["X = a"], ["はい"]]),
  ("カットは呼び出しの中だけ", "q[a]\nq[b]\nr[X] :- q[X], !\ns[X, Y] :- q[X], r[Y]\n?- s[X, Y]",
    [["X = a, Y = a", "X = b, Y = a"]]),
  ("または", "p[X] :- (X = a | X = b)\n?- p[X]", [["X = a", "X = b"]]),
  ("否定", "p[a]\n?- \\+ p[b]\n?- \\+ p[a]", [["はい"], ["いいえ"]]),
  ("計算", "?- X is 2 + 3 * 4\n?- 7 % 2 =:= 1", [["X = 14"], ["はい"]]),
  ("違う", "?- a != b\n?- a != a", [["はい"], ["いいえ"]]),
  ("横線の節", "p[a]\n\np[X]\n---------- R\nq[X]\n\n?- q[Z]", [["Z = a"]])]

/-- エラーになるはずのもの。出力のどこかに `needle` が出る。 -/
def errors : List (String × String × String) := [
  ("未定義", "?- nope[a]", "定義のない述語"),
  ("計算できない", "?- X is Y + 1", "計算できません"),
  ("打ち切り", "loop :- loop\n?- loop", "打ち切った"),
  ("モード: 出力が決まらない", "p :: in, out\np[X, Y]", "出力の値が決まりません"),
  ("モード: 未束縛", "p :: in\nq :: in\nq[a]\np[X] :- q[Y]", "値が決まる前")]

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def main : IO UInt32 := do
  let mut failures := 0
  for (name, body, expected) in cases do
    let got ← run body
    unless (match got with | .ok g => g == expected | .error _ => false) do
      failures := failures + 1
      IO.println s!"失敗: {name}: {repr got}"
  for (name, body, needle) in errors do
    let got ← run body
    let text := match got with | .ok g => " ".intercalate g.flatten | .error e => e
    unless has text needle do
      failures := failures + 1
      IO.println s!"失敗: {name}: {text}"
  -- 位置の伝播: 節が作った項は、分解した入力の位置をもらう
  let files ← lib
  match parseSource "#use prolog\nwrap[box[X], pair[X, X]]\n?- wrap[box[a], R]" files with
  | .ok src =>
    for q in src.queries do
      let r := runQuery src.program q
      let ok := match r.answers, q.goal with
        | [σ], .node _ _ (input :: _) => (σ.apply (.var 0)).pos == input.pos
        | _, _ => false
      unless ok do failures := failures + 1; IO.println "失敗: 位置の伝播"
  | .error e => failures := failures + 1; IO.println (toString e)
  IO.println s!"{cases.length + errors.length + 1} 件中 {failures} 件が失敗"
  return if failures == 0 then 0 else 1
