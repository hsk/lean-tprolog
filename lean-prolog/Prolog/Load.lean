import Prolog.Solve

/-!
# 読み込みとモードの検査

項目の読み方:
- `?- G` は問い合わせ
- `p :: in, out` はモードの宣言
- 規則（横線、`:-`、`where`）は節。ほかの項目は事実
- 大文字で始まる名前は変数
-/
namespace Prolog
open Mixfix

structure Query where
  goal : Term
  /-- 変数の名前。添字が変数の番号。 -/
  names : List String

/-- `true` が入力。 -/
abbrev Modes := List ((Label × Nat) × List Bool)

structure Source where
  program : Program := []
  modes : Modes := []
  queries : List Query := []

def isVarName (s : String) : Bool :=
  match s.toList with
  | c :: _ => c.isUpper || (0x391 ≤ c.toNat && c.toNat ≤ 0x3A9)
  | [] => false

/-- 読んだ木を項にする。`names` は、この項目で出てきた変数の名前。 -/
partial def toTerm (names : List String) : Tree → Term × List String
  | .node sp (.sym s) [] =>
    if isVarName s then
      match names.idxOf? s with
      | some i => (.var i, names)
      | none => (.var names.length, names ++ [s])
    else (.node (some sp) (.sym s) [], names)
  | .node sp l cs =>
    let (ts, names) := cs.foldl (init := (([] : List Term), names)) fun (ts, names) c =>
      let (t, names) := toTerm names c
      (ts ++ [t], names)
    (.node (some sp) l ts, names)

def toTerms (names : List String) (ts : List Tree) : List Term × List String :=
  ts.foldl (init := ([], names)) fun (acc, names) t =>
    let (u, names) := toTerm names t
    (acc ++ [u], names)

def mkClause (name : String) (head : Tree) (body : List Tree) : Except Error Clause := do
  let (h, names) := toTerm [] head
  let (b, names) := toTerms names body
  match h, classify h with
  | .node .., .call => return { name, head := h, body := b, nvars := names.length }
  | _, _ => throw ⟨head.ann.start, s!"節の頭にできません: {head.dump}"⟩

def commas : Tree → List Tree
  | .node _ (.mix "_,_") [a, b] => a :: commas b
  | t => [t]

def addItem (src : Source) : Tree → Except Error Source
  | .node _ (.mix "?-_") [g] => do
    let (goal, names) := toTerm [] g
    return { src with queries := src.queries ++ [⟨goal, names⟩] }
  | .node sp (.mix "_::_") [head, ms] => do
    let modes ← (commas ms).mapM fun
      | .node _ (.sym "in") [] => .ok true
      | .node _ (.sym "out") [] => .ok false
      | t => .error ⟨t.ann.start, "モードは in か out です"⟩
    let key ← match head with
      | .node _ (.sym n) [] => pure (Label.sym n, modes.length)
      | .node _ l cs =>
        if cs.length = modes.length then pure (l, cs.length)
        else throw ⟨sp.start, "引数の数とモードの数が合いません"⟩
    return { src with modes := src.modes ++ [(key, modes)] }
  | .node _ (.rule name) cs => do
    let some head := cs.getLast? | return src
    let c ← mkClause name head cs.dropLast
    return { src with program := src.program ++ [c] }
  | t => do
    let c ← mkClause "" t []
    return { src with program := src.program ++ [c] }

/-! ## モードの検査（正しさは未証明） -/

def covered (bound : List Nat) (t : Term) : Bool := t.vars.all bound.contains

def Modes.find (m : Modes) (l : Label) (n : Nat) : Option (List Bool) :=
  (m.find? fun e => decide (e.1.1 = l) && e.1.2 == n).map (·.2)

def pick (modes : List Bool) (input : Bool) (args : List Term) : List Term :=
  (modes.zip args).filterMap fun (m, a) => if m == input then some a else none

/-- ゴールを左から実行したときに、値が決まる変数を追う。 -/
partial def flow (m : Modes) (bound : List Nat) (g : Term) : Except String (List Nat) := do
  let need (ts : List Term) : Except String Unit :=
    unless ts.all (covered bound) do throw s!"{describe g}値が決まる前の変数を使っています"
  let add (t : Term) := bound ++ t.vars
  match classify g with
  | .truth | .falsity | .cut => return bound
  | .conj a b => flow m (← flow m bound a) b
  | .disj a b =>
    let x ← flow m bound a
    let y ← flow m bound b
    return x.filter y.contains
  | .eq a b =>
    if covered bound a then return add b
    else if covered bound b then return add a
    else need [a, b]; return bound
  | .neq a b | .cmp _ a b => need [a, b]; return bound
  | .is a e => need [e]; return add a
  | .isInt a | .isAtom a => need [a]; return bound
  | .naf a => discard <| flow m bound a; return bound
  | .call =>
    match g with
    | .var _ => throw "ゴールに変数は書けません"
    | .node _ l args =>
      let some modes := m.find l args.length
        | throw s!"{describe g}モードの宣言がない述語を呼んでいます"
      need (pick modes true args)
      return bound ++ (pick modes false args).flatMap Term.vars

def checkClause (m : Modes) (c : Clause) : Except String Unit := do
  let .node _ l args := c.head | return
  let some modes := m.find l args.length | return
  let bound ← c.body.foldlM (flow m) ((pick modes true args).flatMap Term.vars)
  unless (pick modes false args).all (covered bound) do
    throw s!"{describe c.head}出力の値が決まりません"

/-! ## 読み込み -/

/-- `#use` で使うファイルを、`dirs` の順に探して集める。 -/
partial def collectUsed (dirs : List System.FilePath) (found : List (String × String))
    (src : String) : IO (List (String × String)) := do
  let mut found := found
  for name in usedNames src do
    if found.any (·.1 == name) then continue
    for dir in dirs do
      let path := dir / s!"{name}.mf"
      if ← path.pathExists then
        let text ← IO.FS.readFile path
        found ← collectUsed dirs ((name, text) :: found) text
        break
  return found

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (_, trees) ← parseProgram text [] (fun n => List.lookup n files)
  trees.foldlM addItem {}

def load (path : String) : IO Source := do
  let text ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] text
  match parseSource text files with
  | .ok s => return s
  | .error e => throw (IO.userError s!"{path}:{e}")

/-! ## 問い合わせの実行と表示 -/

/-- 表示用の木。`names` にない変数は `G番号`。 -/
partial def toHedge (names : List String) : Term → Hedge Unit
  | .var n => .node () (.sym (names[n]?.getD s!"G{n}")) []
  | .node _ l as => .node () l (as.map (toHedge names))

def show' (ops : Ops) (t : Term) (names : List String := []) : String :=
  match print ops (toHedge names t) with
  | .ok s => s
  | .error _ => (toHedge names t).dump

def runQuery (p : Program) (q : Query) (limit : Nat := 10) (depth : Nat := 20000) : Result :=
  let r := solve p limit depth q.names.length [(0, q.goal)]
  { r with answers := r.answers.take limit }

def answerLines (ops : Ops) (q : Query) (r : Result) : List String :=
  let one (σ : Subst) :=
    if q.names.isEmpty then "はい"
    else ", ".intercalate <| q.names.zipIdx.map fun (n, i) => s!"{n} = {show' ops (σ.apply (.var i))}"
  let answers := r.answers.map one
  let tail :=
    match r.error with
    | some e => [s!"エラー: {e}"]
    | none =>
      (if r.answers.isEmpty && !r.truncated then ["いいえ"] else []) ++
      (if r.truncated then ["（深さの上限で打ち切った枝があります）"] else [])
  answers ++ tail

end Prolog
