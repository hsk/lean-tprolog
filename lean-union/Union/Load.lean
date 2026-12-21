import Union.Check

/-! # 読み込みと、エラーの表示 -/
namespace Union
open Mixfix
open Mixfix.Schema (Grammar Pat)
open Prolog (Term Clause Query)

structure Source where
  grammar : Grammar := []
  sigs : List Sig := []
  program : Prolog.Program := []
  queries : List Query := []
  ops : Ops
  /-- `program` の節ごとの、変数の名前。 -/
  names : List (List String) := []

/-- 節の変数の名前（`Prolog.mkClause` と同じ順に番号が付く）。 -/
def varNames : Tree → List String
  | .node _ (.rule _) cs =>
    match cs.getLast? with
    | some head => (Prolog.toTerms (Prolog.toTerm [] head).2 cs.dropLast).2
    | none => []
  | t => (Prolog.toTerm [] t).2

/-- `nat, nat -> nat` を、入力と出力に分ける。`->` の後はすべて出力。 -/
def splitTypes (types : Tree) : List Pat × List Pat :=
  go (Prolog.commas types)
where
  go : List Tree → List Pat × List Pat
    | [] => ([], [])
    | .node _ (.mix "->_") [b] :: rest => ([], (b :: rest).map Hedge.erase)
    | .node _ (.mix "_->_") [a, b] :: rest => ([a.erase], (b :: rest).map Hedge.erase)
    | t :: rest =>
      let (i, o) := go rest
      (t.erase :: i, o)

def typeName (g : Grammar) (sp : Span) : Pat → Except Error Unit
  | .node _ (.sym n) [] =>
    if (g.lookup n).isSome || n == "int" || n == "atom" then pure ()
    else throw ⟨sp.start, s!"型 '{n}' の定義がありません"⟩
  | _ => pure ()

def sigOf (g : Grammar) (sp : Span) (head types : Tree) : Except Error Sig := do
  let (ins, outs) := splitTypes types
  (ins ++ outs).forM (typeName g sp)
  match head with
  | .node _ (.sym n) [] => return ⟨.sym n, ins, outs⟩
  | .node _ l cs =>
    unless cs.length = ins.length + outs.length do
      throw ⟨sp.start, "引数の数と型の数が合いません"⟩
    return ⟨l, ins, outs⟩

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees) ← (readProgram text [] (fun n => List.lookup n files)).mapError (useHint "union" text)
  let grammar ← Schema.ofItems trees
  let mut sigs : List Sig := []
  let mut src : Prolog.Source := {}
  let mut names : List (List String) := []
  for t in trees do
    match t with
    | .node _ (.mix "_::=_") _ => pure ()
    | .node sp (.mix "_::_") [head, types] => sigs := sigs ++ [← sigOf grammar sp head types]
    | t =>
      let before := src.program.length
      src ← Prolog.addItem src t
      if src.program.length > before then names := names ++ [varNames t]
  return { grammar, sigs, program := src.program, queries := src.queries, ops, names }

/-- 型の表示。 -/
def showType (ops : Ops) (T : Pat) : String :=
  match print ops T with
  | .ok s => pretty s
  | .error _ => T.dump

def showErr (ops : Ops) (names : List String) (e : Err) : String :=
  let term := Prolog.show' ops e.term names
  let pos := match e.term.pos with | some s => s!"{s.start}: " | none => ""
  let expected := match e.expected with
    | some T => s!"\n    期待する型: {showType ops T}"
    | none => ""
  let actual := match e.actual with
    | some T => s!"\n    '{term}' の型: {showType ops T}"
    | none => ""
  s!"{pos}{e.msg}: {term}{expected}{actual}"

/-- 節の名前か行。 -/
def clauseLabel (c : Clause) : String :=
  if !c.name.isEmpty then s!"規則 {c.name}"
  else match c.head.pos with
    | some s => s!"{s.start.line} 行の節"
    | none => "節"

/-- すべての節と問い合わせの型エラー。空なら型が付いた。 -/
def typeErrors (src : Source) : List String :=
  if !declOk src.grammar src.sigs then ["組み込みの述語に型を付けたか、int や atom を定義し直しています"]
  else
    ((src.program.zip src.names).filterMap fun (c, names) =>
      match checkClause src.grammar src.sigs c with
      | .ok () => none
      | .error e => some s!"{clauseLabel c}: {showErr src.ops names e}") ++
    (src.queries.filterMap fun q =>
      match flow src.grammar src.sigs [] q.goal with
      | .ok _ => none
      | .error e => some s!"問い合わせ: {showErr src.ops q.names e}")

end Union
