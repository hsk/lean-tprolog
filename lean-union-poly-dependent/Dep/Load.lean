import Dep.Compile

/-! # 読み込みと、エラーの表示 -/
namespace Dep
open Mixfix
open Poly (Pat Grammar Sig)
open Prolog (Term Clause Query)

/-- 定理の宣言と、その節。 -/
structure Decl where
  thm : Thm
  clauses : List (List Tree × Tree) := []

structure Source where
  poly : Poly.Source
  decls : List Decl

private def unchanged (sp : Span) (names : List String) (r : List Term × List String) :
    Except Error (List Term) :=
  if r.2.length = names.length then .ok r.1
  else .error ⟨sp.start, s!"形に出てこない変数があります: {r.2.drop names.length}"⟩

/-- 型ではなく、判断の形か（型の名前でなく、述語の名前）。 -/
def isJudgement (src : Poly.Source) (ty : Tree) : Bool :=
  let u := (Prolog.toTerm [] ty).1
  match u with
  | .node _ l as =>
    (match l with | .sym n => (src.grammar.get n).isNone | _ => true) &&
    ((Poly.findSig src.sigs l as.length).isSome || src.program.any (Prolog.sameHead u ·.head))
  | _ => false

/-- `exists R : T in exists S : U in J` を、名前と型と判断に分ける。 -/
partial def stripExists (sp : Span) : Tree → Except Error (List (String × Tree) × Tree)
  | .node _ (.mix "exists_in_") [.node _ (.mix "_:_") [.node _ (.sym x) [], ty], body] => do
    unless Prolog.isVarName x do throw ⟨sp.start, s!"exists の変数 '{x}' は大文字で始めます"⟩
    let (xs, j) ← stripExists sp body
    return ((x, ty) :: xs, j)
  | .node _ (.mix "exists_in_") _ => throw ⟨sp.start, "'exists R : 型 in 判断' と書きます"⟩
  | t => return ([], t)

/-- 定理の宣言を読む。 -/
def thmOf (src : Poly.Source) (sp : Span) (head stmt : Tree) : Except Error Thm := do
  let .node _ (.sym name) params := head | throw ⟨sp.start, "定理の名前がありません"⟩
  let ps ← params.mapM fun
    | .node _ (.mix "_:_") [.node _ (.sym x) [], ty] => do
      unless Prolog.isVarName x do throw ⟨sp.start, s!"引数 '{x}' は大文字で始めます"⟩
      return (x, ty)
    | _ => throw ⟨sp.start, "定理の引数は 'X : 型' か 'D : 判断' と書きます"⟩
  let data := ps.takeWhile fun p => !isJudgement src p.2
  let hyps := ps.drop data.length
  unless hyps.all (fun p => isJudgement src p.2) do
    throw ⟨sp.start, "値の引数は、仮定より前に書きます"⟩
  let types ← data.mapM fun p => Poly.toType src.grammar sp p.2.erase
  -- 仮定に出てくる新しい変数は、「任意の値」
  let (hypTerms, names) := Prolog.toTerms (data.map (·.1)) (hyps.map (·.2))
  let (exPairs, body) ← stripExists sp stmt
  let exNames := exPairs.map (·.1)
  unless decide (names ++ exNames).Nodup do
    throw ⟨sp.start, "exists の変数は、他と違う名前にします"⟩
  let exTypes ← exPairs.mapM fun p => Poly.toType src.grammar sp p.2.erase
  let exs := exTypes.mapIdx fun i T => (names.length + i, T)
  let names := names ++ exNames
  let goal ← unchanged sp names (Prolog.toTerms names [body])
  let some goal := goal.head? | throw ⟨sp.start, "判断がありません"⟩
  return { name, types, hyps := hypTerms, goal, names, exs }

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees) ← parseProgram text [] (fun n => List.lookup n files)
  let isProofItem : Tree → Bool
    | .node _ (.mix "theorem_shows_") _ | .node _ (.mix "proof_by_") _ => true
    | _ => false
  let poly ← Poly.readItems ops (trees.filter (!isProofItem ·))
  let mut decls : List Decl := []
  for t in trees do
    if let .node sp (.mix "theorem_shows_") [head, stmt] := t then
      decls := decls ++ [{ thm := ← thmOf poly sp head stmt }]
  for t in trees do
    if let .node sp (.mix "proof_by_") [.node _ (.sym name) args, pf] := t then
      let some i := decls.findIdx? (·.thm.name == name)
        | throw ⟨sp.start, s!"定理 '{name}' の宣言がありません"⟩
      decls := decls.modify i fun d => { d with clauses := d.clauses ++ [(args, pf)] }
  return { poly, decls }

/-- 固定した変数を、名前のある変数に戻して表示する。 -/
partial def unrigid (names : List String) : Term → Term
  | .var n => .node none (.sym s!"X{n + 1}") []
  | .node _ (.rule s) [] => .node none (.sym (names[s.length]?.getD "?")) []
  | .node sp l as => .node sp l (as.map (unrigid names))

def showTerm (ops : Ops) (names : List String) (t : Term) : String :=
  Prolog.show' ops (unrigid names t)

def showError (ops : Ops) (name : String) (e : CheckError) : String :=
  let head := if e.label.isEmpty then s!"定理 {name}: " else s!"定理 {name} の場合 {e.label}: "
  match e.terms with
  | none => head ++ e.msg
  | some (want, got, names) =>
    head ++ e.msg ++ "\n" ++
    s!"    示すもの:           {showTerm ops names want}\n" ++
    s!"    項が示しているもの: {showTerm ops names got}"

/-- 定理の言っていること。 -/
def showThm (ops : Ops) (t : Thm) : String :=
  let goal := showTerm ops t.names (t.goal.sub rig)
  let goal := if t.exs.isEmpty then goal
    else s!"ある {", ".intercalate (t.exs.filterMap (t.names[·.1]?))} があって {goal}"
  if t.hyps.isEmpty then goal
  else " と ".intercalate (t.hyps.map fun h => showTerm ops t.names (h.sub rig)) ++ " ならば " ++ goal

/-- 定理を順に、木に直して検査する。 -/
def checkDecls (src : Poly.Source) : List Thm → List Decl → Except (String × CheckError) Unit
  | _, [] => .ok ()
  | earlier, d :: rest =>
    let ctx : Ctx := { g := src.grammar, P := src.program, ruleNames := src.names, ops := src.ops,
                       thms := d.thm :: earlier, thm := d.thm }
    match compileThm ctx d.clauses with
    | .error e => .error (d.thm.name, e)
    | .ok body =>
      let t := { d.thm with body }
      match checkThm src.grammar src.program earlier t with
      | .error e => .error (d.thm.name, e)
      | .ok () => checkDecls src (t :: earlier) rest

/-- すべての誤り。空なら、規則に型が付き、定理がすべて証明できた。 -/
def errors (src : Source) : List String :=
  let typed := Poly.typeErrors src.poly
  if !typed.isEmpty then typed else
  match checkDecls src.poly [] src.decls with
  | .ok () => []
  | .error (name, e) => [showError src.poly.ops name e]

end Dep
