import Dep.Check

/-! # 読み込みと、エラーの表示 -/
namespace Dep
open Mixfix
open Poly (Pat Grammar Sig)
open Prolog (Term Clause Query)

structure Source where
  poly : Poly.Source
  thms : List Thm

private def unchanged (sp : Span) (names : List String) (r : List Term × List String) :
    Except Error (List Term) :=
  if r.2.length = names.length then .ok r.1
  else .error ⟨sp.start, s!"形に出てこない変数があります: {r.2.drop names.length}"⟩

/-- 定理の宣言を読む。 -/
def thmOf (g : Grammar) (sp : Span) (head stmt : Tree) : Except Error Thm := do
  let .node _ (.sym name) params := head | throw ⟨sp.start, "定理の名前がありません"⟩
  let ps ← params.mapM fun
    | .node _ (.mix "_:_") [.node _ (.sym x) [], ty] => do
      unless Prolog.isVarName x do throw ⟨sp.start, s!"引数 '{x}' は大文字で始めます"⟩
      return (x, ← Poly.toType g sp ty.erase)
    | _ => throw ⟨sp.start, "定理の引数は 'X : 型' と書きます"⟩
  let names := ps.map (·.1)
  let goal ← unchanged sp names (Prolog.toTerms names [stmt])
  let some goal := goal.head? | throw ⟨sp.start, "判断がありません"⟩
  return { name, types := ps.map (·.2), goal, cases := [], names }

/-- 証明の項を読む。名前は、定理か、規則の名前。 -/
partial def pfOf (P : Prolog.Program) (thms : List String) (names : List String) :
    Tree → Except Error Pf
  | .node sp (.sym h) args => do
    if thms.contains h then
      return .thm h (← unchanged sp names (Prolog.toTerms names args))
    else match P.findIdx? (·.name == h) with
      | some i => return .rule i (← args.mapM (pfOf P thms names))
      | none => throw ⟨sp.start, s!"'{h}' という名前の規則も定理もありません"⟩
  | t => throw ⟨t.ann.start, "証明の項は、規則か定理の名前を使います"⟩

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees) ← parseProgram text [] (fun n => List.lookup n files)
  let isProofItem : Tree → Bool
    | .node _ (.mix "theorem_shows_") _ | .node _ (.mix "proof_by_") _ => true
    | _ => false
  let poly ← Poly.readItems ops (trees.filter (!isProofItem ·))
  let mut thms : List Thm := []
  for t in trees do
    if let .node sp (.mix "theorem_shows_") [head, stmt] := t then
      thms := thms ++ [← thmOf poly.grammar sp head stmt]
  let thmNames := thms.map (·.name)
  for t in trees do
    if let .node sp (.mix "proof_by_") [.node _ (.sym name) pats, pf] := t then
      let some i := thms.findIdx? (·.name == name)
        | throw ⟨sp.start, s!"定理 '{name}' の宣言がありません"⟩
      let (ps, names) := Prolog.toTerms [] pats
      let c : Case := { pats := ps, proof := ← pfOf poly.program thmNames names pf, names }
      thms := thms.modify i fun th => { th with cases := th.cases ++ [c] }
  return { poly, thms }

/-- 固定した変数を、名前のある変数に戻して表示する。 -/
partial def unrigid (names : List String) : Term → Term
  | .var n => .node none (.sym s!"X{n + 1}") []
  | .node _ (.rule s) [] => .node none (.sym (names[s.length]?.getD "?")) []
  | .node sp l as => .node sp l (as.map (unrigid names))

def showTerm (ops : Ops) (names : List String) (t : Term) : String :=
  Prolog.show' ops (unrigid names t)

/-- 覆えない例の、任意の値の所は `_`。 -/
partial def anyValue : Term → Term
  | .var _ => .node none (.sym "_") []
  | .node sp l as => .node sp l (as.map anyValue)

def showCase (ops : Ops) (name : String) (pats : List Term) (names : List String) : String :=
  let args := pats.map fun p => Prolog.show' ops p names
  if args.isEmpty then name else s!"{name}[{", ".intercalate args}]"

def showError (ops : Ops) (t : Thm) : CheckError → String
  | .decl msg => s!"定理 {t.name}: {msg}"
  | .case c msg => s!"定理 {t.name} の場合 {showCase ops t.name c.pats c.names}: {msg}"
  | .mismatch c want got =>
    s!"定理 {t.name} の場合 {showCase ops t.name c.pats c.names}: 証明の項が合いません\n" ++
    s!"    示すもの:           {showTerm ops c.names want}\n" ++
    s!"    項が示しているもの: {showTerm ops c.names got}"
  | .missing w =>
    s!"定理 {t.name}: 場合が足りません: {showCase ops t.name (w.map anyValue) []}"
  | .termination =>
    s!"定理 {t.name}: 停止することを確かめられません（自分を呼ぶ時に、同じ引数が小さくなる必要があります）"

/-- すべての誤り。空なら、規則に型が付き、定理がすべて証明できた。 -/
def errors (src : Source) : List String :=
  let typed := Poly.typeErrors src.poly
  if !typed.isEmpty then typed else
  match checkAll src.poly.grammar src.poly.program [] src.thms with
  | .ok () => []
  | .error (t, e) => [showError src.poly.ops t e]

end Dep
