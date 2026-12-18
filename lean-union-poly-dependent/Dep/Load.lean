import Dep.Compile
import Dep.Measure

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
  /-- `logic p` と書いた述語。論理としてだけ使い、実行しない。 -/
  logic : List String := []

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
  let logic := trees.filterMap fun
    | .node _ (.mix "logic_") [.node _ (.sym p) []] => some p
    | _ => none
  let isLogicItem : Tree → Bool
    | .node _ (.mix "logic_") _ => true
    | _ => false
  let poly ← Poly.readItems ops (trees.filter fun t => !isProofItem t && !isLogicItem t)
  let mut decls : List Decl := []
  for t in trees do
    if let .node sp (.mix "theorem_shows_") [head, stmt] := t then
      decls := decls ++ [{ thm := ← thmOf poly sp head stmt }]
  for t in trees do
    if let .node sp (.mix "proof_by_") [.node _ (.sym name) args, pf] := t then
      let some i := decls.findIdx? (·.thm.name == name)
        | throw ⟨sp.start, s!"定理 '{name}' の宣言がありません"⟩
      decls := decls.modify i fun d => { d with clauses := d.clauses ++ [(args, pf)] }
  return { poly, decls, logic }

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

/-! ## 論理としてだけ使う述語 -/

def predName : Term → Option String
  | .node _ (.sym n) _ => some n
  | _ => none

def usesLogic (logic : List String) (goals : List Term) : Bool :=
  goals.any fun u => (predName u).any logic.contains

/-- 論理としてだけ使う述語の節。モードは調べず、引数の形が型に合うかだけを調べる。
頭の型変数はそのまま、前提の型変数は当てはめる型を推測する。 -/
def checkLogicClause (g : Grammar) (sigs : List Sig) (c : Clause) : Except Poly.Err Unit := do
  let typed (u : Term) : Except Poly.Err (List (Pat × Term)) :=
    match u with
    | .node _ l as =>
      match Poly.findSig sigs l as.length with
      | none => throw { msg := "型の宣言がない述語です", term := u }
      | some s => pure (Poly.pick s.args true as ++ Poly.pick s.args false as)
    | .var _ => throw { msg := "ゴールに変数は書けません", term := u }
  let mut Γ ← Poly.bindAll g [] (← typed c.head)
  for u in c.body do
    let args ← typed u
    let σ := (args.foldl (fun σ p => Poly.infer g Γ σ p.1 p.2) ([] : Poly.Inst)).fn
    Γ ← Poly.bindAll g Γ (args.map fun p => (Poly.tsub σ p.1, p.2))
  -- 同じ変数に付いた型は、どれも成り立つ型。一方が他方の部分型でなければ、値がない型の組とみなして断る
  for p in Γ do
    for q in Γ do
      if p.1 == q.1 && !Poly.subtype g p.2 q.2 && !Poly.subtype g q.2 p.2 then
        throw { msg := "同じ変数に、どちらにも入らない型が付いています", term := .var p.1,
                expected := some q.2, actual := some p.2 }

/-- 規則と問い合わせの型エラー。 -/
def typeErrors (src : Source) : List String :=
  let p := src.poly
  let isLogic (c : Clause) := (predName c.head).any src.logic.contains
  let pairs := p.program.zip p.names
  let moded := pairs.filter fun x => !isLogic x.1
  let queries := p.queries.filter fun q => !usesLogic src.logic [q.goal]
  let base := Poly.typeErrors
    { p with program := moded.map (·.1), names := moded.map (·.2), queries := queries,
             totals := [] }
  let logical := (pairs.filter fun x => isLogic x.1).filterMap fun (c, names) =>
    match checkLogicClause p.grammar p.sigs c with
    | .ok () => none
    | .error e => some s!"{Poly.clauseLabel c}: {Poly.showErr p.ops names e}"
  let mixed := (moded.filter fun x => usesLogic src.logic x.1.body).map fun x =>
    s!"{Poly.clauseLabel x.1}: logic の述語を呼ぶ述語も、logic にします"
  let asked := (p.queries.filter fun q => usesLogic src.logic [q.goal]).map fun _ =>
    "問い合わせ: logic の述語は実行できません"
  base ++ Poly.coverErrors p ++ logical ++ mixed ++ asked

/-! ## 定理の組に分ける -/

partial def symbols : Tree → List String
  | .node _ l cs => (match l with | .sym n => [n] | _ => []) ++ cs.flatMap symbols

/-- 呼び合う定理を 1 組にして、呼ばれる組を先に並べる。組は定理の番号の列。 -/
def groups (decls : List Decl) : List (List Nat) :=
  let names := decls.map (·.thm.name)
  let n := decls.length
  let calls := decls.map fun d =>
    let used := d.clauses.flatMap fun c => symbols c.2
    (List.range n).filter fun j => used.contains (names.getD j "")
  -- たどり着ける定理
  let reach := (List.range n).foldl (init := calls) fun r _ =>
    r.map fun xs => (xs ++ xs.flatMap fun j => r.getD j []).eraseDups
  let group (i : Nat) :=
    (List.range n).filter fun j => j == i || ((reach.getD i []).contains j && (reach.getD j []).contains i)
  let all := ((List.range n).map group).eraseDups
  -- 依存の少ない順（たどり着ける定理の集合は、呼ぶ側の方が大きい）
  all.mergeSort fun a b =>
    let size (g : List Nat) := ((g ++ g.flatMap fun i => reach.getD i []).eraseDups).length
    size a ≤ size b

/-- 組の定理を、木に直す。 -/
def compileBlock (src : Poly.Source) (thms : List Thm) :
    List Decl → Except (String × CheckError) (List Thm)
  | [] => .ok []
  | d :: rest =>
    let ctx : Ctx := { g := src.grammar, P := src.program, ruleNames := src.names, ops := src.ops,
                       thms, thm := d.thm }
    match compileThm ctx d.clauses with
    | .error e => .error (d.thm.name, e)
    | .ok body =>
      match compileBlock src thms rest with
      | .error e => .error e
      | .ok ts => .ok ({ d.thm with body } :: ts)

/-- 組を順に、木に直して検査する。 -/
def checkDecls (src : Poly.Source) : List Thm → List (List Decl) → Except (String × CheckError) Unit
  | _, [] => .ok ()
  | earlier, ds :: rest =>
    match compileBlock src (ds.map (·.thm) ++ earlier) ds with
    | .error e => .error e
    | .ok ts =>
      match checkBlock src.grammar src.program earlier ts (findOrder (ts.map (·.width))) with
      | .error e => .error e
      | .ok () => checkDecls src (ts ++ earlier) rest

/-- すべての誤り。空なら、規則に型が付き、定理がすべて証明できた。 -/
def errors (src : Source) : List String :=
  let typed := typeErrors src
  if !typed.isEmpty then typed else
  let gs := groups src.decls
  -- どの定理も、どれかの組に入っている
  if !(List.range src.decls.length).all (fun i => gs.any (·.contains i)) then
    ["定理を組に分けられません"]
  else
    match checkDecls src.poly [] (gs.map fun g => g.filterMap (src.decls[·]?)) with
    | .ok () => []
    | .error (name, e) => [showError src.poly.ops name e]

end Dep
