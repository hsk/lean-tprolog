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

/-- 定理の宣言を読む。返すのは、定理と、仮定の名前。 -/
def thmOf (src : Poly.Source) (sp : Span) (head stmt : Tree) :
    Except Error (Thm × List String) := do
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
  return ({ name, types, hyps := hypTerms, goal, cases := [], names, exs }, hyps.map (·.1))

/-- 証明の項を読む。名前は、仮定、定理、規則のどれか。 -/
partial def pfOf (P : Prolog.Program) (thms : List Thm) (hyps names : List String) :
    Tree → Except Error Pf
  | .node sp (.sym h) args => do
    if let some i := hyps.idxOf? h then
      unless args.isEmpty do throw ⟨sp.start, s!"仮定 '{h}' に引数は渡せません"⟩
      return .hyp i
    else if let some t := thms.find? (·.name == h) then
      let data := args.take t.types.length
      return .thm h (← unchanged sp names (Prolog.toTerms names data))
        (← (args.drop t.types.length).mapM (pfOf P thms hyps names))
    else match P.findIdx? (·.name == h) with
      | some i => return .rule i (← args.mapM (pfOf P thms hyps names))
      | none => throw ⟨sp.start, s!"'{h}' という名前の仮定も規則も定理もありません"⟩
  | t => throw ⟨t.ann.start, "証明の項は、仮定か規則か定理の名前を使います"⟩

/-- 仮定の形を読む。返すのは、規則の番号（分けないなら `none`）と、使える仮定の名前。 -/
def dpatOf (P : Prolog.Program) : Tree → Except Error (Option Nat × List String)
  | .node sp (.sym h) args => do
    if let some i := P.findIdx? (·.name == h) then
      let ns ← args.mapM fun
        | .node _ (.sym x) [] => do
          unless Prolog.isVarName x do throw ⟨sp.start, s!"前提の名前 '{x}' は大文字で始めます"⟩
          return x
        | _ => throw ⟨sp.start, "仮定の形は '規則[D, E]' のように 1 段だけ書きます"⟩
      let n := (P[i]?.map (·.body.length)).getD 0
      unless ns.length = n do
        throw ⟨sp.start, s!"規則 {h} の前提は {n} 個です（{ns.length} 個書いています）"⟩
      return (some i, ns)
    else
      unless Prolog.isVarName h && args.isEmpty do
        throw ⟨sp.start, s!"'{h}' という名前の規則はありません"⟩
      return (none, [h])
  | t => throw ⟨t.ann.start, "仮定の形は、規則の名前か変数を書きます"⟩

/-- 同じ名前があれば `'` を付けて足す。 -/
def addNames (names : List String) : List String → List String
  | [] => names
  | x :: xs =>
    let rec fresh (x : String) : Nat → String
      | 0 => x
      | k + 1 => if names.contains x then fresh (x ++ "'") k else x
    addNames (names ++ [fresh x (names.length + 1)]) xs

/-- `obtain D[R] from 定理[...] in ...` を順に読んで、最後の項を読む。 -/
partial def bodyOf (P : Prolog.Program) (thms : List Thm) (hyps names : List String) :
    Tree → Except Error (List Call × Pf × List String)
  | .node sp (.mix "obtain_from_in_") [.node _ (.sym d) rs, .node _ (.sym h) args, rest] => do
    let some u := thms.find? (·.name == h)
      | throw ⟨sp.start, s!"'{h}' という名前の定理はありません"⟩
    let rs ← rs.mapM fun
      | .node _ (.sym x) [] => do
        unless Prolog.isVarName x do throw ⟨sp.start, s!"受け取る値の名前 '{x}' は大文字で始めます"⟩
        return x
      | _ => throw ⟨sp.start, "'obtain D[R] from ...' の形で書きます"⟩
    unless rs.length = u.exs.length do
      throw ⟨sp.start, s!"定理 {h} の「ある」値は {u.exs.length} 個です（{rs.length} 個書いています）"⟩
    unless Prolog.isVarName d do throw ⟨sp.start, s!"仮定の名前 '{d}' は大文字で始めます"⟩
    unless decide (names ++ hyps ++ d :: rs).Nodup do
      throw ⟨sp.start, "obtain で受け取る名前は、他と違う名前にします"⟩
    let data ← unchanged sp names (Prolog.toTerms names (args.take u.types.length))
    let subs ← (args.drop u.types.length).mapM (pfOf P thms hyps names)
    let (ls, pf, names') ← bodyOf P thms (hyps ++ [d]) (names ++ rs) rest
    return ({ name := h, args := data, subs } :: ls, pf, names')
  | .node sp (.mix "obtain_from_in_") _ =>
    throw ⟨sp.start, "'obtain D[R] from 定理[...] in ...' の形で書きます"⟩
  | t => do return ([], ← pfOf P thms hyps names t, names)

/-- 証明の節を読む。 -/
def caseOf (src : Poly.Source) (earlier : List Thm) (t : Thm) (sp : Span)
    (args : List Tree) (pf : Tree) : Except Error Case := do
  if t.hyps.isEmpty then
    let (pats, names) := Prolog.toTerms [] args
    let (lets, proof, names) ← bodyOf src.program earlier [] names pf
    return { pats, lets, proof, names }
  else
    let nd := t.types.length
    unless args.length = nd + t.hyps.length do
      throw ⟨sp.start, s!"定理 '{t.name}' の引数は {nd + t.hyps.length} 個です"⟩
    let (pats, patNames) := Prolog.toTerms [] (args.take nd)
    -- 仮定に出てくる値の名前（「ある」変数は含めない）
    let implicit := (t.names.take (t.names.length - t.exs.length)).drop nd
    if let some x := implicit.find? patNames.contains then
      throw ⟨sp.start, s!"'{x}' は、定理の宣言で別の値の名前に使っています"⟩
    let ds ← (args.drop nd).mapM (dpatOf src.program)
    let hypNames := ds.flatMap (·.2)
    unless decide hypNames.Nodup do throw ⟨sp.start, "仮定に同じ名前を 2 回付けています"⟩
    let dpats := ds.map (·.1)
    -- 定理の変数の番号: 値の引数、仮定の値、「ある」変数。その後に、分けた規則の変数が並ぶ
    let base := patNames ++ implicit ++ (t.exs.map fun p => s!"_{(t.names[p.1]?).getD "?"}")
    let names := dpats.foldl (init := base) fun acc d =>
      match d with
      | some r => addNames acc (src.names[r]?.getD [])
      | none => acc
    let (lets, proof, names) ← bodyOf src.program earlier hypNames names pf
    let dshow := ds.map fun
      | (some r, ns) =>
        let n := (src.program[r]?.map (·.name)).getD "?"
        if ns.isEmpty then n else s!"{n}[{", ".intercalate ns}]"
      | (none, ns) => ns.head?.getD "_"
    return { pats, dpats, lets, proof, names, dshow }

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees) ← parseProgram text [] (fun n => List.lookup n files)
  let isProofItem : Tree → Bool
    | .node _ (.mix "theorem_shows_") _ | .node _ (.mix "proof_by_") _ => true
    | _ => false
  let poly ← Poly.readItems ops (trees.filter (!isProofItem ·))
  let mut thms : List Thm := []
  for t in trees do
    if let .node sp (.mix "theorem_shows_") [head, stmt] := t then
      thms := thms ++ [(← thmOf poly sp head stmt).1]
  let all := thms
  for t in trees do
    if let .node sp (.mix "proof_by_") [.node _ (.sym name) args, pf] := t then
      let some i := all.findIdx? (·.name == name)
        | throw ⟨sp.start, s!"定理 '{name}' の宣言がありません"⟩
      let some th := all[i]? | throw ⟨sp.start, "定理がありません"⟩
      let c ← caseOf poly all th sp args pf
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

def showCase (ops : Ops) (name : String) (pats : List Term) (names dshow : List String) : String :=
  let args := pats.map (fun p => Prolog.show' ops p names) ++ dshow
  if args.isEmpty then name else s!"{name}[{", ".intercalate args}]"

def showError (ops : Ops) (t : Thm) : CheckError → String
  | .decl msg => s!"定理 {t.name}: {msg}"
  | .case c msg => s!"定理 {t.name} の場合 {showCase ops t.name c.pats c.names c.dshow}: {msg}"
  | .mismatch c want got =>
    s!"定理 {t.name} の場合 {showCase ops t.name c.pats c.names c.dshow}: 証明の項が合いません\n" ++
    s!"    示すもの:           {showTerm ops c.names want}\n" ++
    s!"    項が示しているもの: {showTerm ops c.names got}"
  | .missing w =>
    s!"定理 {t.name}: 場合が足りません: {showCase ops t.name (w.map anyValue) [] []}"
  | .missingD w =>
    let args := List.replicate t.types.length "_" ++ w
    s!"定理 {t.name}: 場合が足りません: {t.name}[{", ".intercalate args}]"
  | .termination =>
    if t.hyps.isEmpty then
      s!"定理 {t.name}: 停止することを確かめられません（自分を呼ぶ時に、同じ引数が小さくなる必要があります）"
    else
      s!"定理 {t.name}: 停止することを確かめられません（自分を呼ぶ時は、1 番目の仮定の中身を 1 番目の仮定に渡します）"

/-- 定理の言っていること。 -/
def showThm (ops : Ops) (t : Thm) : String :=
  let goal := showTerm ops t.names (t.goal.sub rig)
  let goal := if t.exs.isEmpty then goal
    else s!"ある {", ".intercalate (t.exs.filterMap (t.names[·.1]?))} があって {goal}"
  if t.hyps.isEmpty then goal
  else " と ".intercalate (t.hyps.map fun h => showTerm ops t.names (h.sub rig)) ++ " ならば " ++ goal

/-- すべての誤り。空なら、規則に型が付き、定理がすべて証明できた。 -/
def errors (src : Source) : List String :=
  let typed := Poly.typeErrors src.poly
  if !typed.isEmpty then typed else
  match checkAll src.poly.grammar src.poly.program [] src.thms with
  | .ok () => []
  | .error (t, e) => [showError src.poly.ops t e]

end Dep
