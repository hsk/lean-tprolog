import UDep.Core

/-! # 読み込み

- `nat ::= zero | succ[nat]` は値の型
- `type plus[nat, nat, nat]` は判断の型（索引は値）
- 横線の規則は、判断の型の構成子。名前が構成子の名前、前提が引数の型
- `p :: X : A, Y : B -> Z : C, D` は述語の型。入力は「すべて」、出力は「ある」
- `:-` の節と事実は、証明（述語の節）
- `?- G` は問い合わせ
-/
namespace UDep
open Mixfix
open Prolog (Term isVarName toTerm toTerms)

/-- 述語の節。変数の名前を覚えておく。 -/
structure PClause where
  head : Term
  body : List Term
  names : List String
  line : Nat

structure Source where
  env : Env := {}
  clauses : List PClause := []
  queries : List Prolog.Query := []
  ops : Ops := []

def commas : Tree → List Tree
  | .node _ (.mix "_,_") [a, b] => a :: commas b
  | t => [t]

def bars : Tree → List Tree
  | .node _ (.mix "_|_") [a, b] => a :: bars b
  | t => [t]

def symName : Term → Option String
  | .node _ (.sym n) _ => some n
  | _ => none

/-- 述語の型の引数の並びを読む。 -/
def readArgs (names : List String) (ts : List Tree) : Except Error (List Arg × List String) :=
  ts.foldlM (init := ([], names)) fun (acc, names) t =>
    match t with
    | .node sp (.mix "_:_") [.node _ (.sym x) [], ty] => do
      unless isVarName x do throw ⟨sp.start, s!"'{x}' は大文字で始めます"⟩
      let (b, names) := toTerm names (.node sp (.sym x) [])
      let (ty, names) := toTerm names ty
      let .var i := b | throw ⟨sp.start, "名前がありません"⟩
      return (acc ++ [{ binder := some i, ty }], names)
    | _ =>
      let (ty, names) := toTerm names t
      return (acc ++ [{ binder := none, ty }], names)

def addItem (src : Source) (t : Tree) : Except Error Source := do
  let env := src.env
  match t with
  | .node sp (.mix "_::=_") [head, rhs] =>
    let .node _ (.sym n) ps := head | throw ⟨sp.start, "型の名前がありません"⟩
    let (pts, names) := toTerms [] ps
    unless pts.all (fun p => match p with | .var _ => true | _ => false) && names.length == ps.length do
      throw ⟨sp.start, "型の引数は、違う名前の変数にします"⟩
    let (alts, names') := toTerms names (bars rhs)
    unless names'.length == names.length do
      throw ⟨sp.start, s!"右側に、引数でない変数があります: {names'.drop names.length}"⟩
    return { src with env := { env with datas := env.datas ++ [{ name := n, params := ps.length, alts }] } }
  | .node _ (.mix "type_") [.node _ (.sym n) idx] =>
    let (idx, _) := toTerms [] idx
    return { src with env := { env with fams := env.fams ++ [(n, idx)] } }
  | .node sp (.mix "_::_") [.node _ (.sym n) [], ty] =>
    let (ins, outs) := match ty with
      | .node _ (.mix "_->_") [i, o] => (commas i, commas o)
      | t => (commas t, [])
    let (ins, names) ← readArgs [] ins
    let (outs, names) ← readArgs names outs
    let outBinders := outs.filterMap (·.binder)
    if ins.any (fun a => a.ty.vars.any outBinders.contains) then
      throw ⟨sp.start, "入力の型に、出力の名前は書けません"⟩
    if env.sigs.any (·.name == n) then throw ⟨sp.start, s!"述語 '{n}' の型が 2 つあります"⟩
    return { src with env := { env with sigs := env.sigs ++ [{ name := n, nvars := names.length, names, ins, outs }] } }
  | .node _ (.mix "?-_") [g] =>
    let (goal, names) := toTerm [] g
    return { src with queries := src.queries ++ [⟨goal, names⟩] }
  | .node sp (.rule "") cs =>
    let some h := cs.getLast? | return src
    let (head, names) := toTerm [] h
    let (body, names) := toTerms names cs.dropLast
    return { src with clauses := src.clauses ++ [{ head, body, names, line := sp.start.line }] }
  | .node sp (.rule name) cs =>
    let (ts, names) := toTerms [] cs
    let some result := ts.getLast? | throw ⟨sp.start, "規則に結論がありません"⟩
    unless (symName result).any env.isFam do
      throw ⟨sp.start, s!"規則 {name} の結論は、type で宣言した判断にします"⟩
    if env.ctors.any (·.name == name) then throw ⟨sp.start, s!"規則 '{name}' が 2 つあります"⟩
    let c : Ctor := { name, nvars := names.length, args := ts.dropLast, result }
    return { src with env := { env with ctors := env.ctors ++ [c] } }
  | .node sp _ _ =>
    let (head, names) := toTerm [] t
    return { src with clauses := src.clauses ++ [{ head, body := [], names, line := sp.start.line }] }

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees) ← readProgram text [] (fun n => List.lookup n files)
  let src ← trees.foldlM addItem {}
  return { src with ops }

/-- 実行する Prolog のプログラム。 -/
def Source.program (src : Source) : Prolog.Program :=
  src.clauses.map fun c => { name := "", head := c.head, body := c.body, nvars := c.names.length }

end UDep
