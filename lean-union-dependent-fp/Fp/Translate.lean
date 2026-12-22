import UDep

/-! # 等式で書いた関数を、述語の節に直す

`n` 個の入力の関数は、出力を 1 つ足した述語にする。入れ子の呼び出しは、内側から左から右の順に
（値呼び）、本体のゴールにする。

    s[M] + N = s[M + N]    →    s[M] + N ⇒ s[R] :- M + N ⇒ R    （`_+_` は引数が 3 個の述語）

直すのは読んだ木の段階で、型は見ない。型は lean-union-dependent の検査器と核が、直した後の節で調べる。
この翻訳が等式の意味を保つことは、まだ証明していない。 -/
namespace Fp
open Mixfix
open Prolog (isVarName)

/-- 関数。`arity` は入力の数。 -/
structure Fn where
  name : String
  arity : Nat
  pos : Pos

structure Eqn where
  fn : Fn
  lhs : Tree
  pos : Pos

inductive QKind where
  /-- 判断や述語の問い合わせ（`ludep` と同じ）。 -/
  | goal
  /-- 式の値を求める。`value` は、呼び出しを変数に置き換えた後の式。 -/
  | expr (value : Tree)
  /-- 関数の呼び出しのない式。計算することがない。 -/
  | value

structure Translated where
  trees : List Tree := []
  fns : List Fn := []
  eqns : List Eqn := []
  /-- 途中の結果に付けた変数と、元の式。エラーの表示で元の式に戻す。 -/
  temps : List (String × Tree) := []
  queries : List (Tree × QKind) := []
  /-- `:-` の節もある（エラーの言葉を選ぶのに使う）。 -/
  hasClauses : Bool := false

/-- 宣言から分かる名前。 -/
structure Names where
  fns : List Fn := []
  /-- 値の型の構成子と、引数の数。 -/
  ctors : List (String × Nat) := []
  rules : List String := []
  types : List String := []
  /-- 関数でない述語と、引数の数。 -/
  preds : List (String × Nat) := []
  /-- 途中の結果の変数の頭。ソースに出てこないもの。 -/
  pre : String := "Tmp"

def Names.fn? (ns : Names) (n : String) (k : Nat) : Option Fn :=
  ns.fns.find? fun f => f.name == n && f.arity == k

/-- 等式と節の頭の、述語としての引数の数。 -/
def clauseHead : Tree → Option (String × Nat)
  | .node _ (.rule "") cs => match cs.getLast? with
    | some (.node _ (.sym n) as) => some (n, as.length)
    | _ => none
  | .node _ (.sym n) as => some (n, as.length)
  | _ => none

/-- `_+_ :: ..` や `if _ then _ else _ :: ..` の左は、穴に `_` を入れた演算子の木として読まれる。名前にそろえる。 -/
def sigName : Tree → Tree
  | t@(.node sp (.sym n) cs) =>
    let hole : Tree → Bool := fun | .node _ (.sym "_") [] => true | _ => false
    if !cs.isEmpty && n.contains '_' && cs.all hole then .node sp (.sym n) [] else t
  | t => t

partial def syms : Tree → List String
  | .node _ (.sym n) cs => n :: cs.flatMap syms
  | .node _ _ cs => cs.flatMap syms

partial def hasArrow : Tree → Bool
  | .node _ (.mix "_->_") _ => true
  | .node _ _ cs => cs.any hasArrow

def freshPrefix (used : List String) : Nat → String → String
  | 0, p => p
  | k + 1, p => if used.any (fun s => (s.splitOn p).length > 1) then freshPrefix used k (p ++ "x") else p

def collect (trees : List Tree) : Except Error Names := do
  let clauses := trees.filterMap clauseHead
  let mut ns : Names := { pre := freshPrefix (trees.flatMap syms) 50 "Tmp" }
  for t in trees do
    match t with
    | .node _ (.mix "_::=_") [.node _ (.sym n) _, rhs] =>
      ns := { ns with types := n :: ns.types, ctors := ns.ctors ++ (UDep.bars rhs).filterMap fun
        | .node _ (.sym c) as => some (c, as.length)
        | _ => none }
    | .node _ (.mix "type_") [.node _ (.sym n) _] => ns := { ns with types := n :: ns.types }
    | .node _ (.rule "") _ => pure ()
    | .node _ (.rule n) _ => ns := { ns with rules := n :: ns.rules }
    | .node sp (.mix "_::_") [.node _ (.sym n) [], ty] =>
      match ty with
      | .node _ (.mix "_->_") [i, o] =>
        let k := (UDep.commas i).length
        if (UDep.commas o).length == 1 && !clauses.contains (n, k + 1) then
          ns := { ns with fns := ns.fns ++ [{ name := n, arity := k, pos := sp.start }] }
        else ns := { ns with preds := (n, k + (UDep.commas o).length) :: ns.preds }
      | t => ns := { ns with preds := (n, (UDep.commas t).length) :: ns.preds }
    | _ => pure ()
  for f in ns.fns do
    if ns.ctors.contains (f.name, f.arity) || ns.rules.contains f.name then
      throw ⟨f.pos, s!"'{f.name}' は構成子の名前なので、関数の名前にできません"⟩
    if ns.types.contains f.name then
      throw ⟨f.pos, s!"'{f.name}' は型の名前なので、関数の名前にできません"⟩
  return ns

structure S where
  next : Nat := 1
  temps : List (String × Tree) := []

abbrev T := StateT S (Except Error)

def fail (t : Tree) (msg : String) : T α := throw ⟨t.ann.start, msg⟩

/-- 関数でも構成子でもない使い方を断る。 -/
def badUse (ns : Names) (n : String) (k : Nat) : Option String :=
  if ns.ctors.contains (n, k) || ns.rules.contains n then none else
  match ns.fns.find? (·.name == n) with
  | some f =>
    if k == 0 then some s!"関数 '{n}' を値として渡すことは、まだできません（段 4）"
    else some s!"関数 '{n}' の入力は {f.arity} 個ですが、{k} 個あります"
  | none =>
    if ns.preds.any (·.1 == n) then some s!"'{n}' は述語です。式の中では使えません" else none

/-- 式を、ゴールの列と、呼び出しを変数に置き換えた式にする。 -/
partial def flat (ns : Names) (t : Tree) : T (List Tree × Tree) := do
  match t with
  | .node sp (.sym n) cs =>
    if isVarName n && !cs.isEmpty then
      fail t s!"変数 '{n}' を関数として呼ぶことは、まだできません（段 4）"
    let mut goals := []
    let mut as := []
    for c in cs do
      let (gs, a) ← flat ns c
      goals := goals ++ gs
      as := as ++ [a]
    if (ns.fn? n cs.length).isSome then
      let s ← get
      let x := s!"{ns.pre}{s.next}"
      set { next := s.next + 1, temps := (x, t) :: s.temps : S }
      let v : Tree := .node sp (.sym x) []
      return (goals ++ [.node sp (.sym n) (as ++ [v])], v)
    if let some e := badUse ns n cs.length then fail t e
    return (goals, .node sp (.sym n) as)
  | .node _ (.mix "__") _ => fail t "関数の適用は f[X, Y] と書きます"
  | .node _ (.mix p) _ => fail t s!"'{p}' は式の中に書けません"
  | .node _ (.rule _) _ => fail t "横線の規則は式の中に書けません"

/-- 関数の呼び出しがあれば、その木。 -/
partial def findCall (ns : Names) : Tree → Option Tree
  | t@(.node _ (.sym n) cs) => if (ns.fn? n cs.length).isSome then some t else cs.findSome? (findCall ns)
  | .node _ _ cs => cs.findSome? (findCall ns)

def noCall (ns : Names) (place : String) (t : Tree) : T Unit := do
  if let some c := findCall ns t then
    if let .node _ (.sym n) _ := c then fail c s!"{place}では、関数 '{n}' を呼べません"

partial def varsOf : Tree → List String
  | .node _ (.sym n) cs => (if isVarName n || n == "_" then [n] else []) ++ cs.flatMap varsOf
  | .node _ _ cs => cs.flatMap varsOf

def equation (ns : Names) (sp : Span) (lhs rhs : Tree) : T (Eqn × Tree) := do
  let .node hsp (.sym n) ps := lhs | fail lhs "等式の左は、関数の形にします"
  let some fn := ns.fn? n ps.length
    | if let some f := ns.fns.find? (·.name == n) then
        fail lhs s!"関数 '{n}' の入力は {f.arity} 個ですが、左辺に {ps.length} 個あります"
      else if ps.isEmpty then fail lhs s!"'{n}': 入力のない関数は、まだ書けません"
      else if ns.preds.any (·.1 == n) then
        fail lhs s!"'{n}' の型が関数の形ではありません（出力は 1 つにします。`:-` の節とは混ぜられません）"
      else fail lhs s!"関数 '{n}' の型の宣言がありません"
  for p in ps do noCall ns "等式の左のパターンの中" p
  let bound := ps.flatMap varsOf
  for x in varsOf rhs do
    if x == "_" then fail rhs "等式の右に '_' は書けません"
    unless bound.contains x do fail rhs s!"右辺の変数 '{x}' が左辺にありません"
  let (goals, r) ← flat ns rhs
  return ({ fn, lhs, pos := sp.start }, .node sp (.rule "") (goals ++ [.node hsp (.sym n) (ps ++ [r])]))

/-- 問い合わせのゴール。引数の中の関数の呼び出しは、前のゴールにする。 -/
def goalOf (ns : Names) (t : Tree) : T (Option (List Tree)) := do
  let app (sp : Span) (n : String) (as : List Tree) : T (Option (List Tree)) := do
    unless ns.types.contains n || ns.preds.contains (n, as.length) do return none
    let rs ← as.mapM (flat ns)
    return some (rs.flatMap (·.1) ++ [.node sp (.sym n) (rs.map (·.2))])
  match t with
  | .node sp (.sym n) as => app sp n as
  | .node sp (.mix "_:_") [d, .node jsp (.sym n) as] =>
    return (← app jsp n as).map fun gs => gs.dropLast ++ (gs.getLast?.map fun g => .node sp (.mix "_:_") [d, g]).toList
  | _ => return none

def conj (sp : Span) : List Tree → Option Tree
  | [] => none
  | [g] => some g
  | g :: gs => (conj sp gs).map fun r => .node sp (.mix "_,_") [g, r]

def query (ns : Names) (sp : Span) (q : Tree) : T (List Tree × QKind) := do
  let wrap (gs : List Tree) : List Tree := ((conj sp gs).map fun g => .node sp (.mix "?-_") [g]).toList
  let parts := UDep.commas q
  let gs ← parts.mapM (goalOf ns)
  if gs.all (·.isSome) then return (wrap (gs.flatMap fun g => g.getD []), .goal)
  unless parts.length == 1 do fail q "式の問い合わせは 1 つずつ書きます"
  unless (varsOf q).isEmpty do fail q "式の問い合わせに変数は書けません"
  let (goals, v) ← flat ns q
  return (wrap goals, if goals.isEmpty then .value else .expr v)

def translate (trees : List Tree) : Except Error Translated := do
  let trees := trees.map fun
    | .node sp (.mix "_::_") [n, ty] => .node sp (.mix "_::_") [sigName n, ty]
    | t => t
  let ns ← collect trees
  let m : T Translated := do
    let mut out : Translated := { fns := ns.fns }
    for t in trees do
      match t with
      | .node sp (.mix "_=_") [l, r] =>
        let (e, c) ← equation ns sp l r
        out := { out with trees := c :: out.trees, eqns := e :: out.eqns }
      | .node sp (.mix "?-_") [q] =>
        let (ts, k) ← query ns sp q
        out := { out with trees := ts ++ out.trees, queries := (q, k) :: out.queries }
      | .node _ (.mix "_::_") [.node _ (.sym n) [], ty] =>
        noCall ns "型の中" ty
        if let .node _ (.mix "_->_") [i, o] := ty then
          if (ns.fn? n (UDep.commas i).length).isSome && (hasArrow i || hasArrow o) then
            fail ty s!"関数 '{n}': 関数を受け取る、返すことは、まだできません（段 4、5）"
        out := { out with trees := t :: out.trees }
      | .node _ (.mix "_::=_") _ | .node _ (.mix "type_") _ =>
        noCall ns "型の中" t
        out := { out with trees := t :: out.trees }
      | .node _ (.rule n) cs =>
        -- ゴールそのものは述語。その引数の中を調べる
        for c in cs do
          let .node _ _ as := c
          for a in as do noCall ns (if n.isEmpty then "述語の節の中" else "規則の中") a
        out := { out with trees := t :: out.trees, hasClauses := out.hasClauses || n.isEmpty }
      | .node _ _ as =>
        for a in as do noCall ns "述語の節の中" a
        out := { out with trees := t :: out.trees, hasClauses := true }
    return out
  let (out, s) ← m.run {}
  return { out with trees := out.trees.reverse, eqns := out.eqns.reverse, queries := out.queries.reverse,
                    temps := s.temps }

end Fp
