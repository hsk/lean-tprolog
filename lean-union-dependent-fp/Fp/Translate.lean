import UDep

/-! # 読んだ木を、型や述語の宣言、等式、問い合わせに分ける

等式を述語の節に直すのは `Fp/Compile.lean`。ここでは名前を集め、書けない所にある関数の呼び出しを断り、
問い合わせの式を、呼び出しのゴールの列に直す。 -/
namespace Fp
open Mixfix
open Prolog (isVarName)

/-- 関数。`arity` は入力の数、`outs` は出力の数（2 つ以上なら組を返す）。 -/
structure Fn where
  name : String
  arity : Nat
  outs : Nat := 1
  pos : Pos

structure Eqn where
  fn : Fn
  lhs : Tree
  rhs : Tree
  pos : Pos

inductive QKind where
  /-- 判断や述語の問い合わせ（`ludep` と同じ）。 -/
  | goal
  /-- 式の値を求める。`value` は、呼び出しを変数に置き換えた後の式。 -/
  | expr (value : Tree)
  /-- 関数の呼び出しのない式。計算することがない。 -/
  | value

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
  /-- 補助の関数の名前の頭。ソースに出てこないもの。 -/
  aux : String := "case"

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

/-- 式の書き方（`lib/fp.mf`）。同じ形を構成子や関数として宣言すれば、そちらになる。 -/
def keywords : List String := ["let_in_", "if_then_else_", "case_of_", "_=>_"]

def collect (trees : List Tree) : Except Error Names := do
  let clauses := trees.filterMap clauseHead
  let used := trees.flatMap syms |>.filter (!keywords.contains ·)
  let mut ns : Names := { pre := freshPrefix used 50 "Tmp", aux := freshPrefix used 50 "case" }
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
        let outs := (UDep.commas o).length
        if !clauses.contains (n, k + outs) then
          if (ns.fn? n k).isSome then throw ⟨sp.start, s!"関数 '{n}' の、入力が {k} 個の型が 2 つあります"⟩
          ns := { ns with fns := ns.fns ++ [{ name := n, arity := k, outs, pos := sp.start }] }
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

/-- 式の書き方の語か（宣言で上書きされていないか）。 -/
def Names.isKeyword (ns : Names) (n : String) (k : Nat) : Bool :=
  keywords.contains n && !ns.ctors.contains (n, k) && (ns.fn? n k).isNone

/-- `X = E` の両側。 -/
def binding? : Tree → Option (Tree × Tree)
  | .node _ (.mix "_=_") [x, e] => some (x, e)
  | _ => none

/-- 組 `A, B, C` の木。 -/
def tuple (sp : Span) : List Tree → Tree
  | [] => .node sp (.sym "_") []
  | [t] => t
  | t :: ts => .node sp (.mix "_,_") [t, tuple sp ts]

/-- 組は、関数の結果、`let` の右、`case` の対象にだけ書ける。 -/
def tupleMsg : String := "組はここには書けません。let X, Y = 式 in .. で受けてから使います"

/-- 問い合わせの式を、ゴールの列と、呼び出しを変数に置き換えた式にする。`env` は `let` の変数の値。 -/
partial def flat (ns : Names) (env : List (String × Tree)) (t : Tree) : T (List Tree × Tree) := do
  match t with
  | .node sp (.sym n) cs =>
    if ns.isKeyword n cs.length then
      match n, cs with
      | "let_in_", [b, body] =>
        let form := "問い合わせの let は、let X = 式 in 式 か let X, Y = 式 in 式 の形にします"
        let some (p, e) := binding? b | fail b form
        let xs ← (UDep.commas p).mapM fun
          | .node _ (.sym x) [] => if isVarName x || x == "_" then return x else fail b form
          | _ => fail b form
        let (gs, v) ← flat ns env e
        let vs := if xs.length == 1 then [v] else UDep.commas v
        unless vs.length == xs.length do fail b s!"{xs.length} 個の変数で受けますが、右は {vs.length} 個です"
        let (gs', w) ← flat ns (((xs.zip vs).filter (·.1 != "_")) ++ env) body
        return (gs ++ gs', w)
      | _, _ => fail t "if と case は、問い合わせの中にはまだ書けません（関数にして呼びます）"
    if isVarName n then
      if !cs.isEmpty then fail t s!"変数 '{n}' を関数として呼ぶことは、まだできません（段 4）"
      let some v := env.lookup n | fail t "式の問い合わせに変数は書けません"
      return ([], v)
    if n == "_" && cs.isEmpty && (env.lookup "_").isNone then fail t "式の問い合わせに変数は書けません"
    let mut goals := []
    let mut as := []
    for c in cs do
      let (gs, a) ← flat ns env c
      if (UDep.commas a).length > 1 then fail c tupleMsg
      goals := goals ++ gs
      as := as ++ [a]
    if let some f := ns.fn? n cs.length then
      let vs ← (List.range f.outs).mapM fun _ => do
        let s ← get
        let x := s!"{ns.pre}{s.next}"
        set { next := s.next + 1, temps := (x, t) :: s.temps : S }
        return (.node sp (.sym x) [] : Tree)
      return (goals ++ [.node sp (.sym n) (as ++ vs)], tuple sp vs)
    if let some e := badUse ns n cs.length then fail t e
    return (goals, .node sp (.sym n) as)
  | .node sp (.mix "_,_") _ =>
    let rs ← (UDep.commas t).mapM (flat ns env)
    for (r, c) in rs.zip (UDep.commas t) do
      if (UDep.commas r.2).length > 1 then fail c tupleMsg
    return (rs.flatMap (·.1), tuple sp (rs.map (·.2)))
  | _ => badForm t
where
  badForm {α} (t : Tree) : T α := match t with
    | .node _ (.mix "__") _ => fail t "関数の適用は f[X, Y] と書きます"
    | .node _ (.mix p) _ => fail t s!"'{p}' は式の中に書けません"
    | _ => fail t "この形は式の中に書けません"

/-- 関数の呼び出しがあれば、その木。 -/
partial def findCall (ns : Names) : Tree → Option Tree
  | t@(.node _ (.sym n) cs) => if (ns.fn? n cs.length).isSome then some t else cs.findSome? (findCall ns)
  | .node _ _ cs => cs.findSome? (findCall ns)

def noCall (ns : Names) (place : String) (t : Tree) : T Unit := do
  if let some c := findCall ns t then
    if let .node _ (.sym n) _ := c then fail c s!"{place}では、関数 '{n}' を呼べません"

/-- 等式の左辺を調べて、どの関数の等式かを決める。 -/
def equation (ns : Names) (sp : Span) (lhs rhs : Tree) : T Eqn := do
  let .node _ (.sym n) ps := lhs | fail lhs "等式の左は、関数の形にします"
  let some fn := ns.fn? n ps.length
    | if let some f := ns.fns.find? (·.name == n) then
        fail lhs s!"関数 '{n}' の入力は {f.arity} 個ですが、左辺に {ps.length} 個あります"
      else if ps.isEmpty then fail lhs s!"'{n}': 入力のない関数は、まだ書けません"
      else if ns.preds.any (·.1 == n) then
        fail lhs s!"'{n}' の型が関数の形ではありません（`:-` の節とは混ぜられません）"
      else fail lhs s!"関数 '{n}' の型の宣言がありません"
  for p in ps do noCall ns "等式の左のパターンの中" p
  return { fn, lhs, rhs, pos := sp.start }

partial def varsOf : Tree → List String
  | .node _ (.sym n) cs => (if isVarName n || n == "_" then [n] else []) ++ cs.flatMap varsOf
  | .node _ _ cs => cs.flatMap varsOf

/-- 問い合わせのゴール。引数の中の関数の呼び出しは、前のゴールにする。 -/
def goalOf (ns : Names) (t : Tree) : T (Option (List Tree)) := do
  let app (sp : Span) (n : String) (as : List Tree) : T (Option (List Tree)) := do
    unless ns.types.contains n || ns.preds.contains (n, as.length) do return none
    -- ゴールの変数は、答えとして求める変数
    let rs ← as.mapM fun a => flat ns ((varsOf a).map fun x => (x, .node a.ann (.sym x) [])) a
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
  if gs.any (·.isSome) then fail q "式と判断は、1 つの問い合わせに混ぜられません"
  let (goals, v) ← flat ns [] q
  return (wrap goals, if goals.isEmpty then .value else .expr v)

structure Split where
  names : Names := {}
  /-- 等式でないもの。問い合わせはゴールに直してある。 -/
  trees : List Tree := []
  eqns : List Eqn := []
  /-- 途中の結果に付けた変数と、元の式。 -/
  temps : List (String × Tree) := []
  queries : List (Tree × QKind) := []
  /-- `:-` の節もある（エラーの言葉を選ぶのに使う）。 -/
  hasClauses : Bool := false

def split (trees : List Tree) : Except Error Split := do
  let trees := trees.map fun
    | .node sp (.mix "_::_") [n, ty] => .node sp (.mix "_::_") [sigName n, ty]
    | t => t
  let ns ← collect trees
  let m : T Split := do
    let mut out : Split := { names := ns }
    for t in trees do
      match t with
      | .node sp (.mix "_=_") [l, r] =>
        out := { out with eqns := (← equation ns sp l r) :: out.eqns }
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
