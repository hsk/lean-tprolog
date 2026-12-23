import UDep

/-! # 読んだ木を、型や述語の宣言、等式、問い合わせに分ける

等式を述語の節に直すのは `Fp/Compile.lean`。ここでは名前を集め、書けない所にある関数の呼び出しを断り、
問い合わせの式を、呼び出しのゴールの列に直す。 -/
namespace Fp
open Mixfix
open Prolog (isVarName)

/-- 関数。`arity` は入力の数、`outs` は出力の数（2 つ以上なら組を返す）。関数を返す関数 `nat -> (nat -> nat)` は、
入力を増やした形 `nat, nat -> nat` で扱う。`given` は、等式の左に書く入力の数。 -/
structure Fn where
  name : String
  arity : Nat
  given : Nat := arity
  outs : Nat := 1
  pos : Pos
  /-- 問い合わせの式から作った関数。結果の型は、式から推論する。 -/
  isQuery : Bool := false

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

/-- データに入れる関数の型。値は、`fun` や名前ごとの構成子 `clo..` で表し、呼ぶ時は関数 `apply` を使う。 -/
structure FnTy where
  /-- 型の名前 `fn1`。 -/
  ty : String
  apply : String
  arity : Nat
  outs : Nat
  /-- 関数の型の木。表示に使う。 -/
  tree : Tree
  /-- 同じ型かを比べる文字列。 -/
  key : String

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
  /-- `fun` から作る関数の名前の頭。 -/
  lam : String := "lam"
  /-- 問い合わせの式から作る関数の名前の頭。 -/
  query : String := "query"
  /-- 判断の名前。 -/
  fams : List String := []
  /-- データに入れる関数の型と、その名前、適用の関数、構成子の頭。 -/
  fnTys : List FnTy := []
  fnPre : String := "fn"
  apply : String := "apply"
  clo : String := "clo"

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

partial def varsOf : Tree → List String
  | .node _ (.sym n) cs => (if isVarName n || n == "_" then [n] else []) ++ cs.flatMap varsOf
  | .node _ _ cs => cs.flatMap varsOf

partial def syms : Tree → List String
  | .node _ (.sym n) cs => n :: cs.flatMap syms
  | .node _ _ cs => cs.flatMap syms

/-- 組 `A, B, C` の木。 -/
def tuple (sp : Span) : List Tree → Tree
  | [] => .node sp (.sym "_") []
  | [t] => t
  | t :: ts => .node sp (.mix "_,_") [t, tuple sp ts]

/-- `A -> (B -> C)` を `A, B -> C` に直す。関数の型の中も同じ。 -/
partial def uncurry : Tree → Tree
  | .node sp (.mix "_->_") [i, o] =>
    let is := (UDep.commas i).map uncurry
    match uncurry o with
    | .node _ (.mix "_->_") [i', o'] | .node _ (.mix "_:_") [_, .node _ (.mix "_->_") [i', o']] =>
      .node sp (.mix "_->_") [tuple i.ann (is ++ UDep.commas i'), o']
    | o => .node sp (.mix "_->_") [tuple i.ann is, o]
  | .node sp l cs => .node sp l (cs.map uncurry)

partial def hasArrow : Tree → Bool
  | .node _ (.mix "_->_") _ => true
  | .node _ _ cs => cs.any hasArrow

def freshPrefix (used : List String) : Nat → String → String
  | 0, p => p
  | k + 1, p => if used.any (fun s => (s.splitOn p).length > 1) then freshPrefix used k (p ++ "x") else p

/-- 式の書き方（`lib/fp.mf`）。同じ形を構成子や関数として宣言すれば、そちらになる。 -/
def keywords : List String := ["let_in_", "if_then_else_", "case_of_", "_=>_", "fun_"]

def collect (trees : List Tree) : Except Error Names := do
  let clauses := trees.filterMap clauseHead
  let used := trees.flatMap syms |>.filter (!keywords.contains ·)
  let mut ns : Names := {
    pre := freshPrefix used 50 "Tmp"
    aux := freshPrefix used 50 "case"
    lam := freshPrefix used 50 "lam"
    query := freshPrefix used 50 "query"
    fnPre := freshPrefix used 50 "fn"
    apply := freshPrefix used 50 "apply"
    clo := freshPrefix used 50 "clo" }
  for t in trees do
    match t with
    | .node _ (.mix "_::=_") [.node _ (.sym n) _, rhs] =>
      ns := { ns with types := n :: ns.types, ctors := ns.ctors ++ (UDep.bars rhs).filterMap fun
        | .node _ (.sym c) as => some (c, as.length)
        | _ => none }
    | .node _ (.mix "type_") [.node _ (.sym n) _] => ns := { ns with types := n :: ns.types, fams := n :: ns.fams }
    | .node _ (.rule "") _ => pure ()
    | .node _ (.rule n) _ => ns := { ns with rules := n :: ns.rules }
    | .node sp (.mix "_::_") [.node _ (.sym n) [], ty] =>
      match ty with
      | .node _ (.mix "_->_") [i, o] =>
        let k := (UDep.commas i).length
        let outs := (UDep.commas o).length
        if !clauses.contains (n, k + outs) then
          let given := k
          let (k, outs) := match uncurry ty with
            | .node _ _ [i, o] => ((UDep.commas i).length, (UDep.commas o).length)
            | _ => (k, outs)
          if (ns.fn? n k).isSome then throw ⟨sp.start, s!"関数 '{n}' の、入力が {k} 個の型が 2 つあります"⟩
          ns := { ns with fns := ns.fns ++ [{ name := n, arity := k, given, outs, pos := sp.start }] }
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
    some s!"関数 '{n}' の入力は {f.arity} 個ですが、{k} 個あります"
  | none =>
    if ns.preds.any (·.1 == n) then some s!"'{n}' は述語です。式の中では使えません" else none

/-- 引数の場所の `_`。`N + _` や `_+_` のように書くと、`_` を入力に取る関数になる。 -/
def isHole : Tree → Bool
  | .node _ (.sym "_") [] => true
  | _ => false

/-- 入力がまだ足りない、関数か値の構成子の名前か（関数の値になる）。 -/
def Names.partialUse (ns : Names) (n : String) (k : Nat) : Bool :=
  !ns.ctors.contains (n, k) && (ns.fn? n k).isNone &&
    (ns.fns.any (fun f => f.name == n && k < f.arity) || ns.ctors.any fun (c, m) => c == n && k < m)

/-- 式の書き方の語か（宣言で上書きされていないか）。 -/
def Names.isKeyword (ns : Names) (n : String) (k : Nat) : Bool :=
  keywords.contains n && !ns.ctors.contains (n, k) && (ns.fn? n k).isNone

/-- `X = E` の両側。 -/
def binding? : Tree → Option (Tree × Tree)
  | .node _ (.mix "_=_") [x, e] => some (x, e)
  | _ => none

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
      | _, _ => badForm t
    if isVarName n then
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
  let some fn := ns.fns.find? fun f => f.name == n && f.given == ps.length
    | if let some f := ns.fns.find? (·.name == n) then
        fail lhs s!"関数 '{n}' の入力は {f.given} 個ですが、左辺に {ps.length} 個あります"
      else if ps.isEmpty then fail lhs s!"'{n}': 入力のない関数は、まだ書けません"
      else if ns.preds.any (·.1 == n) then
        fail lhs s!"'{n}' の型が関数の形ではありません（`:-` の節とは混ぜられません）"
      else fail lhs s!"関数 '{n}' の型の宣言がありません"
  for p in ps do noCall ns "等式の左のパターンの中" p
  return { fn, lhs, rhs, pos := sp.start }

/-- `if`、`case`、`fun` や、関数の値を含む式。問い合わせでは、入力のない関数として翻訳する。 -/
partial def needsFn (ns : Names) : Tree → Bool
  | .node _ (.sym n) cs =>
    (ns.isKeyword n cs.length && n != "let_in_") || cs.any isHole || ns.partialUse n cs.length || cs.any (needsFn ns) ||
      -- データの中の関数を、関数を受け取る入力に渡すかもしれない
      (!ns.fnTys.isEmpty && (ns.fn? n cs.length).isSome)
  | .node _ (.mix "__") _ => true
  | .node _ _ cs => cs.any (needsFn ns)

/-- 式の値の数（組なら 2 つ以上）。 -/
partial def outsOf (ns : Names) : Tree → Nat
  | t@(.node _ (.mix "_,_") _) => (UDep.commas t).length
  | .node _ (.sym n) cs =>
    if ns.isKeyword n cs.length then match n, cs with
      | "let_in_", [_, e] => outsOf ns e
      | "if_then_else_", [_, e, _] => outsOf ns e
      | "case_of_", [_, as] => match UDep.bars as with
        | .node _ (.sym "_=>_") [_, e] :: _ => outsOf ns e
        | _ => 1
      | _, _ => 1
    else ((ns.fn? n cs.length).map (·.outs)).getD 1
  | _ => 1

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

/-- 問い合わせを、ゴールの木、種類、（要れば）入力のない関数にする。`i` は問い合わせの番号。 -/
def query (ns : Names) (i : Nat) (sp : Span) (q : Tree) : T (List Tree × QKind × Option Eqn) := do
  let wrap (gs : List Tree) : List Tree := ((conj sp gs).map fun g => .node sp (.mix "?-_") [g]).toList
  let parts := UDep.commas q
  let gs ← parts.mapM (goalOf ns)
  if gs.all (·.isSome) then return (wrap (gs.flatMap fun g => g.getD []), .goal, none)
  if gs.any (·.isSome) then fail q "式と判断は、1 つの問い合わせに混ぜられません"
  if needsFn ns q then
    -- 入力のない関数はないので、値が 1 つだけの型の入力を付ける（型は `compile` が足す）
    let f : Fn := { name := s!"{ns.query}{i}", arity := 1, outs := outsOf ns q, pos := sp.start, isQuery := true }
    let vs := (List.range f.outs).map fun j => (.node sp (.sym s!"Q{j + 1}") [] : Tree)
    let call (as : List Tree) : Tree := .node sp (.sym f.name) as
    return (wrap [call (.node sp (.sym s!"{ns.query}U") [] :: vs)], .expr (tuple sp vs),
      some { fn := f, lhs := call [.node sp (.sym "_") []], rhs := q, pos := q.ann.start })
  let (goals, v) ← flat ns [] q
  return (wrap goals, if goals.isEmpty then .value else .expr v, none)

/-! ## データに入れる関数の型

`list[(nat -> nat)]` の `(nat -> nat)` は、値の型 `fn1` に直す。値の型の中の型の変数は、使う所ごとに違う型になるが、
関数の値の種類（構成子）は 1 つの型に固定したものなので、型の変数のある関数の型は入れられない。 -/

partial def Tree.key : Tree → String
  | .node _ l cs => (Mixfix.Hedge.node () l [] : Mixfix.Hedge Unit).dump ++ "(" ++ " ".intercalate (cs.map key) ++ ")"

partial def renameVars (m : List (String × String)) : Tree → Tree
  | .node sp (.sym n) [] => .node sp (.sym ((m.lookup n).getD n)) []
  | .node sp l cs => .node sp l (cs.map (renameVars m))

/-- 値の変数: `N : nat` の `N` と、判断の引数に出てくる変数。 -/
partial def valueVars (ns : Names) : Tree → List String
  | .node _ (.mix "_:_") [.node _ (.sym n) [], t] => n :: valueVars ns t
  | .node _ (.sym n) cs => if ns.fams.contains n then cs.flatMap varsOf else cs.flatMap (valueVars ns)
  | .node _ _ cs => cs.flatMap (valueVars ns)

abbrev TyM := StateT (List FnTy) (Except Error)

/-- 型 `t` の中の関数の型を、値の型の名前に直す。`outer` は、外で決まる変数。 -/
partial def dataTy (ns : Names) (outer : List String) (t : Tree) : TyM Tree := do
  match t with
  | .node sp (.mix "_->_") [i, o] =>
    let is ← (UDep.commas i).mapM (dataTy ns outer)
    let os ← (UDep.commas o).mapM (dataTy ns outer)
    -- 使わない名前 `N : nat` は落とす
    let all := (is ++ os).flatMap varsOf
    let drop : Tree → Tree
      | t@(.node _ (.mix "_:_") [.node _ (.sym n) [], u]) => if all.count n == 1 then u else t
      | t => t
    let t' : Tree := .node sp (.mix "_->_") [tuple i.ann (is.map drop), tuple o.ann (os.map drop)]
    let vs := (varsOf t').eraseDups
    let locals := valueVars ns t'
    for v in vs do
      if outer.contains v then
        throw ⟨sp.start, s!"データに入れる関数の型の中で、外の変数 '{v}' は使えません"⟩
      unless locals.contains v do
        throw ⟨sp.start, s!"型の変数 '{v}' のある関数の型は、データに入れられません（nat のように決まった型なら入れられます）"⟩
    let key := Tree.key (renameVars (vs.zipIdx.map fun (v, i) => (v, s!"V{i}")) t')
    let fs ← get
    if let some f := fs.find? (·.key == key) then return .node sp (.sym f.ty) []
    let k := fs.length + 1
    let f : FnTy := { ty := s!"{ns.fnPre}{k}", apply := s!"{ns.apply}{k}", arity := is.length, outs := os.length, tree := t', key }
    set (fs ++ [f])
    return .node sp (.sym f.ty) []
  | .node sp l cs => return .node sp l (← cs.mapM (dataTy ns outer))

/-- 関数の入力の型。関数の型は、入力そのものなら述語の型のまま残す（その入力の関数の型も）。 -/
partial def inputTy (ns : Names) (outer : List String) (depth : Nat) : Tree → TyM Tree
  | .node sp (.mix "_:_") [n, t] => return .node sp (.mix "_:_") [n, ← inputTy ns outer depth t]
  | t@(.node sp (.mix "_->_") [i, o]) => do
    if depth == 0 then dataTy ns outer t else
    let is ← (UDep.commas i).mapM (inputTy ns outer (depth - 1))
    return .node sp (.mix "_->_") [tuple i.ann is, ← dataTy ns outer o]
  | t => dataTy ns outer t

/-- 関数の型の宣言。`asData` は、データに入れる関数の入力（値の型にする）。 -/
def fnSig (ns : Names) (asData : List Nat) (ty : Tree) : TyM Tree := do
  match uncurry ty with
  | .node sp (.mix "_->_") [i, o] =>
    let named : Tree → Option String
      | .node _ (.mix "_:_") [.node _ (.sym n) [], _] => some n
      | _ => none
    let outer := (UDep.commas i ++ UDep.commas o).filterMap named
    let is ← (UDep.commas i).zipIdx.mapM fun (t, k) => if asData.contains k then dataTy ns outer t else inputTy ns outer 2 t
    return .node sp (.mix "_->_") [tuple i.ann is, ← dataTy ns outer o]
  | t => return t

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

/-- `asData` は、データに入れるので値の型にする、関数の入力（名前、入力の数、位置）。 -/
def split (trees : List Tree) (asData : List (String × Nat × Nat) := []) : Except Error Split := do
  let trees := trees.map fun
    | .node sp (.mix "_::_") [n, ty] => .node sp (.mix "_::_") [sigName n, ty]
    | t => t
  let ns ← collect trees
  let conv : TyM (List Tree) := trees.mapM fun
    | t@(.node sp (.mix "_::_") [n@(.node _ (.sym f) []), ty@(.node _ (.mix "_->_") [i, _])]) => do
      let some fn := ns.fns.find? fun g => g.name == f && g.given == (UDep.commas i).length | return t
      let mine := asData.filterMap fun (g, k, j) => if g == f && k == fn.arity then some j else none
      return .node sp (.mix "_::_") [n, ← fnSig ns mine ty]
    | .node sp l@(.mix "_::=_") [d, r] => return .node sp l [d, ← dataTy ns [] (uncurry r)]
    | t => return t
  let (trees, fnTys) ← conv.run []
  let ns := { ns with fnTys, fns := ns.fns ++ fnTys.map fun f => { name := f.apply, arity := f.arity + 1, outs := f.outs, pos := f.tree.ann.start } }
  -- `fn1 ::= clo0` と `apply1 :: fn1, nat -> nat`。構成子は、後で `compile` が入れ直す
  let decls := fnTys.flatMap fun f =>
    let sp := f.tree.ann
    let sym (n : String) : Tree := .node sp (.sym n) []
    match f.tree with
    | .node _ _ [i, o] => [.node sp (.mix "_::=_") [sym f.ty, sym s!"{ns.clo}0"],
        .node sp (.mix "_::_") [sym f.apply, .node sp (.mix "_->_") [tuple sp (sym f.ty :: UDep.commas i), o]]]
    | _ => []
  let trees := decls ++ trees
  let m : T Split := do
    let mut out : Split := { names := ns }
    for t in trees do
      match t with
      | .node sp (.mix "_=_") [l, r] =>
        out := { out with eqns := (← equation ns sp l r) :: out.eqns }
      | .node sp (.mix "?-_") [q] =>
        let (ts, k, e) ← query ns (out.queries.length + 1) sp q
        out := { out with trees := ts ++ out.trees, queries := (q, k) :: out.queries, eqns := e.toList ++ out.eqns,
                          names := { out.names with fns := out.names.fns ++ (e.map (·.fn)).toList } }
      | .node _ (.mix "_::_") [.node _ (.sym n) [], ty] =>
        noCall ns "型の中" ty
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
