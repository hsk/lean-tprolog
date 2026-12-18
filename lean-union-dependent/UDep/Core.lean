import Prolog

/-!
# 型は項。単一化と、型の検査（試作。正しさは未証明）

型も Prolog の項で書く。
- `A | B` は union（または）、`A & B` は交差型（かつ）、`top` は真、`bot` は偽
- `nat` や `list[T]` は `::=` で定義した値の型。`plus[M, N, R]` は `type` で宣言した判断の型
- それ以外の名前の付いた項 `succ[nat]` は、構成子の形（`::=` の右側で使う）

変数は 2 種類ある。`flex` は単一化で決めてよい変数（暗黙の引数や、まだ形の分からない入力）、
それ以外は固定した変数（「任意の値」）。状態の `flexFrom` 以上の番号が `flex`。
-/
namespace UDep
open Mixfix (Label)
open Prolog (Term)

/-- `::=` の定義。引数は変数 `0 .. params-1`。 -/
structure DataDef where
  name : String
  params : Nat
  alts : List Term

/-- 規則。判断の型の構成子。変数 `0 .. nvars-1` は暗黙の全称。 -/
structure Ctor where
  name : String
  nvars : Nat
  args : List Term
  result : Term

/-- 述語の引数。`binder` は `N : nat` の `N`（型の中で値を指す変数）。 -/
structure Arg where
  binder : Option Nat
  ty : Term

/-- 述語の型。入力が Π、出力が Σ。変数 `0 .. nvars-1`。 -/
structure Sig where
  name : String
  nvars : Nat
  names : List String
  ins : List Arg
  outs : List Arg

structure Env where
  datas : List DataDef := []
  /-- 判断の名前と、索引の型。 -/
  fams : List (String × List Term) := []
  ctors : List Ctor := []
  sigs : List Sig := []

def Env.data? (env : Env) (n : String) : Option DataDef := env.datas.find? (·.name == n)
def Env.isFam (env : Env) (n : String) : Bool := env.fams.any (·.1 == n)
def Env.isType (env : Env) (n : String) : Bool :=
  (env.data? n).isSome || env.isFam n || n == "top" || n == "bot"

/-! ## 状態と、すべての解を返す計算 -/

structure St where
  σ : List (Nat × Term) := []
  next : Nat := 0
  flexFrom : Nat := 0
  /-- 変数の型。同じ変数に複数あれば交差型。 -/
  Γ : List (Nat × Term) := []

/-- すべての解のリスト。空なら失敗。 -/
def M (α : Type) := St → List (α × St)

instance : Monad M where
  pure a := fun s => [(a, s)]
  bind m f := fun s => (m s).flatMap fun (a, s') => f a s'

def M.fail : M α := fun _ => []
def M.orElse (a b : M α) : M α := fun s => a s ++ b s
def M.get : M St := fun s => [(s, s)]
def M.set (s : St) : M Unit := fun _ => [((), s)]
def M.modify (f : St → St) : M Unit := fun s => [((), f s)]
def M.ofOption : Option St → M Unit
  | some s => M.set s
  | none => M.fail
def M.choose (xs : List α) : M α := fun s => xs.map (·, s)

/-! ## 単一化 -/

partial def walk (σ : List (Nat × Term)) : Term → Term
  | .var x => match σ.lookup x with
    | some t => walk σ t
    | none => .var x
  | t => t

partial def resolve (σ : List (Nat × Term)) (t : Term) : Term :=
  match walk σ t with
  | .node sp l as => .node sp l (as.map (resolve σ))
  | v => v

partial def unifySt (s : St) (a b : Term) : Option St :=
  let a := walk s.σ a
  let b := walk s.σ b
  let bind (x : Nat) (t : Term) : Option St :=
    if (resolve s.σ t).occurs x then none else some { s with σ := (x, t) :: s.σ }
  match a, b with
  | .var x, .var y =>
    if x == y then some s
    else if x ≥ s.flexFrom then bind x b
    else if y ≥ s.flexFrom then bind y a
    else none
  | .var x, _ => if x ≥ s.flexFrom then bind x b else none
  | _, .var y => if y ≥ s.flexFrom then bind y a else none
  | .node _ l as, .node _ l' bs =>
    if l == l' && as.length == bs.length then
      (as.zip bs).foldlM (fun s (a, b) => unifySt s a b) s
    else none

def unify (a b : Term) : M Unit := fun s => match unifySt s a b with
  | some s => [((), s)]
  | none => []

/-- 変数 `0 .. n-1` の項を、新しい変数 `next .. next+n-1` に移す。 -/
def fresh (n : Nat) : M (Term → Term) := fun s =>
  let k := s.next
  [(Term.sub (fun i => .var (k + i)), { s with next := k + n })]

/-- 今ある変数を、すべて固定する。 -/
def freeze : M Unit := M.modify fun s => { s with flexFrom := s.next }

/-! ## 型の形 -/

inductive Shape where
  | union (a b : Term)
  | inter (a b : Term)
  | top
  | bot
  | data (d : DataDef) (args : List Term)
  | fam (name : String) (args : List Term)
  | con (l : Label) (args : List Term)
  | var (x : Nat)

def shape (env : Env) : Term → Shape
  | .var x => .var x
  | .node _ (.mix "_|_") [a, b] => .union a b
  | .node _ (.mix "_&_") [a, b] => .inter a b
  | .node _ (.sym "top") [] => .top
  | .node _ (.sym "bot") [] => .bot
  | .node _ l@(.sym n) as =>
    match env.data? n with
    | some d => if d.params == as.length then .data d as else .con l as
    | none => if env.isFam n then .fam n as else .con l as
  | .node _ l as => .con l as

def unfold (d : DataDef) (args : List Term) : Term :=
  let alt := d.alts.foldr (init := (none : Option Term)) fun a acc =>
    match acc with
    | none => some a
    | some b => some (.node none (.mix "_|_") [a, b])
  (alt.getD (.node none (.sym "bot") [])).sub fun i => args.getD i (.var i)

def inter (ts : List Term) : Term :=
  match ts with
  | [] => .node none (.sym "top") []
  | t :: ts => ts.foldl (fun a b => .node none (.mix "_&_") [a, b]) t

/-! ## 部分型 -/

/-- `A <: B`。`hyps` は仮定した組（再帰する値の型のため）。 -/
partial def sub (env : Env) (fuel : Nat) (hyps : List (Term × Term)) (A B : Term) : M Unit := do
  if fuel == 0 then M.fail else
  let s ← M.get
  let A := walk s.σ A
  let B := walk s.σ B
  let rA := resolve s.σ A
  let rB := resolve s.σ B
  if rA.same rB then return ()
  if hyps.any fun (a, b) => a.same rA && b.same rB then return ()
  let go := sub env (fuel - 1) hyps
  match shape env A, shape env B with
  | .bot, _ => return ()
  | _, .top => return ()
  | .union a1 a2, _ => go a1 B; go a2 B
  | _, .inter b1 b2 => go A b1; go A b2
  | .inter a1 a2, _ => M.orElse (go a1 B) (go a2 B)
  | .var x, _ => if x ≥ s.flexFrom then unify A B else M.fail
  | _, .var y => if y ≥ s.flexFrom then unify A B else M.fail
  | .data d as, _ =>
    let byName := match shape env B with
      | .data d' _ => if d.name == d'.name then unify A B else M.fail
      | _ => M.fail
    let byAlt := match shape env B with
      | .union b1 b2 => M.orElse (go A b1) (go A b2)
      | _ => M.fail
    M.orElse byName <| M.orElse byAlt <|
      sub env (fuel - 1) ((rA, rB) :: hyps) (unfold d as) B
  | _, .union b1 b2 => M.orElse (go A b1) (go A b2)
  | .fam f _, .fam g _ => if f == g then unify A B else M.fail
  | .con l as, .con l' bs =>
    if l == l' && as.length == bs.length then (as.zip bs).forM fun (a, b) => go a b
    else M.fail
  | .con .., .data d bs => go A (unfold d bs)
  | _, _ => M.fail

/-! ## 項が型に入るか -/

def addType (x : Nat) (T : Term) : M Unit := M.modify fun s => { s with Γ := s.Γ ++ [(x, T)] }

def typeOf? (s : St) (x : Nat) : Option Term :=
  match s.Γ.filter (·.1 == x) with
  | [] => none
  | ts => some (inter (ts.map (·.2)))

/-- 項 `t` が型 `T` に入るか。`pat` なら `t` は節の頭の形で、変数に型を付ける。
そうでなければ、変数はもう型を持っていて、その型が `T` の部分型であること。 -/
partial def check (env : Env) (pat : Bool) (fuel : Nat) (t T : Term) : M Unit := do
  if fuel == 0 then M.fail else
  let s ← M.get
  let t := walk s.σ t
  let T := walk s.σ T
  let go := check env pat (fuel - 1)
  match t with
  | .var x =>
    if pat then addType x T
    else match typeOf? s x with
      | some A => sub env 40 [] A T
      | none => M.fail
  | .node _ l ts =>
    match shape env T with
    | .union a b => M.orElse (go t a) (go t b)
    | .inter a b => go t a; go t b
    | .top => if pat then M.fail else (ts.forM fun u => go u (.node none (.sym "top") []))
    | .bot => M.fail
    | .var _ => M.fail
    | .data d as => go t (unfold d as)
    | .con l' Ts =>
      if l == l' && ts.length == Ts.length then (ts.zip Ts).forM fun (u, U) => go u U
      else M.fail
    | .fam f _ =>
      let some n := (match l with | .sym n => some n | _ => none) | M.fail
      let cs := env.ctors.filter fun c =>
        c.name == n && c.args.length == ts.length &&
        (match c.result with | .node _ (.sym g) _ => g == f | _ => false)
      let c ← M.choose cs
      let r ← fresh c.nvars
      unify (r c.result) T
      (ts.zip (c.args.map r)).forM fun (u, U) => go u U

/-- 頭の形で、値が分かった変数の型を、その中の変数へ移す（依存型の場合分けで、索引が決まった時）。 -/
partial def propagate (env : Env) (fuel : Nat := 20) : M Unit := do
  if fuel == 0 then return ()
  let s ← M.get
  let (done, todo) := s.Γ.partition fun (x, _) =>
    match walk s.σ (.var x) with
    | .var y => y == x
    | _ => false
  if todo.isEmpty then return ()
  M.set { s with Γ := done }
  for (x, T) in todo do
    check env true 60 (.var x) T
  propagate env (fuel - 1)

end UDep
