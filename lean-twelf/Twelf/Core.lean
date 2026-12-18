import Prolog

/-!
# 型と項、単一化、型の検査と補完（試作。正しさは未証明）

型も Prolog の項で書く。
- `nat` や `list[T]` は `::=` で定義した値の型。構成子は暗黙の引数を持たない
- `plus[M, N, R]` は `type` で宣言した判断の型。構成子は横線の規則で、規則の変数（索引）を
  **暗黙の引数として項の中に持つ**（タグ付き）。書く時は省略してよく、検査器が補う
- `bot` は値のない型

変数は 2 種類ある。`flexFrom` 以上の番号は単一化で決めてよい変数、それより下は固定した変数。
-/
namespace Twelf
open Mixfix (Label)
open Prolog (Term)

/-- 構成子。変数 `0 .. nimpl-1` が暗黙の引数（項に入る）、`nimpl .. nall-1` は型の引数（項に入らない）。 -/
structure Ktor where
  name : String
  nimpl : Nat
  nall : Nat
  implTypes : List Term
  args : List Term
  result : Term
  /-- 判断の構成子（規則）か。 -/
  isRule : Bool
  names : List String := []

structure DataDef where
  name : String
  params : Nat

structure FamDef where
  name : String
  /-- 索引の型の中の型変数の数。 -/
  params : Nat
  idx : List Term

/-- 述語の引数。`binder` は `N : nat` の `N`。 -/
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
  /-- 暗黙の入力（索引の変数）。実行する時は、明示の引数の前に置く。 -/
  impl : List Nat := []
  /-- 暗黙の入力の型。 -/
  implTypes : List Term := []

structure Env where
  datas : List DataDef := []
  fams : List FamDef := []
  ktors : List Ktor := []
  sigs : List Sig := []

def Env.ktor? (env : Env) (n : String) : Option Ktor := env.ktors.find? (·.name == n)

/-! ## 状態と、解のリストを返す計算 -/

structure St where
  σ : List (Nat × Term) := []
  next : Nat := 0
  flexFrom : Nat := 0
  /-- 変数の型。 -/
  Γ : List (Nat × Term) := []

def M (α : Type) := St → List (α × St)

instance : Monad M where
  pure a := fun s => [(a, s)]
  bind m f := fun s => (m s).flatMap fun (a, s') => f a s'

def M.fail : M α := fun _ => []
def M.get : M St := fun s => [(s, s)]
def M.set (s : St) : M Unit := fun _ => [((), s)]
def M.modify (f : St → St) : M Unit := fun s => [((), f s)]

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
    -- どちらも決めてよいなら、新しい方（番号の大きい方）を決める。名前のある変数を残すため
    else if x ≥ s.flexFrom && y ≥ s.flexFrom then (if x > y then bind x b else bind y a)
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

def fresh (n : Nat) : M (Term → Term) := fun s =>
  let k := s.next
  [(Term.sub (fun i => .var (k + i)), { s with next := k + n })]

def newVars (n : Nat) : M (List Term) := fun s =>
  [((List.range n).map fun i => .var (s.next + i), { s with next := s.next + n })]

def freeze : M Unit := M.modify fun s => { s with flexFrom := s.next }

def symName : Term → Option String
  | .node _ (.sym n) _ => some n
  | _ => none

/-! ## 型の検査と補完 -/

/-- `pat` は、変数に型を付けてよい（節の頭や問い合わせ）。`body` は、変数はもう型を持つ。 -/
inductive Mode where
  | pat
  | body
  deriving BEq

def typeVar (mode : Mode) (x : Nat) (T : Term) : M Unit := do
  let s ← M.get
  match s.Γ.lookup x with
  | some A => unify A T
  | none => if mode == .pat then M.set { s with Γ := s.Γ ++ [(x, T)] } else M.fail

/-- 項 `t` が型 `T` に入るか。構成子に暗黙の引数を補った項を返す。 -/
partial def check (env : Env) (mode : Mode) (t T : Term) : M Term := do
  let s ← M.get
  match walk s.σ t with
  | .var x => typeVar mode x T; return .var x
  | .node sp l args =>
    let some n := (match l with | .sym n => some n | _ => none) | M.fail
    let some k := env.ktor? n | M.fail
    let full := args.length == k.nimpl + k.args.length
    unless full || args.length == k.args.length do M.fail
    let r ← fresh k.nall
    unify (r k.result) T
    let impl := (List.range k.nimpl).map fun i => r (.var i)
    -- 暗黙の引数を書いた時は、それに合わせる
    if full then (impl.zip args).forM fun (a, b) => unify a b
    let expl := if full then args.drop k.nimpl else args
    let expl' ← (expl.zip (k.args.map r)).mapM fun (a, A) => check env mode a A
    -- 暗黙の引数（索引の値）にも型を付ける
    (impl.zip (k.implTypes.map r)).forM fun (a, A) => discard (check env mode a A)
    return .node sp l (impl ++ expl')

/-- 型が正しいか。索引に型を付ける（`pat` なら索引の変数に型が付く）。 -/
partial def wfType (env : Env) (mode : Mode) (T : Term) : M Unit := do
  let s ← M.get
  match walk s.σ T with
  | .var _ => return ()
  | .node _ (.sym "bot") [] => return ()
  | .node _ (.sym n) us =>
    if let some d := env.datas.find? (·.name == n) then
      unless d.params == us.length do M.fail
      us.forM (wfType env mode)
    else if let some f := env.fams.find? (·.name == n) then
      unless f.idx.length == us.length do M.fail
      let r ← fresh f.params
      (us.zip f.idx).forM fun (u, A) => discard (check env mode u (r A))
    -- 固定した型の変数（大文字の名前の定数）
    else if us.isEmpty && Prolog.isVarName n then return ()
    else M.fail
  | _ => M.fail

/-- 値の分かった変数の型を、その中の変数へ移す（依存型の場合分けで索引が決まった時）。 -/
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
    discard (check env .pat (.var x) T)
  propagate env (fuel - 1)

/-- 暗黙の引数を隠して表示するための変換。 -/
partial def hide (env : Env) : Term → Term
  | .node sp l@(.sym n) as =>
    let as := as.map (hide env)
    match env.ktor? n with
    | some k => if as.length == k.nimpl + k.args.length then .node sp l (as.drop k.nimpl) else .node sp l as
    | none => .node sp l as
  | .node sp l as => .node sp l (as.map (hide env))
  | t => t

end Twelf
