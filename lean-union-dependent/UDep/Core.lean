import Prolog

/-!
# 型と項、単一化、型の検査と補完（試作。正しさは未証明）

lean-twelf に、タグのない union を足したもの。型も Prolog の項で書く。
- 値の型（`::=`）は構造で決まる（タグなし、lean-union と同じ）。`nat ::= zero | succ[nat]` と
  `even ::= zero | succ[odd]` は同じ構成子 `succ` を使ってよく、`even` は `nat` の部分型
- 判断の型（`type`）はタグ付き（lean-twelf と同じ）。構成子は横線の規則で、名前は一意。
  規則の変数（索引）を暗黙の引数として項に持つ
- `A | B` は union（または）、`A & B` は交差型（かつ）、`top` は真、`bot` は偽
- 大文字の名前の定数は、固定した型の変数

変数は 2 種類ある。`flexFrom` 以上の番号は単一化で決めてよい変数、それより下は固定した変数。
-/
namespace UDep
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
  isRule : Bool := true
  names : List String := []

structure DataDef where
  name : String
  params : Nat
  /-- 選択肢。構成子の形 `succ[nat]` か、型 `even`。変数は引数 `0 .. params-1`。 -/
  alts : List Term := []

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

def M.orElse (a b : M α) : M α := fun s => a s ++ b s
def M.choose (xs : List α) : M α := fun s => xs.map (·, s)

/-! ## 型の形 -/

inductive Shape where
  | union (a b : Term)
  | inter (a b : Term)
  | top
  | bot
  | data (d : DataDef) (args : List Term)
  | fam (name : String) (args : List Term)
  /-- 構成子の形（値の型の中）か、固定した型の変数（大文字の定数）。 -/
  | con (l : Label) (args : List Term)
  | var (x : Nat)

def shape (env : Env) : Term → Shape
  | .var x => .var x
  | .node _ (.mix "_|_") [a, b] => .union a b
  | .node _ (.mix "_&_") [a, b] => .inter a b
  | .node _ (.sym "top") [] => .top
  | .node _ (.sym "bot") [] => .bot
  | .node _ l@(.sym n) as =>
    match env.datas.find? (·.name == n) with
    | some d => if d.params == as.length then .data d as else .con l as
    | none => if env.fams.any (·.name == n) then .fam n as else .con l as
  | .node _ l as => .con l as

def mkUnion (ts : List Term) : Term :=
  match ts.reverse with
  | [] => .node none (.sym "bot") []
  | t :: rest => rest.foldl (fun acc a => .node none (.mix "_|_") [a, acc]) t

def mkInter (ts : List Term) : Term :=
  match ts with
  | [] => .node none (.sym "top") []
  | t :: ts => ts.foldl (fun a b => .node none (.mix "_&_") [a, b]) t

def unfold (d : DataDef) (args : List Term) : Term :=
  (mkUnion d.alts).sub fun i => args.getD i (.var i)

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

/-! ## 型の検査と補完 -/

/-- `pat` は、変数に型を付けてよい（節の頭や問い合わせ）。`body` は、変数はもう型を持つ。 -/
inductive Mode where
  | pat
  | body
  deriving BEq

def typeOf? (s : St) (x : Nat) : Option Term :=
  match s.Γ.filter (·.1 == x) with
  | [] => none
  | ts => some (mkInter (ts.map (·.2)))

/-! ## 述語の型（高階の述語の引数）

`F : (A, B -> C)` の型は、`A`、`B` を入力に `C` を出力にする、型を書いた述語。値は述語の名前か、
入力の先頭を渡した形（`plus[N]`）。データの中には書けない（述語の型の引数にだけ書ける）。 -/

partial def termCommas : Term → List Term
  | .node _ (.mix "_,_") [a, b] => a :: termCommas b
  | t => [t]

def arrowOf? : Term → Option (List Term × List Term)
  | .node _ (.mix "_->_") [i, o] => some (termCommas i, termCommas o)
  | _ => none

/-- 変数 `x` が型 `T` に入るか。`pat` なら型を足す（複数あれば交差型）。 -/
def typeVar (env : Env) (mode : Mode) (x : Nat) (T : Term) : M Unit := do
  let s ← M.get
  match mode, typeOf? s x with
  | .pat, none => M.set { s with Γ := s.Γ ++ [(x, T)] }
  -- 型がもうあれば、単一化できるならする（型の変数をつなぐ）。できなければ交差型にする
  | .pat, some A => match unifySt s A T with
    | some s' => M.set s'
    | none => M.set { s with Γ := s.Γ ++ [(x, T)] }
  -- 述語の型は、同じ型の時だけ（入力と出力で向きが違うので）
  | .body, some A => if (arrowOf? T).isSome then unify A T else sub env 40 [] A T
  | .body, none => M.fail

/-- 項 `t` が型 `T` に入るか。判断の構成子に暗黙の引数を補った項を返す。解はいくつもありうる。 -/
partial def check (env : Env) (mode : Mode) (fuel : Nat) (t T : Term) : M Term := do
  if fuel == 0 then M.fail else
  let s ← M.get
  let go := check env mode (fuel - 1)
  match walk s.σ t with
  | .var x => typeVar env mode x T; return .var x
  | t@(.node sp l args) =>
    match arrowOf? (walk s.σ T) with
    | some (ai, ao) =>
      -- 述語の名前か、入力の先頭を渡した形。渡す述語の残りの引数の型は、述語の型の各々と同じ
      let .sym f := l | M.fail
      let n := args.length + ai.length + ao.length
      let some q := env.sigs.find? (fun q =>
          (q.name == f || q.name == s!"{f}/{n}") && q.ins.length + q.outs.length == n) | M.fail
      -- 暗黙の引数のある述語は、実行の時に補えないので渡せない（まだ）
      unless q.impl.isEmpty && args.length ≤ q.ins.length do M.fail
      let rest := (q.ins ++ q.outs).drop args.length
      let restBs := rest.filterMap (·.binder)
      unless rest.all (fun a => a.ty.vars.all (!restBs.contains ·)) do M.fail
      let r ← fresh q.nvars
      for (a, u) in q.ins.zip args do
        if let some b := a.binder then unify (r (.var b)) u
      let args' ← (args.zip q.ins).mapM fun (u, a) => go u (r a.ty)
      for (a, A) in rest.zip (ai ++ ao) do unify (r a.ty) A
      return .node sp (.sym q.name) args'
    | none =>
    match shape env (walk s.σ T) with
    | .union a b => M.orElse (go t a) (go t b)
    | .inter a b => do let t' ← go t a; discard (go t b); return t'
    | .top => if mode == .pat then M.fail else (do
        let args' ← args.mapM fun u => go u (.node none (.sym "top") [])
        return .node sp l args')
    | .bot => M.fail
    | .var y =>
      -- まだ決まっていない型: その構成子を持つ値の型か判断の型を当てる
      if y < s.flexFrom then M.fail else
      let n := match l with | .sym n => n | _ => ""
      let ds := env.datas.filter fun d => d.alts.any fun a => match a with
        | .node _ l' as => l' == l && as.length == args.length
        | _ => false
      let fs := (env.ktor? n).toList.filterMap fun k => symName k.result
      let cands : List (String × Nat) :=
        ds.map (fun d => (d.name, d.params)) ++
        fs.filterMap fun f => (env.fams.find? (·.name == f)).map fun fd => (f, fd.idx.length)
      let (name, k) ← M.choose cands
      let vs ← newVars k
      unify (.var y) (.node none (.sym name) vs)
      go t (.var y)
    | .data d as => go t (unfold d as)
    | .con l' Ts =>
      if l == l' && args.length == Ts.length then
        return .node sp l (← (args.zip Ts).mapM fun (u, U) => go u U)
      else M.fail
    | .fam f _ =>
      let some n := (match l with | .sym n => some n | _ => none) | M.fail
      let some k := env.ktor? n | M.fail
      unless symName k.result == some f do M.fail
      let full := args.length == k.nimpl + k.args.length
      unless full || args.length == k.args.length do M.fail
      let r ← fresh k.nall
      unify (r k.result) (walk s.σ T)
      let impl := (List.range k.nimpl).map fun i => r (.var i)
      if full then (impl.zip args).forM fun (a, b) => unify a b
      let expl := if full then args.drop k.nimpl else args
      let expl' ← (expl.zip (k.args.map r)).mapM fun (a, A) => go a A
      -- 暗黙の引数（索引の値）にも型を付ける
      (impl.zip (k.implTypes.map r)).forM fun (a, A) => discard (go a A)
      return .node sp l (impl ++ expl')

/-- 型が正しいか。索引に型を付ける（`pat` なら索引の変数に型が付く）。 -/
partial def wfType (env : Env) (mode : Mode) (T : Term) : M Unit := do
  let s ← M.get
  if let some (ai, ao) := arrowOf? (walk s.σ T) then
    (ai ++ ao).forM (wfType env mode)
    return
  match shape env (walk s.σ T) with
  | .var _ | .top | .bot => return ()
  | .union a b | .inter a b => wfType env mode a; wfType env mode b
  | .data d us => unless d.params == us.length do M.fail
                  us.forM (wfType env mode)
  | .fam n us =>
    let some f := env.fams.find? (·.name == n) | M.fail
    unless f.idx.length == us.length do M.fail
    let r ← fresh f.params
    (us.zip f.idx).forM fun (u, A) => discard (check env mode 60 u (r A))
  -- 固定した型の変数（大文字の名前の定数）
  | .con (.sym n) [] => unless Prolog.isVarName n do M.fail
  | .con .. => M.fail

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
    discard (check env .pat 60 (.var x) T)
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

end UDep
