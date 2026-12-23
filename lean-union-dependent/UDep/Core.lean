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
  /-- `flexFrom` より下でも決めてよい変数（節の出力にだけ出てくる「ある」の変数）。 -/
  flexExtra : List Nat := []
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

def St.flex (s : St) (x : Nat) : Bool := x ≥ s.flexFrom || s.flexExtra.contains x

partial def unifySt (s : St) (a b : Term) : Option St :=
  let a := walk s.σ a
  let b := walk s.σ b
  let bind (x : Nat) (t : Term) : Option St :=
    if (resolve s.σ t).occurs x then none else some { s with σ := (x, t) :: s.σ }
  match a, b with
  | .var x, .var y =>
    if x == y then some s
    -- どちらも決めてよいなら、新しい方（番号の大きい方）を決める。名前のある変数を残すため
    else if s.flex x && s.flex y then (if x > y then bind x b else bind y a)
    else if s.flex x then bind x b
    else if s.flex y then bind y a
    else none
  | .var x, _ => if s.flex x then bind x b else none
  | _, .var y => if s.flex y then bind y a else none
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

/-- 頭の注釈 `(u : 型)` を外す。 -/
partial def stripAnn : Term → Term
  | .node _ (.mix "_:_") [u, _] => stripAnn u
  | .node sp l as => .node sp l (as.map stripAnn)
  | t => t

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
  -- 決まっていない型 `B` には、片側の型で足りなければ、union をそのまま当てる
  | .union a1 a2, .var y => M.orElse (do go a1 B; go a2 B) (if s.flex y then unify A B else M.fail)
  | .union a1 a2, _ => go a1 B; go a2 B
  | _, .inter b1 b2 => go A b1; go A b2
  | .inter a1 a2, _ => M.orElse (go a1 B) (go a2 B)
  | .var x, _ => if s.flex x then unify A B else M.fail
  | _, .var y => if s.flex y then unify A B else M.fail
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

`F : (N : nat -> even[N])` の型は、入力と出力を持つ、型を書いた述語。値は述語の名前か、
入力の先頭を渡した形（`plus[N]`）。データの中には書けない（述語の型の引数にだけ書ける）。
読み込みで `#pred[#vars[局所の変数..], #ins[#arg[名前, 型]..], #outs[..]]` の形に直す。
局所の変数は、この型の中だけに出てくる変数で「どの値についても」の意味（`N` や、`parity[M]` の `M`）。 -/

partial def termCommas : Term → List Term
  | .node _ (.mix "_,_") [a, b] => a :: termCommas b
  | t => [t]

structure PredTy where
  locals : List Term
  ins : List (Option Term × Term)
  outs : List (Option Term × Term)

def PredTy.toTerm (p : PredTy) : Term :=
  let arg : Option Term × Term → Term := fun (b, t) => match b with
    | some v => .node none (.sym "#arg") [v, t]
    | none => .node none (.sym "#arg") [t]
  .node none (.sym "#pred") [.node none (.sym "#vars") p.locals,
    .node none (.sym "#ins") (p.ins.map arg), .node none (.sym "#outs") (p.outs.map arg)]

/-- 述語の型の引数 `#arg[名前, 型]` か `#arg[型]`。 -/
def predArg : Term → Option (Option Term × Term)
  | .node _ _ [v, t] => some (some v, t)
  | .node _ _ [t] => some (none, t)
  | _ => none

def predTy? : Term → Option PredTy
  | .node _ (.sym "#pred") [.node _ _ ls, .node _ _ is, .node _ _ os] =>
    do return { locals := ls, ins := ← is.mapM predArg, outs := ← os.mapM predArg }
  | _ => none

/-- 局所の変数を、新しい変数にする。 -/
def PredTy.freshen (p : PredTy) (vs : List Term) : PredTy :=
  let m := p.locals.zip vs |>.filterMap fun (l, v) => match l with | .var x => some (x, v) | _ => none
  let f (t : Term) := t.sub fun x => (m.lookup x).getD (.var x)
  let g : Option Term × Term → Option Term × Term := fun (b, t) => (b.map f, f t)
  { locals := vs, ins := p.ins.map g, outs := p.outs.map g }

/-- 変数 `x` が型 `T` に入るか。`pat` なら型を足す（複数あれば交差型）。 -/
def typeVar (env : Env) (mode : Mode) (x : Nat) (T : Term) : M Unit := do
  let s ← M.get
  match mode, typeOf? s x with
  | .pat, none => M.set { s with Γ := s.Γ ++ [(x, T)] }
  -- 型がもうあれば、単一化できるならする（型の変数をつなぐ）。できなければ交差型にする
  | .pat, some A => match unifySt s A T with
    | some s' => M.set s'
    | none => M.set { s with Γ := s.Γ ++ [(x, T)] }
  -- 述語の型: 同じ型か、局所の変数がなければ部分型（入力は広げ、出力は狭める）
  | .body, some A => match predTy? (resolve s.σ A), predTy? (resolve s.σ T) with
    | some pa, some pb => match unifySt s A T with
      | some s' => M.set s'
      | none =>
        if !pa.locals.isEmpty || !pb.locals.isEmpty || pa.ins.length != pb.ins.length ||
            pa.outs.length != pb.outs.length then M.fail else do
        for ((ba, ta), (bb, tb)) in pa.ins.zip pb.ins ++ pa.outs.zip pb.outs do
          match ba, bb with
          | none, none => pure ()
          | some x, some y => unify x y
          | _, _ => M.fail
        for ((_, ta), (_, tb)) in pa.ins.zip pb.ins do sub env 40 [] tb ta
        for ((_, ta), (_, tb)) in pa.outs.zip pb.outs do sub env 40 [] ta tb
    | none, some _ => unify A T
    | _, _ => sub env 40 [] A T
  | .body, none => M.fail

/-- 述語の型 `pt` の値として渡す `l[args..]`（述語の名前か、入力の先頭を渡した形）の準備: 述語を探し、
型の変数を新しくし、残りの引数の型を述語の型の各々と同じにする。先に渡す引数の型は、呼ぶ側で調べる。 -/
def passPrep (env : Env) (l : Mixfix.Label) (args : List Term) (pt : PredTy) : M (Sig × (Term → Term)) := do
  let .sym f := l | M.fail
  let n := args.length + pt.ins.length + pt.outs.length
  let some q := env.sigs.find? (fun q =>
      (q.name == f || q.name == s!"{f}/{n}") && q.ins.length + q.outs.length == n) | M.fail
  unless args.length ≤ q.ins.length do M.fail
  let r ← fresh q.nvars
  for (a, u) in q.ins.zip args do
    if let some b := a.binder then unify (r (.var b)) u
  let rest := (q.ins ++ q.outs).drop args.length
  let nIn := q.ins.length - args.length
  for ((a, (pb, pT)), idx) in (rest.zip (pt.ins ++ pt.outs)).zip (List.range rest.length) do
    -- 入力は広げてよく、出力は狭めてよい（述語の型どうしは同じ時だけ）
    if (predTy? (r a.ty)).isSome || (predTy? pT).isSome then unify (r a.ty) pT
    else if idx < nIn then sub env 40 [] pT (r a.ty) else sub env 40 [] (r a.ty) pT
    match a.binder, pb with
    | some b, some v => unify (r (.var b)) v
    | some b, none => if rest.any (fun a' => a'.ty.vars.contains b) then M.fail
    | none, _ => pure ()
  return (q, r)

/-- 項の深さ。 -/
partial def tdepth : Term → Nat
  | .node _ _ as => 1 + as.foldl (fun m a => max m (tdepth a)) 0
  | .var _ => 0

/-- 検査の深さの上限: 項の深さに合わせる（1 段で、値の型を開く、union を分ける、構成子、と数段使う）。 -/
def fuelOf (t : Term) : Nat := 60 + 8 * tdepth t

/-- 項 `t` が型 `T` に入るか。判断の構成子に暗黙の引数を補った項を返す。解はいくつもありうる。 -/
partial def check (env : Env) (mode : Mode) (fuel : Nat) (t T : Term) : M Term := do
  if fuel == 0 then M.fail else
  let s ← M.get
  let go := check env mode (fuel - 1)
  match walk s.σ t with
  | .var x => typeVar env mode x T; return .var x
  | .node _ (.mix "_:_") [.var x, A] =>
    -- 変数への注釈 `(D1 : evalTo[E1, N1])`: 型を重ねて、索引に名前を付ける
    unify A T
    go (.var x) T
  | .node _ (.mix "_:_") [u, A] =>
    -- 注釈 `(l2z : lt2[z, s[N]])`: 索引の名前を節の変数とつなぐ。求める型が union でなければ、
    -- 注釈の型を先に重ねる（本体で、暗黙の引数が注釈からしか決まらない時のため）
    match shape env (walk s.σ T) with
    | .union .. =>
      let t1 ← go u A
      let t2 ← go u T
      unify t1 t2
      return t2
    | _ =>
      unify A T
      go u T
  | t@(.node sp l args) =>
    match predTy? (resolve s.σ T) with
    | some pt =>
      let (q, r) ← passPrep env l args pt
      let args' ← (args.zip q.ins).mapM fun (u, a) => go u (r a.ty)
      -- 一般性: 局所の変数は、互いに違う変数のままで、外の型と渡した引数に出てこない
      let s' ← M.get
      let locals := pt.locals.map (walk s'.σ)
      let some vs := locals.mapM (fun | .var v => some v | _ => none) | M.fail
      unless vs.eraseDups.length == vs.length do M.fail
      let localVars := pt.locals.filterMap fun | .var v => some v | _ => none
      let outer := (((resolve s.σ T).vars.filter (!localVars.contains ·)).map Term.var ++ args').map (resolve s'.σ)
      if outer.any (fun t => t.vars.any vs.contains) then M.fail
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
      if !s.flex y then M.fail else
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
  if let some pt := predTy? (resolve s.σ T) then
    for (b, A) in pt.ins ++ pt.outs do
      wfType env mode A
      if mode == .pat then
        if let some (.var v) := b.map (walk s.σ) then typeVar env .pat v A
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
    (us.zip f.idx).forM fun (u, A) => discard (check env mode (fuelOf u) u (r A))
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
    discard (check env .pat (fuelOf (.var x)) (.var x) T)
  propagate env (fuel - 1)

/-- 暗黙の引数を隠す（構成子の名前から（暗黙の引数の数、引数の数）を引く表で）。 -/
partial def hideWith (m : Std.HashMap String (Nat × Nat)) (t : Term) : Term :=
  go [] t
where
  /-- `path` は、通ってきた引数 1 つの節点。`s[s[…]]` の並びは再帰しないで下りる。 -/
  go (path : List (Option Mixfix.Span × Mixfix.Label)) : Term → Term
    | .node sp l as =>
      -- 隠す引数は変換しない（先に捨てる）
      let as := match l with
        | .sym n => match m[n]? with
          | some (i, k) => if as.length == i + k then as.drop i else as
          | none => as
        | _ => as
      match as with
      | [a] => go ((sp, l) :: path) a
      | as => up (.node sp l (as.map (go []))) path
    | t => up t path
  up (t : Term) : List (Option Mixfix.Span × Mixfix.Label) → Term
    | [] => t
    | (sp, l) :: path => up (.node sp l [t]) path

/-- 暗黙の引数を隠して表示するための変換。 -/
def hide (env : Env) : Term → Term :=
  -- 同じ名前が 2 つあれば、前の方（`find?` と同じ）
  let m := env.ktors.foldr (fun k m => m.insert k.name (k.nimpl, k.args.length)) {}
  hideWith m

end UDep
