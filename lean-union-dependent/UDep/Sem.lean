import UDep.Check

/-!
# 物差し: 型とプログラムの意味（定義だけ。検査器の正しさはまだ証明していない）

検査器が「証明できた」と言う述語は、何を満たすべきか。それを、検査器と別に、小さく定義する。

1. `Mem env t T`: 閉じた項 `t` が、閉じた型 `T` に入る。型を「項の集合」とみる
   - 値の型（`::=`）は、選択肢のどれかに入る項（帰納的なので、有限の項だけ）
   - 判断の型は、規則で作れる項。規則の変数（暗黙の引数）は項に入っているので、それで規則を写す
   - `A | B` はどちらかに入る、`A & B` は両方に入る、`top` はすべて、`bot` は何も入らない
2. `Derivable P g`: 閉じたゴール `g` が、プログラム `P` の節から導ける（最小のエルブラン模型）
3. `Valid env P p`: 述語 `p :: X : A -> Y : B` が証明であるとは、
   型の変数と暗黙の引数をどう閉じた値にしても、入力が型に入れば、導ける出力があり、その出力が型に入ること

`Valid` は宣言的な意味で、Prolog の深さ優先の探索が答えを見つけることまでは言っていない。

項の位置（`Span`）は意味に関わらないので、項の等しさは `Term.strip` した後で比べる。
-/
namespace UDep.Sem
open Prolog (Term)

def closed (t : Term) : Prop := t.ground = true

/-- 閉じた項 `t` が、閉じた型 `T` に入る。 -/
inductive Mem (env : Env) : Term → Term → Prop where
  | unionL : shape env T = .union A B → Mem env t A → Mem env t T
  | unionR : shape env T = .union A B → Mem env t B → Mem env t T
  | inter : shape env T = .inter A B → Mem env t A → Mem env t B → Mem env t T
  | top : shape env T = .top → closed t → Mem env t T
  | data : shape env T = .data d us → Mem env t (unfold d us) → Mem env t T
  /-- 値の型の中の、構成子の形 `succ[nat]`。 -/
  | con : shape env T = .con l Ts → ts.length = Ts.length →
      (∀ i (h : i < ts.length) (h' : i < Ts.length), Mem env ts[i] Ts[i]) →
      Mem env (.node sp l ts) T
  /-- 判断の型。規則 `k` を、項に入っている暗黙の引数で写すと `T` になり、前提と暗黙の引数が型に入る。
  型の引数（項に入らない変数）の値は `σ` が選ぶ。 -/
  | rule : shape env T = .fam f us → k ∈ env.ktors → symName k.result = some f →
      args.length = k.nimpl + k.args.length → k.implTypes.length = k.nimpl →
      (∀ i (h : i < k.nimpl) (h' : i < args.length), (σ i).strip = args[i].strip) →
      (k.result.sub σ).strip = T.strip →
      (∀ i (h : i < k.args.length) (h' : k.nimpl + i < args.length),
        Mem env args[k.nimpl + i] (k.args[i].sub σ)) →
      (∀ i (h : i < k.nimpl) (h' : i < args.length) (h'' : i < k.implTypes.length),
        Mem env args[i] (k.implTypes[i].sub σ)) →
      Mem env (.node sp (.sym k.name) args) T

/-- 閉じたゴール `g` が、節から導ける。`call[f[as..], more..]` は `f[as.., more..]`（Prolog の call）。 -/
inductive Derivable (P : Prolog.Program) : Term → Prop where
  | step : c ∈ P → (∀ v, closed (θ v)) → (c.head.sub θ).strip = g.strip →
      (∀ b ∈ c.body, Derivable P (b.sub θ)) → Derivable P g
  | call {sp sp' : Option Mixfix.Span} {l : Mixfix.Label} {as more : List Term} :
      Derivable P (.node none l (as ++ more)) →
      Derivable P (.node sp (.sym "call") (.node sp' l as :: more))

/-- 述語の型の変数を閉じた値にする写し `σ` で、束縛の名前 `b` が値 `t` を指す。 -/
def binds (σ : Nat → Term) (a : Arg) (t : Term) : Prop :=
  ∀ b, a.binder = some b → (σ b).strip = t.strip


def top : Term := .node none (.sym "top") []

/-- 意味で使う入力の型。述語の型の引数は、値としては `top`（値の条件は `PredOK`）。 -/
def semTy (a : Arg) : Term := if (predTy? a.ty).isSome then top else a.ty

/-- 述語 `p` が、型の変数の値 `σ` と入力 `xs` について、証明になっている（`extra` は追加の仮定）。 -/
def ValidWith (env : Env) (P : Prolog.Program) (p : Sig) (σ : Nat → Term) (xs : List Term)
    (extra : Prop) : Prop :=
    (∀ v, closed (σ v)) → (∀ x ∈ xs, closed x) → xs.length = p.ins.length →
    (∀ i (h : i < p.ins.length) (h' : i < xs.length), binds σ p.ins[i] xs[i]) →
    (∀ i (h : i < p.ins.length) (h' : i < xs.length), Mem env xs[i] ((semTy p.ins[i]).sub σ)) →
    (∀ i (h : i < p.impl.length) (h' : i < p.implTypes.length),
      Mem env (σ p.impl[i]) (p.implTypes[i].sub σ)) →
    extra →
    ∃ (ys : List Term) (σ' : Nat → Term),
      ys.length = p.outs.length ∧ (∀ v, closed (σ' v)) ∧
      -- 出力の名前だけを決め直す（入力と暗黙の引数の値は同じ）
      (∀ v, (p.outs.all fun a => a.binder != some v) → σ' v = σ v) ∧
      (∀ i (h : i < p.outs.length) (h' : i < ys.length), binds σ' p.outs[i] ys[i]) ∧
      (∀ i (h : i < p.outs.length) (h' : i < ys.length), Mem env ys[i] (p.outs[i].ty.sub σ')) ∧
      Derivable P (.node none (.sym p.name) (p.impl.map σ ++ xs ++ ys))

/-- 述語の型 `pt` を、`call[F, ..]` という述語の型として読む。`F` の値は暗黙の引数 `b`。 -/
def predSig (b : Nat) (pt : PredTy) : Sig :=
  let arg : Option Term × Term → Arg := fun (v, t) =>
    { binder := v.bind fun | .var x => some x | _ => none, ty := t }
  { name := "call", nvars := 0, names := [], ins := pt.ins.map arg, outs := pt.outs.map arg,
    impl := [b], implTypes := [top] }

/-- 述語の型の、局所でない変数（外の述語の型の変数）。 -/
def predOuter (pt : PredTy) : List Nat :=
  let locals := pt.locals.filterMap fun | .var x => some x | _ => none
  ((pt.ins ++ pt.outs).flatMap fun (v, t) => v.toList.flatMap Term.vars ++ t.vars).filter
    (!locals.contains ·)

/-- 述語の型に出てくる変数（名前、型、局所の変数）。 -/
def ptVars (pt : PredTy) : List Nat :=
  ((pt.ins ++ pt.outs).flatMap fun (v, t) => v.toList.flatMap Term.vars ++ t.vars).eraseDups

/-- 述語の型 `call[b, ..]` に出てくる変数。これ以外の変数（拡張の変数）は、渡す所で自由に使える。 -/
def predVars (b : Nat) (pt : PredTy) : List Nat := b :: ptVars pt

/-- 外の変数は `ρ`、ほかは `η` で写す。 -/
def extS (pt : PredTy) (ρ η : Nat → Term) (u : Nat) : Term := if u ∈ predOuter pt then ρ u else η u

/-- 一階の述語の型（入力に述語を取らない）。 -/
def FOPred (pt : PredTy) : Prop := ∀ a ∈ pt.ins, predTy? a.2 = none

/-- 値 `t` は、述語の型 `pt` の、何も仮定しない証明である: 局所の変数をどう決めても、
`call[t, 入力.., 出力..]` について述語として証明になっている。 -/
def PredOK1 (env : Env) (P : Prolog.Program) (t : Term) (b : Nat) (pt : PredTy) (σ : Nat → Term) : Prop :=
  ∀ σ' : Nat → Term, (∀ v ∈ predOuter pt, (σ' v).strip = (σ v).strip) → (σ' b).strip = t.strip →
    ∀ xs, ValidWith env P (predSig b pt) σ' xs True

/-- 述語 `p` の、一階の述語の型の入力には、何も仮定しない証明が渡されている。 -/
def PredsOK1 (env : Env) (P : Prolog.Program) (p : Sig) (σ : Nat → Term) (xs : List Term) : Prop :=
  ∀ i (h : i < p.ins.length) (h' : i < xs.length) pt b, predTy? p.ins[i].ty = some pt → FOPred pt →
    p.ins[i].binder = some b → PredOK1 env P xs[i] b pt σ

/-- 値 `t` は、型の変数の値 `σ` のもとで、述語の型 `pt` の証明である: 局所の変数をどう決めても、
`call[t, 入力.., 出力..]` について、受け取る（一階の）述語が証明なら、述語として証明になっている。 -/
def PredOK (env : Env) (P : Prolog.Program) (t : Term) (b : Nat) (pt : PredTy) (σ : Nat → Term) : Prop :=
  ∀ σ' : Nat → Term, (∀ v ∈ predOuter pt, (σ' v).strip = (σ v).strip) → (σ' b).strip = t.strip →
    ∀ xs, ValidWith env P (predSig b pt) σ' xs (PredsOK1 env P (predSig b pt) σ' xs)

/-- 述語 `p` の、述語の型の入力には、証明が渡されている。 -/
def PredsOK (env : Env) (P : Prolog.Program) (p : Sig) (σ : Nat → Term) (xs : List Term) : Prop :=
  ∀ i (h : i < p.ins.length) (h' : i < xs.length) pt b, predTy? p.ins[i].ty = some pt →
    p.ins[i].binder = some b → PredOK env P xs[i] b pt σ

/-- 述語 `p` が、型の変数の値 `σ` と入力 `xs` について、証明になっている。 -/
def ValidAt (env : Env) (P : Prolog.Program) (p : Sig) (σ : Nat → Term) (xs : List Term) : Prop :=
  ValidWith env P p σ xs (PredsOK env P p σ xs)

/-- 述語 `p` が証明である。`P` は実行するプログラム（規則の節と、補った証明の節）。 -/
def Valid (env : Env) (P : Prolog.Program) (p : Sig) : Prop :=
  ∀ (σ : Nat → Term) (xs : List Term), ValidAt env P p σ xs

/-! ## 実行できる近似（テスト用）

`memB` は `Mem` を、深さを決めて調べる。判断の型の、型の引数は `top` にする（`Mem.rule` の `σ` の選び方の 1 つ）。
`memB` が `true` なら `Mem` が成り立つ（`UDepProofs/MemB.lean` の `memB_sound`）。 -/


def memB (env : Env) : Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, t, T =>
    match shape env T with
    | .union a b => memB env fuel t a || memB env fuel t b
    | .inter a b => memB env fuel t a && memB env fuel t b
    | .top => t.ground
    | .bot | .var _ => false
    | .data d us => memB env fuel t (unfold d us)
    | .con l Ts =>
      match t with
      | .node _ l' ts => decide (l' = l) && decide (ts.length = Ts.length) &&
          (ts.zip Ts).all fun p => memB env fuel p.1 p.2
      | .var _ => false
    | .fam f _ =>
      match t with
      | .node _ (.sym c) args =>
        match env.ktor? c with
        | none => false
        | some k =>
          let σ : Nat → Term := fun i => if i < k.nimpl then args.getD i top else top
          decide (symName k.result = some f) && decide (args.length = k.nimpl + k.args.length) &&
          decide (k.implTypes.length = k.nimpl) &&
          (k.result.sub σ).same T &&
          ((args.drop k.nimpl).zip (k.args.map (·.sub σ))).all (fun p => memB env fuel p.1 p.2) &&
          ((args.take k.nimpl).zip (k.implTypes.map (·.sub σ))).all (fun p => memB env fuel p.1 p.2)
      | _ => false

instance : BEq Term := ⟨Term.same⟩

/-- 型に入る閉じた項を、深さ `fuel` まで並べる（値の型だけ。判断の型は並べない）。 -/
def enum (env : Env) : Nat → Term → List Term
  | 0, _ => []
  | fuel + 1, T =>
    match shape env T with
    | .union a b => (enum env fuel a ++ enum env fuel b).eraseDups
    | .inter a b => (enum env fuel a).filter fun t => memB env 50 t b
    | .data d us => enum env fuel (unfold d us)
    | .con l Ts =>
      let argss := Ts.foldr (init := [[]]) fun U acc =>
        (enum env fuel U).flatMap fun u => acc.map (u :: ·)
      argss.map (.node none l ·)
    | _ => []

/-- 述語 `p` を、並べた入力で実行し、`Valid` の結論（出力があり、型に入る）を確かめる。
型の変数は `nat`（なければ `top`）にする。暗黙の入力のある述語は、まだ調べない。
返すのは、確かめた入力の数と、反例の説明。 -/
def testValid (env : Env) (P : Prolog.Program) (ops : Mixfix.Ops) (p : Sig) (depth : Nat := 13) :
    Nat × List String := Id.run do
  if !p.impl.isEmpty then return (0, [])
  let tyVal : Term := if env.datas.any (·.name == "nat") then .node none (.sym "nat") [] else top
  let base : Nat → Term := fun _ => tyVal
  let inputs := p.ins.foldr (init := [[]]) fun a acc =>
    (enum env depth (a.ty.sub base)).flatMap fun x => acc.map (x :: ·)
  let mut bad : List String := []
  let mut n := 0
  for xs in inputs do
    -- 入力の名前を値にする（型が前の入力に依存してよい）
    let σ : Nat → Term := fun v =>
      match (p.ins.zip xs).find? (fun (a, _) => a.binder == some v) with
      | some (_, x) => x
      | none => base v
    unless (p.ins.zip xs).all (fun (a, x) => memB env 50 x (a.ty.sub σ)) do continue
    n := n + 1
    let outs := (List.range p.outs.length).map Term.var
    let goal := Term.node none (.sym p.name) (xs ++ outs)
    let names := (List.range p.outs.length).map fun i => s!"Y{i}"
    let r := Prolog.runQuery P { goal, names } 1 100000
    let shown := ", ".intercalate (xs.map fun x => Prolog.show' ops (hide env x))
    match r.answers.head? with
    | none => bad := bad ++ [s!"{p.name}[{shown}]: 答えがない"]
    | some (_, ys) =>
      let σ' : Nat → Term := fun v =>
        match (p.outs.zip ys).find? (fun (a, _) => a.binder == some v) with
        | some (_, y) => y
        | none => σ v
      for (a, y) in p.outs.zip ys do
        unless y.ground && memB env 50 y (a.ty.sub σ') do
          bad := bad ++ [s!"{p.name}[{shown}]: 出力 {Prolog.show' ops (hide env y)} が型 {Prolog.show' ops (a.ty.sub σ')} に入らない"]
  return (n, bad)

/-- 証明で前提にした環境の条件（`UDepProofs` の `WF` と `WFK`）を調べる。 -/
def wfB (env : Env) : Bool :=
  let lt (n : Nat) (t : Term) := t.vars.all (· < n)
  env.datas.all (fun d => lt d.params (mkUnion d.alts)) &&
  env.ktors.all (fun k => decide (k.nimpl ≤ k.nall) && lt k.nimpl k.result && k.args.all (lt k.nimpl) && k.implTypes.all (lt k.nall)) &&
  env.ktors.all (fun k => (env.ktors.filter (·.name == k.name)).length == 1)

end UDep.Sem
