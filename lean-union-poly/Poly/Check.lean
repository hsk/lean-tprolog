import Poly.Type

/-!
# 節の型検査

節を左から読み、「値が決まった変数と、その型」を集める。型が付くのは値の決まった変数だけなので、
モードの検査も兼ねる。

多相の述語の節は、型変数を中身の分からない型として調べる。呼ぶ側では、型変数に当てはめる型を
推測して（`infer`、信用しない）、当てはめた後の型で入力を確かめる。
-/
namespace Poly
open Mixfix (Label Span)
open Prolog (Term Clause)

/-- 述語の型。引数ごとに、入力か（`true`）と型。 -/
structure Sig where
  label : Label
  args : List (Bool × Pat)

def findSig (sigs : List Sig) (l : Label) (n : Nat) : Option Sig :=
  sigs.find? fun s => decide (s.label = l) && s.args.length == n

/-- 入力（`input = true`）か出力の引数を、型と組にする。 -/
def pick {α} (modes : List (Bool × Pat)) (input : Bool) (args : List α) : List (Pat × α) :=
  (modes.zip args).filterMap fun p => if p.1.1 == input then some (p.1.2, p.2) else none

/-- 変数とその型。1 つの変数に複数あれば、どれも成り立つ。 -/
abbrev Env := List (Nat × Pat)

structure Err where
  msg : String
  /-- 問題の項。 -/
  term : Term
  expected : Option Pat := none
  /-- `term` が変数のとき、分かっている型。 -/
  actual : Option Pat := none

/-- 式 `e` は型 `T` に入る。 -/
def has (g : Grammar) (Γ : Env) (T : Pat) : Term → Bool
  | .var x => Γ.any fun p => p.1 == x && subtype g p.2 T
  | .node _ l as => ((shapesOf g T).getD []).any fun
    | .int => (g.get "int").isNone && as.isEmpty && match l with | .sym n => n.toInt?.isSome | _ => false
    | .atom => (g.get "atom").isNone && as.isEmpty && match l with | .sym n => n.toInt?.isNone | _ => false
    | .tvar _ => false
    | .node l' Ts => decide (l = l') && isCtor g l' Ts.length && Ts.length == as.length &&
        (Ts.zip as.attach).all fun p => has g Γ p.1 p.2.1
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem p.2.2
  simp +arith
  omega

def requireHas (g : Grammar) (Γ : Env) (T : Pat) (e : Term) (msg : String) : Except Err Unit :=
  if has g Γ T e then pure ()
  else throw { msg, term := e, expected := some T,
               actual := match e with | .var x => Γ.lookup x | _ => none }

/-- 二つの分かれ道の後で成り立つ型。両方で分かる変数だけが残り、型は合わせたものになる。 -/
def join (g : Grammar) (x y : Env) : Env :=
  x.filterMap fun p => y.findSome? fun q =>
    if q.1 = p.1 then
      if subtype g p.2 q.2 then some (p.1, q.2)
      else if subtype g q.2 p.2 then some p else some (p.1, orType p.2 q.2)
    else none

/-- 型 `T` の値を、形 `pat` で受ける。変数の型が分かる。 -/
def bind (g : Grammar) (Γ : Env) (T : Pat) : Term → Except Err Env
  | .var x => pure (if has g Γ T (.var x) then Γ else (x, T) :: Γ)
  | .node sp l as =>
    if as.isEmpty then
      if has g Γ T (.node sp l []) then pure Γ
      else throw { msg := "この型の値には、ならない形です", term := .node sp l as, expected := some T }
    else
      match shapesOf g T with
      | none => throw { msg := "型の定義が循環しています", term := .node sp l as, expected := some T }
      | some S =>
        -- 型変数の値の中身は分からない
        if S.any (fun | .tvar _ => true | _ => false) then
          throw { msg := "型変数を含む型の値は、形で分けられません", term := .node sp l as, expected := some T }
        else
          let one (Ts : List Pat) : Except Err Env :=
            (Ts.zip as.attach).foldlM (fun Γ p => bind g Γ p.1 p.2.1) Γ
          match S.filterMap (fun
              | .node l' Ts => if l' = l ∧ Ts.length = as.length then some Ts else none
              | _ => none) with
          | [] => throw { msg := "この型の値には、ならない形です", term := .node sp l as, expected := some T }
          | Ts :: rest => do
            -- 同じ形が複数あれば、どれでも成り立つ型にする
            rest.foldlM (fun acc Us => return join g acc (← one Us)) (← one Ts)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem p.2.2
    simp +arith
    omega

def bindAll (g : Grammar) (Γ : Env) (es : List (Pat × Term)) : Except Err Env :=
  es.foldlM (fun Γ p => bind g Γ p.1 p.2) Γ

/-- 式そのものから分かる型。値の決まっていない変数があれば `none`。 -/
def synth (g : Grammar) (Γ : Env) : Term → Option Pat
  | .var x => Γ.lookup x
  | .node _ l as =>
    if isCtor g l as.length then do
      let Ts ← as.attach.mapM fun a => synth g Γ a.1
      some (.node () l Ts)
    else none
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem a.2
  simp +arith
  omega

/-! ## 型変数の推測（信用しない） -/

abbrev Inst := List (String × Pat)

def Inst.fn (σ : Inst) : String → Pat := fun a => (σ.lookup a).getD bottom

private def assign (g : Grammar) (σ : Inst) (a : String) (S : Pat) : Inst :=
  match σ.lookup a with
  | none => (a, S) :: σ
  | some T =>
    if subtype g S T then σ else if subtype g T S then (a, S) :: σ else (a, orType T S) :: σ

/-- 型 `S` の値を型 `T` で受けるとして、`T` の型変数を決める。 -/
partial def matchType (g : Grammar) (depth : Nat) (σ : Inst) : Pat → Pat → Inst
  | .node _ (.rule a) [], S => assign g σ a S
  | .node _ l Ts, .node u l' Ss =>
    if depth == 0 then σ
    else if l = l' ∧ Ts.length = Ss.length then
      (Ts.zip Ss).foldl (fun σ p => matchType g (depth - 1) σ p.1 p.2) σ
    else
      match shapesOf g (.node () l Ts), shapesOf g (.node u l' Ss) with
      | some xs, some ys =>
        xs.foldl (init := σ) fun σ x => ys.foldl (init := σ) fun σ y =>
          match x, y with
          | .node m As, .node m' Bs =>
            if m = m' ∧ As.length = Bs.length then
              (As.zip Bs).foldl (fun σ p => matchType g (depth - 1) σ p.1 p.2) σ
            else σ
          | .tvar a, .node m Bs => assign g σ a (.node () m Bs)
          | _, _ => σ
      | _, _ => σ

partial def infer (g : Grammar) (Γ : Env) (σ : Inst) (T : Pat) : Term → Inst
  | .var x =>
    match Γ.lookup x with
    | some S => matchType g 8 σ T S
    | none => σ
  | .node sp l es =>
    match T with
    | .node _ (.rule a) [] =>
      match synth g Γ (.node sp l es) with
      | some S => assign g σ a S
      | none => σ
    | _ =>
      ((shapesOf g T).getD []).foldl (init := σ) fun σ s =>
        match s with
        | .node l' Ts =>
          if l = l' ∧ Ts.length = es.length then
            (Ts.zip es).foldl (fun σ p => infer g Γ σ p.1 p.2) σ
          else σ
        | .tvar a =>
          match synth g Γ (.node sp l es) with
          | some S => assign g σ a S
          | none => σ
        | _ => σ

/-! ## ゴール -/

def bound (Γ : Env) (t : Term) : Except Err Unit :=
  if t.vars.all fun x => Γ.any (·.1 == x) then pure ()
  else throw { msg := "値が決まる前の変数を使っています", term := t }

def intVars (g : Grammar) (Γ : Env) (t : Term) : Except Err Unit :=
  t.vars.forM fun x => requireHas g Γ (leaf "int") (.var x) "整数の計算に使えるのは int だけです"

/-- ゴール `b` を実行した後で分かる型。 -/
def flow (g : Grammar) (sigs : List Sig) (Γ : Env) : Term → Except Err Env
  | .var x => throw { msg := "ゴールに変数は書けません", term := .var x }
  | .node _ (.mix "_,_") [a, b] => do flow g sigs (← flow g sigs Γ a) b
  | .node _ (.mix "_|_") [a, b] => do
    return join g (← flow g sigs Γ a) (← flow g sigs Γ b)
  | .node _ (.mix "_=_") [a, b] =>
    match synth g Γ a with
    | some T => bind g Γ T b
    | none =>
      match synth g Γ b with
      | some T => bind g Γ T a
      | none => throw { msg := "'=' のどちら側も、型が分かりません", term := a }
  | .node _ (.mix "_is_") [a, e] => do
    intVars g Γ e
    match a with
    | .var _ => bind g Γ (leaf "int") a
    | _ => requireHas g Γ (leaf "int") a "'is' の左は int です"; return Γ
  | .node _ (.mix "when_then_else_") [c, t, e] => do
    let x ← flow g sigs (← flow g sigs Γ c) t
    let y ← flow g sigs Γ e
    return join g x y
  | .node _ (.sym "integer") [a] => do
    bound Γ a
    match a with
    | .var x => return (x, leaf "int") :: Γ
    | _ => return Γ
  | .node _ (.sym "atom") [a] => do
    bound Γ a
    match a with
    | .var x => return (x, leaf "atom") :: Γ
    | _ => return Γ
  | .node sp l as =>
    let t : Term := .node sp l as
    match l, as with
    | .sym "true", [] | .sym "fail", [] | .sym "!", [] | .sym "nl", [] => pure Γ
    | .sym "write", [a] => do bound Γ a; return Γ
    | .mix "\\+_", [a] => do discard <| flow g sigs Γ a; return Γ
    -- `forall[C, A]`（`\+ (C, \+ A)`）。宣言のないときだけ組み込みとして扱い、新しい束縛は残さない
    | .sym "forall", [c, a] =>
      if (findSig sigs l as.length).isSome then call t
      else do discard <| flow g sigs (← flow g sigs Γ c) a; return Γ
    | _, _ =>
      match l, as with
      | .mix "_==_", [_, _] | .mix "_\\==_", [_, _] | .mix "_!=_", [_, _] => do bound Γ t; return Γ
      | _, _ =>
        match l, as with
        | .mix m, [_, _] =>
          if (Prolog.compare? m).isSome then do intVars g Γ t; return Γ
          else call t
        | _, _ => call t
termination_by t => sizeOf t
where
  call (t : Term) : Except Err Env :=
    match t with
    | .var _ => throw { msg := "ゴールに変数は書けません", term := t }
    | .node _ l as =>
      if Prolog.isBuiltin t then throw { msg := "この組み込みは、まだ型検査できません", term := t }
      else match findSig sigs l as.length with
        | none => throw { msg := "型の宣言がない述語を呼んでいます", term := t }
        | some s => do
          let ins := pick s.args true as
          let σ := (ins.foldl (fun σ p => infer g Γ σ p.1 p.2) ([] : Inst)).fn
          ins.forM fun p => requireHas g Γ (tsub σ p.1) p.2 "入力の型が合いません"
          bindAll g Γ ((pick s.args false as).map fun p => (tsub σ p.1, p.2))

def checkClause (g : Grammar) (sigs : List Sig) (c : Clause) : Except Err Unit :=
  match c.head with
  | .var _ => throw { msg := "節の頭にできません", term := c.head }
  | .node _ l as =>
    if Prolog.isBuiltin c.head then throw { msg := "組み込みは定義できません", term := c.head }
    else match findSig sigs l as.length with
      | none => throw { msg := "述語の型の宣言がありません", term := c.head }
      | some s => do
        let Γ ← bindAll g [] (pick s.args true as)
        let Γ ← c.body.foldlM (flow g sigs) Γ
        (pick s.args false as).forM fun p => requireHas g Γ p.1 p.2 "頭の出力の型が合いません"

/-- 宣言そのものの検査。 -/
def declOk (g : Grammar) (sigs : List Sig) : Bool :=
  (g.get "int").isNone && (g.get "atom").isNone && g.all (fun d => d.alts.all noTvar) &&
  sigs.all fun s =>
    !Prolog.isBuiltin (.node none s.label (List.replicate s.args.length (.var 0)))

end Poly
