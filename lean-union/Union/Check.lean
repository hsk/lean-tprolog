import Union.Type

/-!
# 節の型検査

節を左から読み、「値が決まった変数と、その型」を集める。

- 頭の入力の形から、変数の型が分かる
- ゴールの入力は、宣言した型に入っていないといけない。出力の形から、変数の型が分かる
- 頭の出力は、本体の後で宣言した型に入っていないといけない

型が付くのは値の決まった変数だけなので、モードの検査も兼ねる。
-/
namespace Union
open Mixfix (Label Span)
open Mixfix.Schema (Grammar Pat)
open Prolog (Term Clause)

/-- 述語の型。引数は、入力が先で出力が後。 -/
structure Sig where
  label : Label
  ins : List Pat
  outs : List Pat

def Sig.arity (s : Sig) : Nat := s.ins.length + s.outs.length

def findSig (sigs : List Sig) (l : Label) (n : Nat) : Option Sig :=
  sigs.find? fun s => decide (s.label = l) && s.arity == n

/-- 変数とその型。1 つの変数に複数あれば、どれも成り立つ。 -/
abbrev Env := List (Nat × Pat)

structure Err where
  msg : String
  /-- 問題の項。 -/
  term : Term
  expected : Option Pat := none
  /-- `term` が変数のとき、分かっている型。 -/
  actual : Option Pat := none

def intType : Pat := .node () (.sym "int") []
def atomType : Pat := .node () (.sym "atom") []

/-- 式 `e` は型 `T` に入る。 -/
def has (g : Grammar) (Γ : Env) (T : Pat) : Term → Bool
  | .var x => Γ.any fun p => p.1 == x && subtype g p.2 T
  | .node _ l as => (shapesOf g T).any fun
    | .int => as.isEmpty && match l with | .sym n => n.toInt?.isSome | _ => false
    | .atom => as.isEmpty && match l with | .sym n => n.toInt?.isNone | _ => false
    | .node l' Ts => decide (l = l') && Ts.length == as.length &&
        (Ts.zip as.attach).all fun p => has g Γ p.1 p.2.1
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem p.2.2
  simp +arith
  omega

def hasAll (g : Grammar) (Γ : Env) (Ts : List Pat) (es : List Term) : Bool :=
  Ts.length == es.length && (Ts.zip es).all fun p => has g Γ p.1 p.2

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
      let one (Ts : List Pat) : Except Err Env :=
        (Ts.zip as.attach).foldlM (fun Γ p => bind g Γ p.1 p.2.1) Γ
      match (shapesOf g T).filterMap (fun
          | .node l' Ts => if l' = l ∧ Ts.length = as.length then some Ts else none
          | _ => none) with
      | [] => throw { msg := "この型の値には、ならない形です", term := .node sp l as, expected := some T }
      | Ts :: rest => do
        -- 同じ形が複数あれば、どれでも成り立つ型にする
        rest.foldlM (fun acc Us => return join g acc (← one Us)) (← one Ts)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem p.2.2
  simp +arith
  omega

def bindAll (g : Grammar) (Γ : Env) (Ts : List Pat) (es : List Term) : Except Err Env :=
  (Ts.zip es).foldlM (fun Γ p => bind g Γ p.1 p.2) Γ

/-- 式そのものから分かる型。値の決まっていない変数があれば `none`。 -/
def synth (g : Grammar) (Γ : Env) : Term → Option Pat
  | .var x => Γ.lookup x
  | .node _ l as =>
    if as.isEmpty then
      match l with
      | .sym n => if (g.lookup n).isSome || n == "int" || n == "atom" then none
                  else some (.node () l [])
      | _ => some (.node () l [])
    else if l = .mix "_|_" then none else do
      let Ts ← as.attach.mapM fun a => synth g Γ a.1
      some (.node () l Ts)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem a.2
  simp +arith
  omega

def bound (Γ : Env) (t : Term) : Except Err Unit :=
  if t.vars.all fun x => Γ.any (·.1 == x) then pure ()
  else throw { msg := "値が決まる前の変数を使っています", term := t }

def intVars (g : Grammar) (Γ : Env) (t : Term) : Except Err Unit :=
  t.vars.forM fun x => requireHas g Γ intType (.var x) "整数の計算に使えるのは int だけです"

/-- ゴール `b` を実行した後で分かる型。 -/
def flow (g : Grammar) (sigs : List Sig) (Γ : Env) : Term → Except Err Env
  | .var x => throw { msg := "ゴールに変数は書けません", term := .var x }
  | .node _ (.mix "_,_") [a, b] => do flow g sigs (← flow g sigs Γ a) b
  | .node _ (.mix "_|_") [a, b] => do
    return join g (← flow g sigs Γ a) (← flow g sigs Γ b)
  | .node _ (.mix "_=_") [a, b] =>
    match synth g Γ a, synth g Γ b with
    | some T, _ => bind g Γ T b
    | none, some T => bind g Γ T a
    | none, none => throw { msg := "'=' のどちら側も、型が分かりません", term := a }
  | .node _ (.mix "_is_") [a, e] => do
    intVars g Γ e
    match a with
    | .var _ => bind g Γ intType a
    | _ => requireHas g Γ intType a "'is' の左は int です"; return Γ
  | .node _ (.mix "when_then_else_") [c, t, e] => do
    let x ← flow g sigs (← flow g sigs Γ c) t
    let y ← flow g sigs Γ e
    return join g x y
  | .node _ (.sym "integer") [a] => do
    bound Γ a
    match a with
    | .var x => return (x, intType) :: Γ
    | _ => return Γ
  | .node _ (.sym "atom") [a] => do
    bound Γ a
    match a with
    | .var x => return (x, atomType) :: Γ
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
          (s.ins.zip as).forM fun p => requireHas g Γ p.1 p.2 "入力の型が合いません"
          bindAll g Γ s.outs (as.drop s.ins.length)

def checkClause (g : Grammar) (sigs : List Sig) (c : Clause) : Except Err Unit := do
  let .node _ l as := c.head | throw { msg := "節の頭にできません", term := c.head }
  if Prolog.isBuiltin c.head then throw { msg := "組み込みは定義できません", term := c.head }
  let some s := findSig sigs l as.length
    | throw { msg := "述語の型の宣言がありません", term := c.head }
  let Γ ← bindAll g [] s.ins (as.take s.ins.length)
  let Γ ← c.body.foldlM (flow g sigs) Γ
  (s.outs.zip (as.drop s.ins.length)).forM fun p =>
    requireHas g Γ p.1 p.2 "頭の出力の型が合いません"

/-- 宣言そのものの検査: 組み込みに型を付けない。`int` と `atom` は定義し直さない。 -/
def declOk (g : Grammar) (sigs : List Sig) : Bool :=
  (g.lookup "int").isNone && (g.lookup "atom").isNone && sigs.all fun s =>
    !Prolog.isBuiltin (.node none s.label (List.replicate s.arity (.var 0)))

end Union
