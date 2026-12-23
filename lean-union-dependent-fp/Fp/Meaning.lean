import Prolog

/-! # 等式の意味（1 階の範囲）

「等式で書いた関数 `f` の、入力 `vs` での値は `v`」を、述語への翻訳と関係なく決める。翻訳の正しさは、これと比べて言う。

- 等式と `case` の場合は、上から順に試し、初めに合ったものを使う
- 値呼び。入力をすべて計算してから、関数を呼ぶ
- `let 形 = 式 in 式` は、場合が 1 つの `case`。`if` は、`true` と `false` の `case`
- 出力が 2 つ以上の関数は、組（`tup`）を返す

`evalF` は燃料を付けた評価器で、`Ev E e v` は「十分な燃料で、式 `e` の値が `v` になる」。燃料を増やしても値は変わらない
（`FpProofs/Meaning.lean` の `Ev.det`）。 -/
namespace Fp.Core
open Prolog (Term)

abbrev Env := List (String × Term)

inductive Pat where
  | wild
  | var (x : String)
  | con (l : String) (ps : List Pat)
  deriving Inhabited

mutual
/-- 式。変数は名前で、値を代入してから計算する。 -/
inductive CExp where
  | var (x : String)
  | val (t : Term)
  | con (l : String) (es : Exps)
  /-- 関数 `f`（述語としての名前）の呼び出し。 -/
  | call (f : String) (es : Exps)
  | case (e : CExp) (arms : Arms)
inductive Exps where
  | nil
  | cons (e : CExp) (es : Exps)
inductive Arms where
  | nil
  | cons (p : Pat) (e : CExp) (rest : Arms)
end

instance : Inhabited CExp := ⟨.var ""⟩

/-! ## 形と値を合わせる -/

mutual
/-- 形 `p` を値 `t` に合わせる。同じ名前が 2 度出れば、同じ値であること。 -/
def mtch (ρ : Env) : Pat → Term → Option Env
  | .wild, _ => some ρ
  | .var x, t => match ρ.lookup x with
    | some u => if u.same t then some ρ else none
    | none => some ((x, t) :: ρ)
  | .con l ps, .node _ l' ts => if l' = .sym l then mtchs ρ ps ts else none
  | .con .., .var _ => none
def mtchs (ρ : Env) : List Pat → List Term → Option Env
  | [], [] => some ρ
  | p :: ps, t :: ts => match mtch ρ p t with
    | some ρ' => mtchs ρ' ps ts
    | none => none
  | _, _ => none
end

mutual
def Pat.names : Pat → List String
  | .wild => []
  | .var x => [x]
  | .con _ ps => namesL ps
def namesL : List Pat → List String
  | [] => []
  | p :: ps => p.names ++ namesL ps
end

/-- 形で決まる名前は、外の値を隠す。 -/
def Env.hide (ρ : Env) (p : Pat) : Env := ρ.filter fun e => !p.names.contains e.1

mutual
/-- 変数に値を代入する。値の中に式の変数はないので、名前はぶつからない。 -/
def CExp.sub (ρ : Env) : CExp → CExp
  | .var x => match ρ.lookup x with
    | some t => .val t
    | none => .var x
  | .val t => .val t
  | .con l es => .con l (es.sub ρ)
  | .call f es => .call f (es.sub ρ)
  | .case e as => .case (e.sub ρ) (as.sub ρ)
def Exps.sub (ρ : Env) : Exps → Exps
  | .nil => .nil
  | .cons e es => .cons (e.sub ρ) (es.sub ρ)
def Arms.sub (ρ : Env) : Arms → Arms
  | .nil => .nil
  | .cons p e as => .cons p (e.sub (ρ.hide p)) (as.sub ρ)
end

/-- 上から順に試して、初めに合った場合の式。 -/
def Arms.first : Arms → Term → Option CExp
  | .nil, _ => none
  | .cons p e as, t => match mtch [] p t with
    | some ρ => some (e.sub ρ)
    | none => as.first t

/-- 値の組。1 つなら、その値。 -/
def tupT : List Term → Term
  | [t] => t
  | ts => .node none (.sym "#tup") ts

/-- 入力の列を、1 つの値とみる。等式の左も、同じ形の `Pat.con "#in"` にする。 -/
def inT (ts : List Term) : Term := .node none (.sym "#in") ts

/-- 関数。`eqs` は等式を上から順に並べたもの。 -/
structure FnDef where
  name : String
  arity : Nat
  outs : Nat
  eqs : Arms

abbrev Eqs := List FnDef

def Eqs.fn? (E : Eqs) (f : String) : Option FnDef := E.find? (·.name == f)

/-! ## 計算 -/

/-- 左から順に、すべて計算する。 -/
def Exps.evals (g : CExp → Option Term) : Exps → Option (List Term)
  | .nil => some []
  | .cons e es => match g e with
    | some t => match es.evals g with
      | some ts => some (t :: ts)
      | none => none
    | none => none

def evalF (E : Eqs) : Nat → CExp → Option Term
  | 0, _ => none
  | _ + 1, .var _ => none
  | _ + 1, .val t => some t
  | n + 1, .con l es => (es.evals (evalF E n)).map (.node none (.sym l))
  | n + 1, .call f es =>
    match es.evals (evalF E n), E.fn? f with
    | some ts, some d => (d.eqs.first (inT ts)).bind (evalF E n)
    | _, _ => none
  | n + 1, .case e as =>
    match evalF E n e with
    | some t => (as.first t).bind (evalF E n)
    | none => none

/-- 式 `e` の値は `v`。 -/
def Ev (E : Eqs) (e : CExp) (v : Term) : Prop := ∃ n, evalF E n e = some v

def vals : List Term → Exps
  | [] => .nil
  | t :: ts => .cons (.val t) (vals ts)

/-- 関数 `f` の、入力 `ts` での値は `v`。 -/
def App (E : Eqs) (f : String) (ts : List Term) (v : Term) : Prop := Ev E (.call f (vals ts)) v

end Fp.Core
