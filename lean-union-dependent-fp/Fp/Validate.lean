import Fp.Meaning

/-! # 翻訳の検証器

翻訳（`Fp/Compile.lean`）は証明しない。できた節が等式の意味どおりであることを、節ごとに確かめる。

1. 節の頭の入力（変数を含む項）で、どの等式が使われるかを決める。前の等式は、変数がどんな値でも合わないこと
2. その右辺を、変数を残したまま計算する（`red`）。関数の呼び出しの値は、節の本体のゴールから読む
3. 計算の結果が、頭の出力と同じであること

途中の結果で場合を分ける補助の関数（`case1`）は、等式の側にはない。その意味は「残りの式の値」とする（`Aux`）。残りの式は
`findAux` が探すが、信じなくてよい。通れば、節から導ける答えは等式の値である（`FpProofs/Validate.lean` の `check_sound`）。 -/
namespace Fp.Core
open Prolog (Term)

/-- 補助の関数。入力が `args`（変数を含む形）の時の出力は、式 `res` の値。 -/
structure Aux where
  name : String
  args : List Term
  res : CExp
  outs : Nat

/-- 節の変数を、項に置き換える。 -/
def instT (θ : Nat → Term) (t : Term) : Term := (t.sub θ).strip

mutual
def CExp.inst (θ : Nat → Term) : CExp → CExp
  | .var x => .var x
  | .val t => .val (instT θ t)
  | .con l es => .con l (es.inst θ)
  | .call f es => .call f (es.inst θ)
  | .case e as => .case (e.inst θ) (as.inst θ)
def Exps.inst (θ : Nat → Term) : Exps → Exps
  | .nil => .nil
  | .cons e es => .cons (e.inst θ) (es.inst θ)
def Arms.inst (θ : Nat → Term) : Arms → Arms
  | .nil => .nil
  | .cons p e as => .cons p (e.inst θ) (as.inst θ)
end

mutual
/-- 変数がどんな値でも、形が合わない。 -/
def clash : Pat → Term → Bool
  | .con l ps, .node _ l' ts => decide (l' ≠ .sym l) || clashs ps ts
  | _, _ => false
def clashs : List Pat → List Term → Bool
  | [], [] => false
  | p :: ps, t :: ts => clash p t || clashs ps ts
  | _, _ => true
end

/-- 変数を含む値で、使われる場合が決まれば、その式。 -/
def Arms.sfirst : Arms → Term → Option CExp
  | .nil, _ => none
  | .cons p e as, t => match mtch [] p t with
    | some ρ => some (e.sub ρ)
    | none => if clash p t then as.sfirst t else none

/-- すべて計算が済んでいれば、その値。 -/
def Exps.vals? : Exps → Option (List Term)
  | .nil => some []
  | .cons (.val t) es => es.vals?.map (t :: ·)
  | .cons _ _ => none

def Exps.map (g : CExp → CExp) : Exps → Exps
  | .nil => .nil
  | .cons e es => .cons (g e) (es.map g)

/-- 本体のゴールから分かる、関数の値。 -/
structure Fact where
  fn : String
  ins : List Term
  out : Term

def factOf (E : Eqs) : Term → Option Fact
  | .node _ (.sym f) as => match E.fn? f with
    | some d => if as.length = d.arity + d.outs then some ⟨f, as.take d.arity, tupT (as.drop d.arity)⟩ else none
    | none => none
  | _ => none

/-- 変数を残したまま、できる所まで計算する。 -/
def red (G : List Fact) : Nat → CExp → CExp
  | 0, e => e
  | _ + 1, .var x => .var x
  | _ + 1, .val t => .val t
  | n + 1, .con l es =>
    let es' := es.map (red G n)
    match es'.vals? with
    | some ts => .val (.node none (.sym l) ts)
    | none => .con l es'
  | n + 1, .call f es =>
    let es' := es.map (red G n)
    match es'.vals? with
    | some ts => match G.find? fun g => decide (g.fn = f) && Term.same.sameList g.ins ts with
      | some g => .val g.out
      | none => .call f es'
    | none => .call f es'
  | n + 1, .case e as =>
    match red G n e with
    | .val t => match as.sfirst t with
      | some b => red G n b
      | none => .case (.val t) as
    | e' => .case e' as

mutual
def CExp.same : CExp → CExp → Bool
  | .var x, .var y => decide (x = y)
  | .val t, .val u => t.same u
  | .con l es, .con l' es' => decide (l = l') && es.same es'
  | .call f es, .call f' es' => decide (f = f') && es.same es'
  | .case e as, .case e' as' => e.same e' && as.same as'
  | _, _ => false
def Exps.same : Exps → Exps → Bool
  | .nil, .nil => true
  | .cons e es, .cons e' es' => e.same e' && es.same es'
  | _, _ => false
def Arms.same : Arms → Arms → Bool
  | .nil, .nil => true
  | .cons p e as, .cons p' e' as' => p.same p' && e.same e' && as.same as'
  | _, _ => false
def Pat.same : Pat → Pat → Bool
  | .wild, .wild => true
  | .var x, .var y => decide (x = y)
  | .con l ps, .con l' ps' => decide (l = l') && patsSame ps ps'
  | _, _ => false
def patsSame : List Pat → List Pat → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.same q && patsSame ps qs
  | _, _ => false
end

mutual
/-- 式の中の値に出てくる、節の変数。 -/
def CExp.tvars : CExp → List Nat
  | .var _ => []
  | .val t => t.vars
  | .con _ es | .call _ es => es.tvars
  | .case e as => e.tvars ++ as.tvars
def Exps.tvars : Exps → List Nat
  | .nil => []
  | .cons e es => e.tvars ++ es.tvars
def Arms.tvars : Arms → List Nat
  | .nil => []
  | .cons _ e as => e.tvars ++ as.tvars
end

mutual
/-- 式に、計算の途中の値がない（ソースの式）。 -/
def CExp.plain : CExp → Bool
  | .var _ => true
  | .val _ => false
  | .con _ es | .call _ es => es.plain
  | .case e as => e.plain && as.plain
def Exps.plain : Exps → Bool
  | .nil => true
  | .cons e es => e.plain && es.plain
def Arms.plain : Arms → Bool
  | .nil => true
  | .cons _ e as => e.plain && as.plain
end

/-! ## 補助の関数の入力を合わせる

変数の写しは見つけるだけで、合っていることは後で確かめる。 -/

mutual
def tmatch (m : List (Nat × Term)) : Term → Term → List (Nat × Term)
  | .var x, t => (x, t) :: m
  | .node _ _ as, .node _ _ bs => tmatchs m as bs
  | _, _ => m
def tmatchs (m : List (Nat × Term)) : List Term → List Term → List (Nat × Term)
  | a :: as, b :: bs => tmatchs (tmatch m a b) as bs
  | _, _ => m
end

def ofM (m : List (Nat × Term)) (v : Nat) : Term := (m.lookup v).getD (.var v)

/-- 入力 `args` に出てくる変数か。残りの式のほかの変数は、翻訳が使わないと見て落としたもので、値は何でもよい。 -/
def Aux.has (a : Aux) (v : Nat) : Bool := a.args.any fun t => t.vars.contains v

/-- 補助の関数 `a` を入力 `ts` で呼んだ時の意味の式。入力にない変数は `extra` で写す。 -/
def Aux.at (a : Aux) (extra : Nat → Term) (ts : List Term) : Option CExp :=
  let l := tmatchs [] a.args ts
  let m := fun v => if a.has v then ofM l v else extra v
  if Term.same.sameList (a.args.map (·.sub m)) ts then some (a.res.inst m) else none

def aux? (A : List Aux) (f : String) : Option Aux := A.find? (·.name == f)

/-! ## 節を確かめる -/

def fuel : Nat := 100000

/-- 節の変数はこれより小さい。落とした変数は、これより大きい番号にして、節の変数と区別する。 -/
def base : Nat := 1000000000

/-- 計算の結果 `r` の値が、出力 `os` になること。計算が終わっているか、残りの式が、本体の補助の関数の意味と同じ。 -/
def endB (A : List Aux) (body : List Term) (r : CExp) (os : List Term) : Bool :=
  (match r with | .val t => t.same (tupT os) | _ => false) ||
  body.any fun
    | .node _ (.sym f) as => match aux? A f with
      | some a => decide (as.length = a.args.length + a.outs) && (tupT (as.drop a.args.length)).same (tupT os) &&
          (match a.at .var (as.take a.args.length) with
            | some e => e.same r
            | none => false)
      | none => false
    | _ => false

/-- 頭の入力で決まる、計算する式。 -/
def start (E : Eqs) (A : List Aux) (f : String) (as : List Term) : Option (CExp × List Term) :=
  match E.fn? f with
  | some d => if as.length = d.arity + d.outs then
      (d.eqs.sfirst (inT (as.take d.arity))).map (·, as.drop d.arity) else none
  | none => match aux? A f with
    | some a => if as.length = a.args.length + a.outs then
        (a.at (fun v => .var (v + base)) (as.take a.args.length)).map (·, as.drop a.args.length) else none
    | none => none

def known (E : Eqs) (A : List Aux) (f : String) : Bool := (E.fn? f).isSome || (aux? A f).isSome

def clauseB (E : Eqs) (A : List Aux) (c : Prolog.Clause) : Bool :=
  match c.head with
  | .node _ (.sym f) as =>
    !known E A f || (c.head :: c.body).all (fun t => t.vars.all (· < base)) && match start E A f as with
      | some (e, os) => endB A c.body (red (c.body.filterMap (factOf E)) fuel e) os
      | none => false
  | .node .. => true
  | .var _ => false

/-- 節の集まり `P` のうち、`E` の関数と補助の関数の節が、どれも等式の意味どおりである。 -/
def checkB (P : Prolog.Program) (E : Eqs) (A : List Aux) : Bool :=
  !known E A "call" &&
  E.all (fun d => d.eqs.plain) &&
  A.all (fun a => decide (a.name ∉ E.map (·.name))) &&
  P.all (clauseB E A)

/-! ## 補助の関数の意味を探す（信じなくてよい） -/

/-- 意味の分かっている関数の節を順に計算し、終わらなかった所の補助の関数に、残りの式を付ける。 -/
def findAux (P : Prolog.Program) (E : Eqs) (names : List (String × Nat)) : List Aux := Id.run do
  let mut A : List Aux := []
  for _ in List.range (names.length + 1) do
    let n := A.length
    for c in P do
      let .node _ (.sym f) as := c.head | continue
      let some (e, os) := start E A f as | continue
      for g in c.body do
        let .node _ (.sym h) bs := g | continue
        let some outs := names.lookup h | continue
        if (aux? A h).isSome || !Term.same (tupT (bs.drop (bs.length - outs))) (tupT os) then continue
        let r := red (c.body.filterMap (factOf E)) fuel e
        A := A ++ [{ name := h, args := bs.take (bs.length - outs), res := r, outs }]
    if A.length == n then break
  return A

end Fp.Core
