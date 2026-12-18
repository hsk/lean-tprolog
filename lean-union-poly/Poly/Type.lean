import Prolog

/-!
# 型（引数と型変数のある union 型）

```
list[a] ::= [] | [a | list[a]]
```

型は木（`Pat`）で書く。仕様は `HasType`（値が型に入る）。
検査器は、型を「形」の一覧に開いて調べる（`shapes`）。
-/
namespace Poly
open Mixfix (Label Span Hedge)
open Prolog (Term)

abbrev Pat := Hedge Unit

structure Def where
  name : String
  params : List String
  alts : List Pat

abbrev Grammar := List Def

def Grammar.get (g : Grammar) (n : String) : Option Def := g.find? (·.name == n)

def leaf (n : String) : Pat := .node () (.sym n) []
/-- 型変数。読んだ式には現れないラベルを使う。 -/
def tvar (a : String) : Pat := .node () (.rule a) []
/-- 値のない型。決まらなかった型変数に使う。 -/
def bottom : Pat := .node () (.mix "⊥") []
/-- 2 つの型のどちらかに入る型。 -/
def orType (a b : Pat) : Pat := .node () (.mix "_|_") [a, b]

/-- 定義の引数 `ps` を `args` にする。 -/
def inst (ps : List String) (args : List Pat) : Pat → Pat
  | .node _ (.sym n) [] => ((ps.zip args).lookup n).getD (leaf n)
  | .node _ l cs => .node () l (cs.map (inst ps args))

/-- 型変数を置き換える。 -/
def tsub (σ : String → Pat) : Pat → Pat
  | .node _ (.rule a) [] => σ a
  | .node _ l cs => .node () l (cs.map (tsub σ))

def noTvar : Pat → Bool
  | .node _ (.rule _) _ => false
  | .node _ _ cs => cs.attach.all fun ⟨c, _⟩ => noTvar c

/-- `l` と引数 `n` 個の形が、そのまま値の形を表すか。 -/
def isCtor (g : Grammar) : Label → Nat → Bool
  | .sym s, n => (g.get s).isNone && !(n == 0 && (s == "int" || s == "atom"))
  | .mix m, n => !(m == "_|_" && n == 2) && !(m == "⊥" && n == 0)
  | .rule _, _ => false

/-! ## 仕様 -/

/-- `HasType g ρ T t`: 項 `t` は型 `T` の値。`ρ` は型変数の意味。位置は見ない。 -/
inductive HasType (g : Grammar) (ρ : String → Term → Prop) : Pat → Term → Prop where
  | int {sp x} : g.get "int" = none → x.toInt?.isSome = true →
      HasType g ρ (leaf "int") (.node sp (.sym x) [])
  /-- 計算で出た整数。 -/
  | num {sp} (n : Int) : g.get "int" = none → HasType g ρ (leaf "int") (.node sp (.sym (toString n)) [])
  | atom {sp x} : g.get "atom" = none → x.toInt?.isNone = true →
      HasType g ρ (leaf "atom") (.node sp (.sym x) [])
  | node {sp l Ts ts} : isCtor g l Ts.length = true → Ts.length = ts.length →
      (∀ p ∈ Ts.zip ts, HasType g ρ p.1 p.2) → HasType g ρ (.node () l Ts) (.node sp l ts)
  | tvar {a t} : ρ a t.strip → HasType g ρ (Poly.tvar a) t
  | inl {a b t} : HasType g ρ a t → HasType g ρ (orType a b) t
  | inr {a b t} : HasType g ρ b t → HasType g ρ (orType a b) t
  | unfold {n args d alt t} : g.get n = some d → args.length = d.params.length → alt ∈ d.alts →
      HasType g ρ (inst d.params args alt) t → HasType g ρ (.node () (.sym n) args) t

/-! ## 形に開く -/

inductive Shape where
  | int
  | atom
  | tvar (name : String)
  | node (label : Label) (args : List Pat)

/-- 型の形の一覧。`fuel` は名前を開く回数の上限で、足りなければ `none`。 -/
def shapes (g : Grammar) : Nat → Pat → Option (List Shape)
  | fuel, .node _ (.mix "_|_") [a, b] => do
    let x ← shapes g fuel a
    let y ← shapes g fuel b
    some (x ++ y)
  | _, .node _ (.mix "⊥") [] => some []
  | _, .node _ (.rule a) [] => some [.tvar a]
  | fuel, .node _ (.sym n) args =>
    match g.get n with
    | some d =>
      if args.length = d.params.length then
        match fuel with
        | 0 => none
        | f + 1 => (d.alts.mapM fun alt => shapes g f (inst d.params args alt)).map List.flatten
      else some []
    | none =>
      if args.isEmpty && n == "int" then some [.int]
      else if args.isEmpty && n == "atom" then some [.atom]
      else some [.node (.sym n) args]
  | _, .node _ l args => some (if isCtor g l args.length then [.node l args] else [])
termination_by fuel T => (fuel, sizeOf T)

def shapesOf (g : Grammar) (T : Pat) : Option (List Shape) := shapes g (g.length + 4) T

/-! ## 部分型

根拠（「左の型は右の型に含まれる」という組の一覧）を探索で作り、その一覧が閉じていることを確かめる。
探索は信用しない。正しさは `closed` だけで決まる。 -/

mutual
def peq : Pat → Pat → Bool
  | .node _ l as, .node _ l' bs => decide (l = l') && peqList as bs
def peqList : List Pat → List Pat → Bool
  | [], [] => true
  | a :: as, b :: bs => peq a b && peqList as bs
  | _, _ => false
end

def inR (R : List (Pat × Pat)) (A B : Pat) : Bool :=
  peq A B || R.any fun p => peq p.1 A && peq p.2 B

/-- 形 `s` の値は、`bs` のどれかの形に入る。子どうしの組は `R` にあること。 -/
def covered (g : Grammar) (R : List (Pat × Pat)) (bs : List Shape) : Shape → Bool
  | .int => bs.any fun | .int => true | _ => false
  | .atom => bs.any fun | .atom => true | _ => false
  | .tvar a => bs.any fun | .tvar b => a == b | _ => false
  | .node l as => bs.any fun
    | .node l' cs => decide (l = l') && as.length == cs.length && (as.zip cs).all fun p => inR R p.1 p.2
    | .int => (g.get "int").isNone && as.isEmpty && match l with | .sym n => n.toInt?.isSome | _ => false
    | .atom => (g.get "atom").isNone && as.isEmpty && match l with | .sym n => n.toInt?.isNone | _ => false
    | .tvar _ => false

def closed (g : Grammar) (R : List (Pat × Pat)) : Bool :=
  R.all fun p =>
    match shapesOf g p.1, shapesOf g p.2 with
    | some as, some bs => as.all (covered g R bs)
    | _, _ => false

partial def search (g : Grammar) (R : List (Pat × Pat)) (A B : Pat) : Option (List (Pat × Pat)) :=
  if inR R A B then some R
  else if R.length > 200 then none else
  match shapesOf g A, shapesOf g B with
  | some as, some bs =>
    as.foldlM (init := (A, B) :: R) fun R s =>
      bs.findSome? fun s' =>
        match s, s' with
        | .node l xs, .node l' ys =>
          if l = l' ∧ xs.length = ys.length then
            (xs.zip ys).foldlM (fun R p => search g R p.1 p.2) R
          else none
        | s, s' => if covered g R [s'] s then some R else none
  | _, _ => none

/-- `A` の値はすべて `B` の値（`true` なら必ずそう。`false` は「示せない」）。 -/
def subtype (g : Grammar) (A B : Pat) : Bool :=
  peq A B || match search g [] A B with
    | some R => inR R A B && closed g R
    | none => false

/-- 共通の値がありうるか。`false` なら、2 つの型に共通の値はない（証明はしない。検査の説明用）。
分からないときは `true`。`depth` は型の中を見る深さの上限。 -/
def mayOverlap (g : Grammar) : Nat → Pat → Pat → Bool
  | 0, _, _ => true
  | d + 1, a, b =>
    match shapesOf g a, shapesOf g b with
    | some S, some U =>
      S.any fun s => U.any fun u =>
        match s, u with
        | .tvar _, _ | _, .tvar _ => true
        | .int, .int => true
        | .atom, .atom => true
        | .int, .node _ _ | .node _ _, .int => false
        | .atom, .node _ cs | .node _ cs, .atom => cs.isEmpty
        | .int, .atom | .atom, .int => false
        | .node l xs, .node l' ys =>
          decide (l = l') && xs.length == ys.length &&
            (xs.zip ys).all fun p => mayOverlap g d p.1 p.2
    | _, _ => true

end Poly
