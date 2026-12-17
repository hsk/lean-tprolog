import MixfixSchema
import Prolog

/-!
# 型

型は `::=` で定義した木の集合（[lean-mixfix-schema](../../lean-mixfix-schema/) の形）。タグはなく、
1 つの値がいくつもの型に入る。

型を表す木 `T` は、まず「形」の一覧に開く。定義した名前は選択肢に置き換える。
-/
namespace Union
open Mixfix (Label Span)
open Mixfix.Schema (Grammar Pat)
open Prolog (Term)

inductive Shape where
  | int
  | atom
  | node (label : Label) (args : List Pat)

/-- `A | B` の形は `A` の形と `B` の形。`fuel` は名前を開く回数の上限。 -/
def shapes (g : Grammar) : Nat → List String → Pat → List Shape
  | fuel, seen, .node _ (.mix "_|_") [a, b] => shapes g fuel seen a ++ shapes g fuel seen b
  | 0, _, _ => []
  | fuel + 1, seen, .node _ (.sym n) [] =>
    match g.lookup n with
    | some as => if seen.contains n then [] else as.flatMap (shapes g fuel (n :: seen))
    | none =>
      if n = "int" then [.int] else if n = "atom" then [.atom] else [.node (.sym n) []]
  | _ + 1, _, .node _ l ps => [.node l ps]
termination_by fuel _ T => (fuel, sizeOf T)

def shapesOf (g : Grammar) (T : Pat) : List Shape := shapes g (g.length + 2) [] T

/-- 2 つの型のどちらかに入る型。 -/
def orType (a b : Pat) : Pat := .node () (.mix "_|_") [a, b]

/-! ## 仕様: 値が型に入る -/

/-- `HasType g T t`: 項 `t` は型 `T` の値。位置は見ない。変数は、どの型にも入らない。 -/
inductive HasType (g : Grammar) : Pat → Term → Prop where
  | int {T sp s} : Shape.int ∈ shapesOf g T → s.toInt?.isSome = true →
      HasType g T (.node sp (.sym s) [])
  /-- 計算で出た整数。 -/
  | num {T sp} (n : Int) : Shape.int ∈ shapesOf g T → HasType g T (.node sp (.sym (toString n)) [])
  | atom {T sp s} : Shape.atom ∈ shapesOf g T → s.toInt?.isNone = true →
      HasType g T (.node sp (.sym s) [])
  | node {T sp l Ts ts} : Shape.node l Ts ∈ shapesOf g T → Ts.length = ts.length →
      (∀ p ∈ Ts.zip ts, HasType g p.1 p.2) → HasType g T (.node sp l ts)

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
def covered (R : List (Pat × Pat)) (bs : List Shape) : Shape → Bool
  | .int => bs.any fun | .int => true | _ => false
  | .atom => bs.any fun | .atom => true | _ => false
  | .node l as => bs.any fun
    | .node l' cs => decide (l = l') && as.length == cs.length && (as.zip cs).all fun p => inR R p.1 p.2
    | .int => as.isEmpty && match l with | .sym n => n.toInt?.isSome | _ => false
    | .atom => as.isEmpty && match l with | .sym n => n.toInt?.isNone | _ => false

def closed (g : Grammar) (R : List (Pat × Pat)) : Bool :=
  R.all fun p => (shapesOf g p.1).all (covered R (shapesOf g p.2))

partial def search (g : Grammar) (R : List (Pat × Pat)) (A B : Pat) : Option (List (Pat × Pat)) :=
  if inR R A B then some R else
  let bs := shapesOf g B
  (shapesOf g A).foldlM (init := (A, B) :: R) fun R s =>
    bs.findSome? fun s' =>
      match s, s' with
      | .node l as, .node l' cs =>
        if l = l' ∧ as.length = cs.length then
          (as.zip cs).foldlM (fun R p => search g R p.1 p.2) R
        else none
      | s, s' => if covered R [s'] s then some R else none

/-- `A` の値はすべて `B` の値（`true` なら必ずそう。`false` は「示せない」）。 -/
def subtype (g : Grammar) (A B : Pat) : Bool :=
  peq A B || match search g [] A B with
    | some R => inR R A B && closed g R
    | none => false

end Union
