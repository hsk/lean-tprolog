import Mixfix

/-! # 項、置き換え、単一化 -/
namespace Prolog
open Mixfix (Label Span)

/-- 項。位置 `sp` は表示やエラーのためのもので、意味には関わらない。 -/
inductive Term where
  | var (n : Nat)
  | node (sp : Option Span) (label : Label) (args : List Term)
  deriving Inhabited

namespace Term

/-- 位置を捨てる。「同じ項」はこの結果が等しいこと。 -/
def strip : Term → Term
  | var n => var n
  | node _ l as => node none l (as.map strip)

/-- 変数をまとめて置き換える。 -/
def sub (ρ : Nat → Term) : Term → Term
  | var n => ρ n
  | node sp l as => node sp l (as.map (sub ρ))

/-- 変数 `x` だけを `t` にする。 -/
def single (x : Nat) (t : Term) : Term → Term
  | var n => if n = x then t else var n
  | node sp l as => node sp l (as.map (single x t))

def occurs (x : Nat) : Term → Bool
  | var n => n == x
  | node _ _ as => as.attach.any fun ⟨a, _⟩ => occurs x a

/-- 変数がないか。 -/
def ground : Term → Bool
  | var _ => false
  | node _ _ as => as.attach.all fun ⟨a, _⟩ => ground a

/-- 位置を無視した比較。 -/
def same : Term → Term → Bool
  | var n, var m => n == m
  | node _ l as, node _ l' bs => decide (l = l') && sameList as bs
  | _, _ => false
where
  sameList : List Term → List Term → Bool
    | [], [] => true
    | a :: as, b :: bs => same a b && sameList as bs
    | _, _ => false

def vars : Term → List Nat
  | var n => [n]
  | node _ _ as => as.attach.flatMap fun ⟨a, _⟩ => vars a

def pos : Term → Option Span
  | var _ => none
  | node sp _ _ => sp

end Term

/-- 置き換えの列。先頭から順に適用する。 -/
abbrev Subst := List (Nat × Term)

def Subst.apply : Subst → Term → Term
  | [], u => u
  | (x, t) :: σ, u => Subst.apply σ (Term.single x t u)

inductive UResult where
  | ok (σ : Subst)
  | fail
  | outOfFuel

/-- 方程式の列を解く。変数が決まったら、残りの方程式にすぐ適用する。 -/
def unifyList : Nat → List (Term × Term) → UResult
  | 0, _ => .outOfFuel
  | _ + 1, [] => .ok []
  | fuel + 1, (s, t) :: eqs =>
    let bind (x : Nat) (u : Term) : UResult :=
      if u.occurs x then .fail
      else match unifyList fuel (eqs.map fun (a, b) => (Term.single x u a, Term.single x u b)) with
        | .ok σ => .ok ((x, u) :: σ)
        | r => r
    match s, t with
    | .var x, .var y => if x = y then unifyList fuel eqs else bind x (.var y)
    | .var x, u => bind x u
    | u, .var x => bind x u
    | .node _ l as, .node _ l' bs =>
      if l = l' ∧ as.length = bs.length then unifyList fuel (as.zip bs ++ eqs) else .fail

def unify (s t : Term) : UResult := unifyList 100000 [(s, t)]

end Prolog
