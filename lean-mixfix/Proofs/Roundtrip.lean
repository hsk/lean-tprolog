import Mixfix

/-!
# 目標: 表示して読み直すと、同じ木になる

`printChecked` の往復は証明した。`print` そのものの往復は、まだ証明していない（`sorry`）。
-/
namespace Mixfix

/-- 宣言の検査を通って作られた表。任意の `List Op` では、定理は成り立たない
（同じ語の演算子が 2 つある表などは、読み方が 1 つに決まらない）。 -/
inductive Declared : Ops → Prop where
  | empty : Declared []
  | op {ops ops' : Ops} {o : Op} : Declared ops → ops.add o = .ok ops' → Declared ops'
  | rule {ops ops' : Ops} {w s : String} : Declared ops → ops.addRule w s = .ok ops' → Declared ops'
  | name {ops : Ops} {start : String} : Declared ops → Declared (ops.addName start)

/-! ## 証明できたもの: 確かめてから返す表示 -/

theorem sameTree_eq : ∀ a b : Hedge Unit, sameTree a b = true → a = b
  | .node () l cs, .node () l' cs', h => by
    unfold sameTree at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, list cs cs' h.2]
where
  list : ∀ as bs : List (Hedge Unit), sameTree.sameList as bs = true → as = bs
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [sameTree.sameList] at h
    | _ :: _, [], h => by simp [sameTree.sameList] at h
    | a :: as, b :: bs, h => by
      simp only [sameTree.sameList, Bool.and_eq_true] at h
      rw [sameTree_eq a b h.1, list as bs h.2]

/-- `printChecked` が返した文字列は、読み直すと同じ木になる。どんな演算子の表でも、規則でも成り立つ。 -/
theorem printChecked_roundtrip (ops : Ops) (h : Hedge Unit) (s : String)
    (hp : printChecked ops h = .ok s) : ∃ t, parse ops s = .ok t ∧ t.erase = h := by
  unfold printChecked at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  rename_i t ht
  split at hp
  case isFalse => cases hp
  rename_i same
  cases hp
  exact ⟨t, ht, sameTree_eq _ _ same⟩

/-! ## まだ証明していないもの

`printChecked` は、確かめに失敗すると文字列を返さない。「`print` が成功すれば、
いつも確かめに通る」は、テストと fuzz で確かめているだけで、証明していない。 -/

/-- 本命の定理（式の場合）。表示できたなら、読み直せて、位置を除いて同じ。

今は証明できない。`printAt` が `partial` なので、Lean は中身を見られない。
反例が出るかもしれず、その場合は前提を足すか、実装を直す。 -/
theorem roundtrip (ops : Ops) (hops : Declared ops) (h : Hedge Unit) (s : String)
    (hrule : ∀ name cs, h ≠ .node () (.rule name) cs)
    (hprint : print ops h = .ok s) :
    ∃ t, parse ops s = .ok t ∧ t.erase = h := by
  sorry

/-! ## 具体例なら、今でも確かめられる

`#guard` はビルドのときに式を計算し、`true` でなければ失敗する。
これは証明ではなく、テストと同じもの。 -/

private def small : Ops :=
  match parseProgram "#op 65 left _+_\n#op 70 left _*_" with
  | .ok (ops, _) => ops
  | .error _ => []

private def roundtrips (src : String) : Bool :=
  match parse small src with
  | .error _ => false
  | .ok t =>
    match print small t with
    | .error _ => false
    | .ok s => (parse small s).toOption.any fun t' => t'.erase == t.erase

#guard roundtrips "a + b * c"
#guard roundtrips "(a + b) * f[c, d + e]"

end Mixfix
