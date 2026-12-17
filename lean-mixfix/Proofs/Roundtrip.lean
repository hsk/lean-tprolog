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
反例が出れば、前提を足すか、実装を直す（下の 2 つは直した）。 -/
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

/-! ## 2026-12-17 に見つけた反例

この定理は、ここにある 2 つを直すまで偽だった。fuzz がリストを作らなかったので、見つからなかった。

1. `|` がリストの区切りと、ふつうの名前や演算子を兼ねていた。
   `|` は名前にせず、`|` で始まる中置・後置の演算子の優先順位は 10 以下にした。
2. 引数やリストの要素を、後ろの `,` や `|` を考えずに表示していた。右端に穴がある演算子が、区切りを取り込む。 -/

private def separators : Ops :=
  match parseProgram "#op 3 right _,_\n#op 2 right _|_\n#op 1 none then_" with
  | .ok (ops, _) => ops
  | .error _ => []

private def survives (h : Hedge Unit) : Bool :=
  match print separators h with
  | .error _ => false
  | .ok s => (parse separators s).toOption.any fun t => t.erase == h

private def a : Hedge Unit := .node () (.sym "a") []
private def thenA : Hedge Unit := .node () (.mix "then_") [a]
private def nil : Hedge Unit := .node () (.sym "[]") []

#guard survives (.node () (.sym "f") [thenA, a])
#guard survives (.node () (.mix "[_|_]") [thenA, .node () (.mix "[_|_]") [a, nil]])
#guard survives (.node () (.mix "[_|_]") [thenA, a])
#guard (parseProgram "#op 11 none _|_").toOption.isNone

end Mixfix
