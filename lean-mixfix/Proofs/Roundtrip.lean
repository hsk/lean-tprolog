import Mixfix

/-!
# 目標: 表示して読み直すと、同じ木になる

まだ証明していない（`sorry`）。ここでは、何を示したいのかを型として書く。
-/
namespace Mixfix

/-- 宣言の検査を通って作られた表。任意の `List Op` では、定理は成り立たない
（同じ語の演算子が 2 つある表などは、読み方が 1 つに決まらない）。 -/
inductive Declared : Ops → Prop where
  | empty : Declared []
  | op {ops ops' : Ops} {o : Op} : Declared ops → ops.add o = .ok ops' → Declared ops'
  | rule {ops ops' : Ops} {w s : String} : Declared ops → ops.addRule w s = .ok ops' → Declared ops'
  | name {ops : Ops} {start : String} : Declared ops → Declared (ops.addName start)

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
