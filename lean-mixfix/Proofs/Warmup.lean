import Mixfix

/-!
# 準備運動

本体の関数についての、小さくて完結した定理。下へ行くほど道具が増える。
-/
namespace Mixfix

/-! ## 1. 定義を開くだけ

`theorem 名前 (前提) : 示したいこと := 証明`。型が定理で、中身が証明。 -/

/-- `Op` の形がどうであれ、両端が名前なら優先順位は「名前と同じ」。 -/
theorem level_closed (o : Op) (hl : o.leftOpen = false) (hr : o.rightOpen = false) :
    o.level = atomLevel := by
  -- `simp` は、定義と前提を使って式を簡単にする
  simp [Op.level, hl, hr]

/-! ## 2. 場合分けと算術 -/

/-- 穴の下限を書いていない演算子では、左の穴の下限は自分の優先順位以上。 -/
theorem prec_le_leftMin (o : Op) (h : o.plain = true) : o.prec ≤ o.leftMin := by
  simp [Op.plain] at h          -- h : leftBound = none ∧ rightBound = none
  simp [Op.leftMin, h.1]        -- 下限は assoc だけで決まる
  split <;> omega               -- `if` の両方の場合を、整数の算術で片付ける

/-! ## 3. 帰納法

生垣は子の列の中に生垣がある（入れ子の帰納型）。自分自身を子に使うのが帰納法の仮定。 -/

/-- 位置を 2 回捨てても、1 回と同じ。 -/
theorem erase_erase {α : Type} : ∀ t : Hedge α, t.erase.erase = t.erase
  | .node _ label children => by
    have ih : ∀ c ∈ children, c.erase.erase = c.erase := fun c _ => erase_erase c
    simp only [Hedge.erase, List.map_map]
    congr 1
    exact List.map_congr_left ih
  -- 再帰が止まる理由: 子は親より小さい
  termination_by t => sizeOf t

end Mixfix
