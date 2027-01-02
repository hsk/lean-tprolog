/- ゲーデルの回の、もちの例。どの世界でも正しい文には、証明がある。正しくない文には、反例の世界がある。 -/
variable {Hito Mochi : Type} (suki : Hito → Mochi → Prop)

-- 「みんなが好きなもちが、ある」なら「みんなに、好きなもちがある」
theorem iki : (∃ m, ∀ h, suki h m) → (∀ h, ∃ m, suki h m) :=
  fun ⟨m, p⟩ h => ⟨m, p h⟩

-- 逆は、2 人と 2 つのもちの世界で成り立たない（自分の番号のもちだけが好き）
theorem kaeri_hanrei : ¬ ((∀ h : Bool, ∃ m : Bool, h = m) → (∃ m : Bool, ∀ h : Bool, h = m)) := by
  decide

#print axioms iki
