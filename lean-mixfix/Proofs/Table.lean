import Proofs.Lex
import Proofs.Index

/-!
# 検査を通った演算子の表が満たすこと

`Ops.add` の検査から、読み方を決めるのに使う性質を取り出す。
-/
namespace Mixfix

/-- 宣言の検査を通って作られた表。任意の `List Op` では、往復の定理は成り立たない
（同じ語の演算子が 2 つある表などは、読み方が 1 つに決まらない）。

`op` は `#op` の宣言と同じ道筋で、形の文字列から作った演算子だけを足す。
任意の `Op` を許すと、`"x y"` のような 1 語でない名前が入り、定理は偽になる。 -/
inductive Declared : Ops → Prop where
  | empty : Declared []
  | op {ops ops' : Ops} {prec : Nat} {assoc : Assoc} {pattern : String} {o : Op} {lb rb : Option Nat} :
      Declared ops → Op.ofPattern prec assoc pattern = .ok o →
      ops.add { o with leftBound := lb, rightBound := rb } = .ok ops' → Declared ops'
  | rule {ops ops' : Ops} {w s : String} : Declared ops → ops.addRule w s = .ok ops' → Declared ops'
  | name {ops : Ops} {start : String} : Declared ops → Declared (ops.addName start)

/-- 演算子の名前にできない語。 -/
def badNames : List String := ["(", ")", "[", "]", ".", "_", "#", ";;", "---"]

def Op.isOp (o : Op) : Prop := (o.kind == .op) = true

/-- 名前の部分の形。適用 `__` か、1 語の名前が 1 つ以上。 -/
def Op.Shape (o : Op) : Prop :=
  (o.names = [""] ∧ o.leftOpen = true ∧ o.rightOpen = true) ∨
  (o.names ≠ [] ∧ ∀ n ∈ o.names, oneWord n = true ∨ n = ";;" ∨ n = "---")

/-- 1 つの演算子が満たすこと。 -/
structure Op.Fine (o : Op) : Prop where
  shape : o.Shape
  good : ∀ n ∈ o.names, n ∉ badNames
  comma : "," ∈ o.names → o.leftOpen = true ∧ o.names.length = 1
  prec : o.leftOpen = true ∨ o.rightOpen = true → o.prec ≤ 1024
  left : ∀ b, o.leftBound = some b → b ≤ atomLevel
  right : ∀ b, o.rightBound = some b → b ≤ atomLevel
  commaPrec : o.lead = "," → o.prec < argLevel
  barPrec : o.leftOpen = true → o.lead = "|" → o.prec < argLevel

structure Table (ops : Ops) : Prop where
  fine : ∀ o ∈ ops, o.isOp → o.Fine
  uniq : ∀ o ∈ ops, o.isOp → ∀ p ∈ ops, p.isOp → o.leftOpen = p.leftOpen → o.lead = p.lead → o = p
  /-- 途中の語は、中置や後置の演算子の始まりにならない。 -/
  inner : ∀ o ∈ ops, o.isOp → ∀ p ∈ ops, p.isOp → p.leftOpen = true → p.lead ∉ o.names.tail

theorem forIn_ok {α ε : Type} {P : α → Prop} {f : α → PUnit → Except ε (ForInStep PUnit)}
    (hf : ∀ a u r, f a u = .ok r → P a ∧ r = .yield ⟨⟩) :
    ∀ (l : List α) (u r : PUnit), forIn l u f = .ok r → ∀ a ∈ l, P a
  | [], _, _, _ => by simp
  | a :: l, u, r, h => by
    rw [List.forIn_cons] at h
    cases e : f a u with
    | error x => rw [e] at h; cases h
    | ok s =>
      have ⟨h1, h2⟩ := hf a u s e
      rw [e, h2] at h
      intro b hb
      rcases List.mem_cons.1 hb with hb | hb
      · rw [hb]; exact h1
      · exact forIn_ok hf l _ r h b hb

theorem ite_ok {α ε : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε α} {r : α}
    (h : (if c then .error e else x) = .ok r) : ¬c ∧ x = .ok r := by
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬c ∧ b = r) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact .inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact .inr ⟨hc, h⟩

theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : x >>= f = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

theorem ofPattern_shape {prec assoc pattern o} (h : Op.ofPattern prec assoc pattern = .ok o) :
    o.Shape ∧ o.kind = .op := by
  unfold Op.ofPattern parsePattern at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  rename_i v hv
  cases h
  refine ⟨?_, rfl⟩
  split at hv
  · cases hv; exact .inl ⟨rfl, rfl, rfl⟩
  obtain ⟨hne, hv⟩ := ite_ok hv
  split at hv
  · cases hv
  rename_i hloop
  cases hv
  refine .inr ⟨by intro h'; apply hne; simp only at h'; rw [h']; rfl, ?_⟩
  refine forIn_ok (P := fun n => oneWord n = true ∨ n = ";;" ∨ n = "---") ?_ _ _ _ hloop
  intro n u r h
  obtain ⟨_, h⟩ := ite_ok h
  obtain ⟨h1, h⟩ := ite_ok h
  cases h
  exact ⟨by
    cases h2 : oneWord n <;> simp [h2] at h1 ⊢
    by_cases h3 : n = ";;"
    · exact .inl h3
    · exact .inr (h1 h3), rfl⟩

theorem isOp_iff {o : Op} : o.isOp ↔ o.kind = .op := by
  unfold Op.isOp
  cases o.kind <;> simp <;> decide

theorem table_append {ops : Ops} {o : Op} (ht : Table ops) (hk : ¬ o.isOp) : Table (ops ++ [o]) := by
  have old : ∀ p ∈ ops ++ [o], p.isOp → p ∈ ops := by
    intro p hp hop
    rcases List.mem_append.1 hp with h | h
    · exact h
    · rw [List.mem_singleton] at h; subst h; exact absurd hop hk
  exact ⟨fun p hp hop => ht.fine p (old p hp hop) hop,
    fun p hp hop q hq hoq => ht.uniq p (old p hp hop) hop q (old q hq hoq) hoq,
    fun p hp hop q hq hoq => ht.inner p (old p hp hop) hop q (old q hq hoq) hoq⟩

theorem add_table {ops ops' : Ops} {o : Op} (ht : Table ops) (hs : o.Shape) (hk : o.kind = .op)
    (h : ops.add o = .ok ops') : Table ops' := by
  unfold Ops.add at h
  dsimp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  rcases ite_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h; exact ht
  obtain ⟨_, h⟩ := ite_ok h
  obtain ⟨_, hloop, h⟩ := bind_ok h
  have hnames := forIn_ok (P := fun n => n ∉ badNames ∧
      (n = "," → o.leftOpen = true ∧ o.names.length = 1)) (by
    intro n u r h
    obtain ⟨h1, h⟩ := ite_ok h
    obtain ⟨h2, h⟩ := ite_ok h
    cases h
    refine ⟨⟨by simpa [badNames] using h1, ?_⟩, rfl⟩
    intro e; subst e
    simp at h2
    exact ⟨h2.1.1, h2.2⟩) _ _ _ hloop
  obtain ⟨hprec, h⟩ := ite_ok h
  obtain ⟨hcomma, h⟩ := ite_ok h
  obtain ⟨hbar, h⟩ := ite_ok h
  obtain ⟨huniq, h⟩ := ite_ok h
  obtain ⟨hin1, h⟩ := ite_ok h
  obtain ⟨hin2, h⟩ := ite_ok h
  obtain ⟨hin3, h⟩ := ite_ok h
  obtain ⟨hbound, h⟩ := ite_ok h
  obtain ⟨_, h⟩ := ite_ok h
  have e : ops' = ops ++ [o] := by cases h; rfl
  clear h; subst e
  have hfine : o.Fine := by
    refine ⟨hs, fun n hn => (hnames n hn).1, fun hn => (hnames _ hn).2 rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro ho
      apply Nat.le_of_not_gt; intro hgt
      apply hprec
      rcases ho with h | h <;> simp [h, hgt]
    · intro b hb; simp [hb] at hbound; exact hbound.1
    · intro b hb; simp [hb] at hbound; exact hbound.2
    · intro hl; simp [hl] at hcomma; exact hcomma
    · intro h1 hl; simp [h1, hl] at hbar; exact hbar
  have cases' : ∀ p ∈ ops ++ [o], p ∈ ops ∨ p = o := by
    intro p hp; simpa using hp
  have uniq' : ∀ p ∈ ops, p.isOp → p.leftOpen = o.leftOpen → p.lead = o.lead → False := by
    intro p hp hop h1 h2
    apply huniq
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    rw [isOp_iff.1 hop, h1, h2]; simp; decide
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hop
    rcases cases' p hp with h | h
    · exact ht.fine p h hop
    · subst h; exact hfine
  · intro p hp hop q hq hoq h1 h2
    rcases cases' p hp with k | k <;> rcases cases' q hq with k' | k'
    · exact ht.uniq p k hop q k' hoq h1 h2
    · subst k'; exact (uniq' p k hop h1 h2).elim
    · subst k; exact (uniq' q k' hoq h1.symm h2.symm).elim
    · rw [k, k']
  · intro p hp hop q hq hoq hl hmem
    rcases cases' p hp with k | k <;> rcases cases' q hq with k' | k'
    · exact ht.inner p k hop q k' hoq hl hmem
    · subst k'
      apply hin1
      rw [hl, Bool.true_and, List.any_eq_true]
      exact ⟨p, k, by rw [Bool.and_eq_true]; exact ⟨hop, by simpa using hmem⟩⟩
    · subst k
      apply hin2
      rw [List.any_eq_true]
      refine ⟨q.lead, hmem, ?_⟩
      unfold Ops.infixOf
      rw [List.find?_isSome]
      exact ⟨q, k', by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hoq, hl⟩, by simp⟩⟩
    · subst k; subst k'
      apply hin3
      rw [hl, Bool.true_and]; simpa using hmem

theorem addRule_table {ops ops' : Ops} {w s : String} (ht : Table ops)
    (h : ops.addRule w s = .ok ops') : Table ops' := by
  unfold Ops.addRule at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  obtain ⟨_, h⟩ := ite_ok h
  split at h
  · cases h; exact ht
  obtain ⟨_, h⟩ := ite_ok h
  obtain ⟨_, h⟩ := ite_ok h
  obtain ⟨_, h⟩ := ite_ok h
  cases h
  exact table_append ht (by rw [isOp_iff]; intro h; cases h)

/-- 宣言で作った表は、どれも上の性質を満たす。 -/
theorem Declared.table {ops : Ops} (h : Declared ops) : Table ops := by
  induction h with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | op _ hp hadd ih =>
    have ⟨h1, h2⟩ := ofPattern_shape hp
    refine add_table ih ?_ ?_ hadd
    · exact h1
    · exact h2
  | rule _ h ih => exact addRule_table ih h
  | name _ ih => exact table_append ih (by rw [isOp_iff]; intro h; cases h)

end Mixfix
