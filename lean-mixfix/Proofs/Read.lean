import Proofs.Table

/-!
# 表示した語の列を、構文解析が元の木に読む

主な主張は `Reads`。「`expr` で読むと、元の木を左の式として `loop` に入る」という形にすると、
左の端の子と、その後ろに続く演算子を、同じ仮定でつなげられる。
-/
namespace Mixfix

/-! ## 語の役割 -/

/-- 式の続きにならない語。中置・後置の演算子でも、適用の引数の始まりでもない。 -/
def Stop (ops : Ops) (w : String) : Prop :=
  ops.infixOf w = none ∧ ∀ app, startsArg ops app w = false

theorem lead_mem {o : Op} (h : o.Shape) : o.lead ∈ o.names := by
  have : o.names ≠ [] := by
    rcases h with h | h
    · rw [h.1]; simp
    · exact h.1
  unfold Op.lead
  cases e : o.names with
  | nil => exact absurd e this
  | cons a as => exact List.mem_cons_self

theorem names_eq {o : Op} (h : o.Shape) : o.names = o.lead :: o.names.tail := by
  have : o.names ≠ [] := by
    rcases h with h | h
    · rw [h.1]; simp
    · exact h.1
  unfold Op.lead
  cases e : o.names with
  | nil => exact absurd e this
  | cons a as => rfl

theorem infixOf_some {ops : Ops} {w : String} {o : Op} (h : ops.infixOf w = some o) :
    o ∈ ops ∧ o.isOp ∧ o.leftOpen = true ∧ o.lead = w := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h1, h2.1.1, h2.1.2, h2.2⟩

theorem prefixOf_some {ops : Ops} {w : String} {o : Op} (h : ops.prefixOf w = some o) :
    o ∈ ops ∧ o.isOp ∧ o.leftOpen = false ∧ o.lead = w := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  exact ⟨h1, h2.1.1, h2.1.2, h2.2⟩

section
variable {ops : Ops} (ht : Table ops)
include ht

theorem infixOf_lead {o : Op} (ho : o ∈ ops) (hk : o.isOp) (hl : o.leftOpen = true) :
    ops.infixOf o.lead = some o := by
  cases e : ops.infixOf o.lead with
  | none =>
    have := List.find?_eq_none.1 e o ho
    exact absurd (by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hk, hl⟩, by simp⟩) this
  | some p =>
    obtain ⟨h1, h2, h3, h4⟩ := infixOf_some e
    rw [ht.uniq p h1 h2 o ho hk (by rw [h3, hl]) h4]

theorem prefixOf_lead {o : Op} (ho : o ∈ ops) (hk : o.isOp) (hl : o.leftOpen = false) :
    ops.prefixOf o.lead = some o := by
  cases e : ops.prefixOf o.lead with
  | none =>
    have := List.find?_eq_none.1 e o ho
    exact absurd (by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hk, by simp [hl]⟩, by simp⟩) this
  | some p =>
    obtain ⟨h1, h2, h3, h4⟩ := prefixOf_some e
    rw [ht.uniq p h1 h2 o ho hk (by rw [h3, hl]) h4]

theorem infixOf_bad {w : String} (hw : w ∈ badNames) : ops.infixOf w = none := by
  cases e : ops.infixOf w with
  | none => rfl
  | some p =>
    obtain ⟨h1, h2, _, h4⟩ := infixOf_some e
    have hf := ht.fine p h1 h2
    exact absurd (h4 ▸ hw) (hf.good _ (lead_mem hf.shape))

theorem prefixOf_bad {w : String} (hw : w ∈ badNames ∨ w = ",") : ops.prefixOf w = none := by
  cases e : ops.prefixOf w with
  | none => rfl
  | some p =>
    obtain ⟨h1, h2, h3, h4⟩ := prefixOf_some e
    have hf := ht.fine p h1 h2
    have hm := lead_mem hf.shape
    rcases hw with hw | hw
    · exact absurd (h4 ▸ hw) (hf.good _ hm)
    · rw [h4, hw] at hm
      rw [(hf.comma hm).1] at h3; cases h3

theorem stop_close {w : String} (hw : w = ")" ∨ w = "]") : Stop ops w := by
  have hb : w ∈ badNames := by rcases hw with h | h <;> subst h <;> decide
  refine ⟨infixOf_bad ht hb, fun app => ?_⟩
  unfold startsArg; simp only [Ops.lookup_prefixOf, Ops.lookup_reserved, Ops.lookup_inner]
  rw [prefixOf_bad ht (.inl hb)]
  rcases hw with h | h <;> subst h <;> simp [isName]

theorem not_arg_open (app : Op) : startsArg ops app "[" = false := by
  unfold startsArg; simp only [Ops.lookup_prefixOf, Ops.lookup_reserved, Ops.lookup_inner]
  rw [prefixOf_bad ht (.inl (by decide))]
  simp [isName]

theorem not_arg_comma (app : Op) : startsArg ops app "," = false := by
  unfold startsArg; simp only [Ops.lookup_prefixOf, Ops.lookup_reserved, Ops.lookup_inner]
  rw [prefixOf_bad ht (.inr rfl)]
  simp [isName]

omit ht in
theorem not_arg_bar (app : Op) : startsArg ops app "|" = false := by
  simp [startsArg]

theorem stop_inner {o : Op} (ho : o ∈ ops) (hk : o.isOp) {n : String} (hn : n ∈ o.names.tail) :
    Stop ops n := by
  have hm : n ∈ o.names := List.mem_of_mem_tail hn
  have hg := (ht.fine o ho hk).good n hm
  constructor
  · cases e : ops.infixOf n with
    | none => rfl
    | some p =>
      obtain ⟨h1, h2, h3, h4⟩ := infixOf_some e
      exact absurd (h4 ▸ hn) (ht.inner o ho hk p h1 h2 h3)
  · intro app
    unfold startsArg; simp only [Ops.lookup_prefixOf, Ops.lookup_reserved, Ops.lookup_inner]
    cases e : ops.prefixOf n with
    | some p =>
      have : ops.inner n = true := by
        unfold Ops.inner; rw [List.any_eq_true]
        exact ⟨o, ho, by rw [Bool.and_eq_true]; exact ⟨hk, by simpa using hn⟩⟩
      simp only [this]; simp
    | none =>
      have hr : ops.reserved n = true := by
        unfold Ops.reserved; rw [List.any_eq_true]
        exact ⟨o, ho, by rw [isOp_iff.1 hk, Bool.and_eq_true]; exact ⟨by decide, by simpa using hm⟩⟩
      have h1 : n ≠ "(" := by intro h; subst h; exact hg (by decide)
      have h2 : n ≠ "_" := by intro h; subst h; exact hg (by decide)
      simp [hr, h1, h2]

theorem word_of_name {o : Op} (ho : o ∈ ops) (hk : o.isOp) (hn1 : o.names ≠ [""]) {n : String}
    (hn : n ∈ o.names) : oneWord n = true ∧ n ≠ "[" := by
  have hf := ht.fine o ho hk
  have hg := hf.good n hn
  refine ⟨?_, by intro h; subst h; exact hg (by decide)⟩
  rcases hf.shape with h | h
  · exact absurd h.1 hn1
  · rcases h.2 n hn with h | h | h
    · exact h
    · subst h; exact absurd (by decide) hg
    · subst h; exact absurd (by decide) hg

theorem leftMin_le {o : Op} (ho : o ∈ ops) (hk : o.isOp) (hl : o.leftOpen = true) :
    o.leftMin ≤ atomLevel := by
  have hf := ht.fine o ho hk
  have := hf.prec (.inl hl)
  unfold Op.leftMin
  cases e : o.leftBound with
  | some b => exact hf.left b e
  | none => simp only [Option.getD, atomLevel]; split <;> omega

theorem rightMin_le {o : Op} (ho : o ∈ ops) (hk : o.isOp) (hl : o.rightOpen = true) :
    o.rightMin ≤ atomLevel := by
  have hf := ht.fine o ho hk
  have := hf.prec (.inr hl)
  unfold Op.rightMin
  cases e : o.rightBound with
  | some b => exact hf.right b e
  | none => simp only [Option.getD, atomLevel]; split <;> omega

end

/-! ## 後ろに来る語 -/

/-- `follow` として渡した優先順位は、後ろに来る語 `R` の先頭と合っている。 -/
def Next (ops : Ops) (follow : Option Nat) : List Token → Prop
  | [] => True
  | t :: _ =>
    (t.text = "[" → t.detached = true) ∧ (t.glued = true → isClose t.text = true) ∧
    (Stop ops t.text ∨ (t.detached = true ∧ ops.infixOf t.text = none) ∨ ∃ p, follow = some p ∧
      ((∃ q, ops.infixOf t.text = some q ∧ q.prec = p) ∨
       (ops.infixOf t.text = none ∧ ∃ app, ops.juxta = some app ∧ app.prec = p)))

/-- 後ろの語が、下限 `m` の場所の式を先へ伸ばさない。 -/
def Below (follow : Option Nat) (m : Nat) : Prop := ∀ p, follow = some p → p < m

theorem loop_stop {ops : Ops} {follow : Option Nat} {m : Nat} {R : List Token} {eof : Pos}
    (hn : Next ops follow R) (hb : Below follow m) (f : Nat) (t : Tree) (lvl : Nat) :
    loop ops (f + 1) m t lvl ⟨R, eof⟩ = .ok (t, ⟨R, eof⟩) := by
  unfold loop; simp only [Ops.lookup_infixOf, Ops.lookup_juxta]
  cases R with
  | nil => rfl
  | cons a as =>
    obtain ⟨_, _, h⟩ := hn
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨p, hp, ⟨q, h1, h2⟩ | ⟨h1, app, h2, h3⟩⟩
    · simp only [h1]
      cases ops.juxta with
      | none => rfl
      | some app => simp [h2 app]; rfl
    · simp only [h2]
      cases ops.juxta with
      | none => rfl
      | some app => simp [h1]; rfl
    · have := hb p hp
      simp only [h1]
      rw [ite_eq_left (by simp; left; omega)]; rfl
    · have := hb p hp
      simp only [h1, h2]
      rw [ite_eq_left (by simp; left; right; omega)]; rfl

/-- 横線の上の、次の行の前提の始まり。 -/
theorem next_detached {ops : Ops} {t : Token} {R} (h1 : t.detached = true) (h2 : t.glued = false)
    (h3 : ops.infixOf t.text = none) (fol : Option Nat) : Next ops fol (t :: R) :=
  ⟨fun _ => h1, fun h => absurd h (by simp [h2]), .inr (.inl ⟨h1, h3⟩)⟩

/-! ## 主張 -/

/-- `ps` を読むと `h` になる。`f` は燃料で、語の数の 2 倍あれば足りる。 -/
def Reads (ops : Ops) (h : Hedge Unit) (minPrec : Nat) (follow : Option Nat) (ps : List Piece) : Prop :=
  ∀ T, Fits T ps → ∀ m, m ≤ minPrec → ∀ R eof, Next ops follow R → ∀ f, 2 * T.length + 2 ≤ f →
    ∃ t lvl f', expr ops f m ⟨T ++ R, eof⟩ = loop ops f' m t lvl ⟨R, eof⟩ ∧
      t.erase = h ∧ minPrec ≤ lvl ∧ f ≤ f' + T.length

/-- 後ろの語で止まる場所なら、`expr` はちょうど `ps` を読む。 -/
theorem Reads.done {ops h minPrec follow ps} (hr : Reads ops h minPrec follow ps)
    {T} (hT : Fits T ps) {m} (hm : m ≤ minPrec) {R} (eof) (hn : Next ops follow R)
    {fol'} (hn' : Next ops fol' R) (hb : Below fol' m) {f} (hf : 2 * T.length + 2 ≤ f) :
    ∃ t, expr ops f m ⟨T ++ R, eof⟩ = .ok (t, ⟨R, eof⟩) ∧ t.erase = h := by
  obtain ⟨t, lvl, f', e, h1, _, h3⟩ := hr T hT m hm R eof hn f hf
  obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
  exact ⟨t, by rw [e, loop_stop hn' hb], h1⟩

theorem below_none (m : Nat) : Below none m := by intro p hp; cases hp

/-- 式は `]` や `#` から始まらず、空でもない。`expr` が失敗してしまうため。 -/
theorem Reads.head {ops h minPrec follow ps} (ht : Table ops) (hr : Reads ops h minPrec follow ps)
    {T} (hT : Fits T ps) : ∃ t ts, T = t :: ts ∧ t.text ≠ "]" ∧ t.text ≠ "#" := by
  obtain ⟨t, lvl, f', e, _, _, h3⟩ := hr T hT 0 (Nat.zero_le _) [] ⟨0, 0⟩ trivial (2 * T.length + 3) (by omega)
  obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
  have hl : loop ops (g + 1) 0 t lvl ⟨[], ⟨0, 0⟩⟩ = .ok (t, ⟨[], ⟨0, 0⟩⟩) := by unfold loop; rfl
  rw [hl] at e
  cases T with
  | nil => unfold expr at e; cases e
  | cons a as =>
    refine ⟨a, as, rfl, ?_, ?_⟩ <;> intro ha <;> unfold expr at e
    · have h1 := prefixOf_bad ht (w := "]") (.inl (by decide))
      simp [ha, h1, isName] at e
      cases e
    · have h1 := prefixOf_bad ht (w := "#") (.inl (by decide))
      simp [ha, h1, isName] at e
      cases e

/-! ## 1 段ずつ -/

theorem expr_anon {ops : Ops} (ht : Table ops) {f m eof} {t : Token} {R} {follow}
    (hw : t.text = "_") (hn : Next ops follow R) :
    expr ops (f + 1) m ⟨t :: R, eof⟩ = loop ops f m (.node t.span (.sym "_") []) atomLevel ⟨R, eof⟩ := by
  have h1 := prefixOf_bad ht (w := "_") (.inl (by decide))
  have h2 : (R.head?.any fun n => n.glued && n.text.toList.head?.any isWordChar) = false := by
    cases R with
    | nil => rfl
    | cons a as =>
      have := hn.2.1
      cases hg : a.glued with
      | false => simp [hg]
      | true =>
        have := this hg
        simp [isClose] at this
        rcases this with h | h | h | h <;> rw [List.head?_cons, Option.any_some, h, hg] <;> chars
  unfold expr
  simp [hw, h1, h2]

theorem isName_ne {w : String} (h : isName w = true) : w ≠ "(" ∧ w ≠ "_" ∧ w ≠ "[" ∧ w ≠ "]" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h' <;> subst h' <;> simp [isName] at h

theorem prefixOf_free {ops : Ops} {w : String} (ht : Table ops) (h : ops.reserved w = false) :
    ops.prefixOf w = none := by
  cases e : ops.prefixOf w with
  | none => rfl
  | some p =>
    obtain ⟨h1, h2, _, h4⟩ := prefixOf_some e
    exfalso
    have : ops.reserved w = true := by
      unfold Ops.reserved; rw [List.any_eq_true]
      refine ⟨p, h1, ?_⟩
      rw [isOp_iff.1 h2, Bool.and_eq_true]
      exact ⟨by decide, by simpa using h4 ▸ lead_mem (ht.fine p h1 h2).shape⟩
    rw [h] at this; cases this

theorem expr_name {ops : Ops} (ht : Table ops) {f m eof} {t : Token} {R} {follow}
    (hr : ops.reserved t.text = false) (hi : isName t.text = true) (hn : Next ops follow R) :
    expr ops (f + 1) m ⟨t :: R, eof⟩ = loop ops f m (.node t.span (.sym t.text) []) atomLevel ⟨R, eof⟩ := by
  have h1 := prefixOf_free ht hr
  obtain ⟨n1, n2, n3, _⟩ := isName_ne hi
  unfold expr
  cases R with
  | nil => simp [h1, n1, n2, n3, hr, hi]
  | cons a as =>
    have : (a.text == "[" && !a.detached) = false := by
      by_cases h : a.text = "["
      · simp [h, hn.1 h]
      · simp [h]
    simp [h1, n1, n2, n3, hr, hi, this]

theorem expr_args {ops : Ops} (ht : Table ops) {f m eof} {t b : Token} {T R cs stop}
    (hr : ops.reserved t.text = false) (hi : isName t.text = true)
    (hb : b.text = "[") (hd : b.detached = false)
    (hc : children ops f ⟨T ++ R, eof⟩ = .ok (cs, stop, ⟨R, eof⟩)) :
    expr ops (f + 1) m ⟨t :: b :: T ++ R, eof⟩ =
      loop ops f m (.node ⟨t.span.start, stop⟩ (.sym t.text) cs) atomLevel ⟨R, eof⟩ := by
  have h1 := prefixOf_free ht hr
  obtain ⟨n1, n2, n3, _⟩ := isName_ne hi
  unfold expr
  simp [h1, n1, n2, n3, hr, hi, hb, hd, hc, bind, Except.bind]

theorem expr_paren {ops : Ops} (ht : Table ops) {f m eof} {t b : Token} {T R} {e : Tree}
    (hw : t.text = "(") (hb : b.text = ")")
    (he : expr ops f 0 ⟨T ++ b :: R, eof⟩ = .ok (e, ⟨b :: R, eof⟩)) :
    expr ops (f + 1) m ⟨t :: T ++ b :: R, eof⟩ =
      loop ops f m (e.setAnn ⟨t.span.start, b.span.stop⟩) atomLevel ⟨R, eof⟩ := by
  have h1 := prefixOf_bad ht (w := "(") (.inl (by decide))
  unfold expr
  simp [hw, h1, he, bind, Except.bind, State.expect, hb, pure, Except.pure]

theorem expr_list {ops : Ops} (ht : Table ops) {f m eof} {t : Token} {T R} {e : Tree}
    (hw : t.text = "[") (he : listTail ops f t.span.start ⟨T ++ R, eof⟩ = .ok (e, ⟨R, eof⟩)) :
    expr ops (f + 1) m ⟨t :: T ++ R, eof⟩ = loop ops f m e atomLevel ⟨R, eof⟩ := by
  have h1 := prefixOf_bad ht (w := "[") (.inl (by decide))
  unfold expr
  simp [hw, h1, he, bind, Except.bind]

theorem expr_prefix {ops : Ops} {f m eof} {t : Token} {T R args stop} {o : Op}
    (hp : ops.prefixOf t.text = some o) (hm : m ≤ o.level)
    (hh : holes ops f o o.names.tail t.span.stop ⟨T ++ R, eof⟩ = .ok (args, stop, ⟨R, eof⟩)) :
    expr ops (f + 1) m ⟨t :: T ++ R, eof⟩ =
      loop ops f m (.node ⟨t.span.start, stop⟩ (.mix o.pattern) args) o.level ⟨R, eof⟩ := by
  unfold expr
  simp [hp, Nat.not_lt.2 hm, hh, bind, Except.bind]

theorem loop_infix {ops : Ops} {f m eof lvl} {l : Tree} {t : Token} {T R args stop} {o : Op}
    (hp : ops.infixOf t.text = some o) (hm : m ≤ o.prec) (hl : o.leftMin ≤ lvl)
    (hh : holes ops f o o.names.tail t.span.stop ⟨T ++ R, eof⟩ = .ok (args, stop, ⟨R, eof⟩)) :
    loop ops (f + 1) m l lvl ⟨t :: T ++ R, eof⟩ =
      loop ops f m (.node ⟨l.ann.start, stop⟩ (.mix o.pattern) (l :: args)) o.prec ⟨R, eof⟩ := by
  conv => lhs; unfold loop
  simp [hp, Nat.not_lt.2 hm, Nat.not_lt.2 hl, hh, bind, Except.bind]

theorem loop_app {ops : Ops} {f m eof lvl} {l a : Tree} {t : Token} {T R} {o : Op}
    (hp : ops.infixOf t.text = none) (hj : ops.juxta = some o) (hm : m ≤ o.prec) (hl : o.leftMin ≤ lvl)
    (hd : t.detached = false) (hg : t.glued = false) (hs : startsArg ops o t.text = true)
    (hh : expr ops f o.rightMin ⟨t :: T ++ R, eof⟩ = .ok (a, ⟨R, eof⟩)) :
    loop ops (f + 1) m l lvl ⟨t :: T ++ R, eof⟩ =
      loop ops f m (.node ⟨l.ann.start, a.ann.stop⟩ (.mix o.pattern) [l, a]) o.prec ⟨R, eof⟩ := by
  conv => lhs; unfold loop
  simp only [List.cons_append] at hh
  simp [hp, hj, hd, hg, hs, Nat.not_lt.2 hm, Nat.not_lt.2 hl, hh, bind, Except.bind]

end Mixfix
