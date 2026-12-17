import Mixfix

/-!
# 語の列を文字列にして読むと、同じ語の列に戻る

`render` と `lex` の往復。空白なしで並べてよいのは、片方が括弧や区切りのとき（`Good`）。
-/
namespace Mixfix

/-! ## 文字の分類 -/

/-- 具体的な文字の種類を計算する。 -/
macro "chars" : tactic =>
  `(tactic| simp [classify, isWordChar, isSymbolChar, isSolo, String.contains_char_eq])

theorem isSolo_cases {c : Char} (h : isSolo c = true) :
    c = '(' ∨ c = ')' ∨ c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = ',' ∨ c = '.' ∨ c = '_' ∨
      c = '#' ∨ c = ';' := by
  simpa [isSolo, String.contains_char_eq] using h

theorem solo_not_space {c : Char} (h : isSolo c = true) : c.isWhitespace = false := by
  rcases isSolo_cases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem class_not_space {c : Char} (h : classify c ≠ 0) : c.isWhitespace = false := by
  cases hw : c.isWhitespace with
  | false => rfl
  | true =>
    exfalso; apply h
    have hc : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by
      simpa [Char.isWhitespace, or_assoc] using hw
    rcases hc with h | h | h | h <;> subst h <;> chars <;> decide

theorem word_not_solo {c : Char} (h : classify c = 1) : isSolo c = false := by
  cases hs : isSolo c with
  | false => rfl
  | true =>
    exfalso
    rcases isSolo_cases hs with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      subst h' <;> revert h <;> chars <;> decide

theorem word_not_dash {c : Char} (h : classify c = 1) : c ≠ '-' := by
  intro h'; subst h'; revert h; chars <;> decide

/-! ## 状態 -/

/-- コメントや横線の途中ではない。 -/
structure Ready (s : LexState) : Prop where
  dashes : s.dashes = none
  blocks : s.blocks = []
  comment : s.comment = false

/-- 最後の語の終わりは、今の位置より後ろではない。 -/
def Behind (s : LexState) : Prop := ∀ t, s.toks.back? = some t → t.span.stop.col ≤ s.pos.col

theorem isEmpty_false {s : String} : s.isEmpty = false ↔ s ≠ "" := by
  rw [← Bool.not_eq_true, String.isEmpty_iff]

theorem flush_ready {s : LexState} (h : Ready s) : Ready s.flush := by
  unfold LexState.flush; split
  · exact h
  · exact ⟨h.1, h.2, h.3⟩

theorem flush_cur (s : LexState) : s.flush.cur = "" := by
  unfold LexState.flush; split
  · rename_i h; exact String.isEmpty_iff.1 h
  · rfl

theorem flush_pos (s : LexState) : s.flush.pos = s.pos := by
  unfold LexState.flush; split <;> rfl

theorem flush_glued (s : LexState) : s.flush.glued = s.glued := by
  unfold LexState.flush; split <;> rfl

theorem flush_of_empty {s : LexState} (h : s.cur = "") : s.flush = s := by
  unfold LexState.flush; rw [ite_eq_left (String.isEmpty_iff.2 h)]

theorem flush_behind {s : LexState} (h : Behind s) : Behind s.flush := by
  unfold LexState.flush; split
  · exact h
  · intro t ht
    simp at ht
    subst ht; exact Nat.le_refl _

/-! ## 1 文字ずつ -/

theorem pos_eq {p q : Pos} (h : (p == q) = true) : p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  have : (a == a' && b == b') = true := h
  simp at this
  rw [this.1, this.2]

theorem step_space {s : LexState} (h : Ready s) :
    s.step ' ' = .ok { s.flush with pos := ⟨s.pos.line, s.pos.col + 1⟩, glued := false } := by
  have hw : (' ' : Char).isWhitespace = true := by decide
  have hp := flush_pos s
  unfold LexState.step LexState.read
  simp [h.dashes, h.blocks, h.comment, hw, LexState.advance, hp]

theorem step_solo {s : LexState} {c : Char} (h : Ready s) (hc : isSolo c = true)
    (hsemi : c = ';' → ∀ t, s.flush.toks.back? = some t → t.text = ";" → t.span.stop ≠ s.pos) :
    ∃ sp g, s.step c = .ok { s.flush with
      pos := ⟨s.pos.line, s.pos.col + 1⟩,
      toks := s.flush.toks.push ⟨c.toString, ⟨s.pos, ⟨s.pos.line, s.pos.col + 1⟩⟩, g, false, false, false⟩,
      glued := sp } ∧ g = s.glued := by
  have hw := solo_not_space hc
  have hn : c ≠ '\n' := by intro h'; subst h'; revert hc; chars
  have hp := flush_pos s
  have hg := flush_glued s
  refine ⟨true, s.glued, ?_, rfl⟩
  unfold LexState.step LexState.read
  simp only [h.dashes, h.blocks, h.comment, hw, hc, Bool.false_eq_true, ite_false, ite_true, LexState.solo]
  have hpush : pushSolo s.flush.toks s.pos ⟨s.pos.line, s.pos.col + 1⟩ s.glued c =
      s.flush.toks.push ⟨c.toString, ⟨s.pos, ⟨s.pos.line, s.pos.col + 1⟩⟩, s.glued, false, false, false⟩ := by
    unfold pushSolo
    split
    · rename_i t ht
      refine ite_eq_right ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact hsemi h1 t ht h2 (pos_eq h3)
    · rfl
  simp [LexState.advance, hn, hp, hg, hpush]

/-- 語の 1 文字目。 -/
theorem step_first {s : LexState} {c : Char} (h : Ready s) (hk : classify c ≠ 0)
    (hs : isSolo c = false) (hcur : s.cur = "") :
    s.step c = .ok { s with
      pos := ⟨s.pos.line, s.pos.col + 1⟩, cur := "".push c, curStart := s.pos, curGlued := s.glued,
      glued := true } := by
  have hw := class_not_space hk
  have hn : c ≠ '\n' := by intro h'; subst h'; revert hk; chars <;> decide
  have he : s.cur.isEmpty = true := String.isEmpty_iff.2 hcur
  unfold LexState.step LexState.read LexState.letter
  simp [LexState.advance, hw, hs, hn, hk, flush_of_empty hcur, hcur, h.dashes, h.blocks, h.comment]

/-- 語の 2 文字目から。 -/
theorem step_more {s : LexState} {c a : Char} {cs : List Char} (h : Ready s) (hk : classify c ≠ 0)
    (hs : isSolo c = false) (hcur : s.cur.toList = a :: cs) (ha : classify a = classify c)
    (hd : c = '-' → s.cur.toList.getLast? ≠ some '-' ∧ s.cur.toList.getLast? ≠ some '/') :
    s.step c = .ok { s with
      pos := ⟨s.pos.line, s.pos.col + 1⟩, cur := s.cur.push c, glued := true } := by
  have hw := class_not_space hk
  have hn : c ≠ '\n' := by intro h'; subst h'; revert hk; chars <;> decide
  have hne : s.cur ≠ "" := by intro h'; rw [h'] at hcur; simp at hcur
  have he : s.cur.isEmpty = false := isEmpty_false.2 hne
  have hf : s.cur.front = a := by simp [String.front?_eq, hcur]
  have hb : c = '-' → s.cur.back ≠ '-' ∧ s.cur.back ≠ '/' := by
    intro h'
    have := hd h'
    have hl : s.cur.toList.getLast? = some s.cur.back := by
      simp only [String.back_eq, String.back?_eq, hcur]
      simp [List.getLast?_cons]
    rw [hl] at this
    simpa using this
  have hcond : (c == '-' && !s.cur.isEmpty && (s.cur.back == '-' || s.cur.back == '/')) = false := by
    by_cases h' : c = '-'
    · have := hb h'
      simp only [beq_eq_false_iff_ne.2 this.1, beq_eq_false_iff_ne.2 this.2]; simp
    · simp [h']
  unfold LexState.step LexState.read LexState.letter
  rw [he] at hcond
  simp only [h.dashes, h.blocks, h.comment, hw, hs, hcond, hf, ha, he, LexState.advance]
  simp [hn, hk, he, h.dashes, h.blocks, h.comment]

/-! ## 1 語ずつ -/

/-- 語の残りの文字を読む。 -/
theorem steps_more : ∀ (cs : List Char) (s : LexState) (a : Char) (as : List Char) (k : Nat),
    Ready s → k ≠ 0 → s.cur.toList = a :: as → classify a = k →
    (∀ c ∈ cs, classify c = k ∧ isSolo c = false) →
    (k = 1 ∨ noComment ((a :: as).getLast (by simp) :: cs) = true) →
    ∃ s', cs.foldlM LexState.step s = .ok s' ∧ Ready s' ∧ s'.cur.toList = s.cur.toList ++ cs ∧
      s'.toks = s.toks ∧ s'.curGlued = s.curGlued ∧ s.pos.col ≤ s'.pos.col ∧
      s'.curStart = s.curStart ∧ s'.pos.line = s.pos.line
  | [], s, _, _, _, h, _, _, _, _, _ => ⟨s, rfl, h, by simp, rfl, rfl, Nat.le_refl _, rfl, rfl⟩
  | c :: cs, s, a, as, k, h, hk, hcur, ha, hcs, hcom => by
    have hc := hcs c (by simp)
    have hlast : s.cur.toList.getLast? = some ((a :: as).getLast (by simp)) := by
      rw [hcur, List.getLast?_eq_some_getLast]
    have hstep := step_more (c := c) h (by rw [hc.1]; exact hk) hc.2 hcur (by rw [ha, hc.1]) (by
      intro hd
      rcases hcom with h1 | h1
      · exact absurd hd (word_not_dash (by rw [hc.1, h1]))
      · simp only [noComment, Bool.and_eq_true] at h1
        have := h1.1
        rw [hlast]
        simp [hd] at this
        simpa using this)
    have hcur' : (s.cur.push c).toList = a :: (as ++ [c]) := by
      rw [String.toList_push, hcur]; rfl
    obtain ⟨s', e, r, c1, c2, c3, c4, c5, c6⟩ := steps_more cs
      { s with pos := ⟨s.pos.line, s.pos.col + 1⟩, cur := s.cur.push c, glued := true }
      a (as ++ [c]) k ⟨h.1, h.2, h.3⟩ hk hcur' ha (fun x hx => hcs x (by simp [hx])) (by
        rcases hcom with h1 | h1
        · exact .inl h1
        · simp only [noComment, Bool.and_eq_true] at h1
          right
          have : (a :: (as ++ [c])).getLast (by simp) = c := by
            simp [List.getLast_cons]
          rw [this]; exact h1.2)
    refine ⟨s', ?_, r, ?_, c2, c3, ?_, c5, c6⟩
    · rw [List.foldlM_cons, hstep]; exact e
    · rw [c1, String.toList_push]; simp
    · exact Nat.le_trans (Nat.le_succ _) c4

/-- `s` までに読んだ語。 -/
def LexState.done (s : LexState) : List Token := s.flush.toks.toList

/-- すぐ次に `;` が来ても `;;` にならない。 -/
def Fresh (s : LexState) : Prop :=
  s.cur = "" ∧ ∀ t, s.toks.back? = some t → t.text = ";" → t.span.stop ≠ s.pos

/-- 1 語を読む。直前の語に続けて書くのは、`Fresh` か、1 文字の区切りのとき。 -/
theorem read_word {s : LexState} {w : String} (h : Ready s) (hb : Behind s) (hw : oneWord w = true)
    (hf : Fresh s ∨ ∃ c, w.toList = [c] ∧ isSolo c = true ∧ c ≠ ';') :
    ∃ s' t, w.toList.foldlM LexState.step s = .ok s' ∧ Ready s' ∧ Behind s' ∧
      s'.done = s.done ++ [t] ∧ t.text = w ∧ t.glued = s.glued ∧ t.detached = false ∧
      ((∃ c, w.toList = [c] ∧ isSolo c = true ∧ c ≠ ';') → Fresh s') ∧
      t.span = ⟨s.pos, s'.pos⟩ ∧ s'.pos.line = s.pos.line ∧ s.pos.col < s'.pos.col := by
  by_cases hsolo : ∃ c, w.toList = [c] ∧ isSolo c = true
  · obtain ⟨c, e, hc⟩ := hsolo
    have hwc : w = c.toString := by
      rw [← String.toList_inj, e]; simp [Char.toString]
    obtain ⟨_, g, e1, e2⟩ := step_solo h hc (by
      intro h1 t ht
      rcases hf with hf | ⟨c', e', _, hne⟩
      · rw [flush_of_empty hf.1] at ht; exact hf.2 t ht
      · rw [e] at e'; cases e'; exact absurd h1 hne)
    have hcur := flush_cur s
    refine ⟨_, ⟨c.toString, ⟨s.pos, ⟨s.pos.line, s.pos.col + 1⟩⟩, g, false, false, false⟩,
      by rw [e, List.foldlM_cons, e1]; rfl, ?_, ?_, ?_, hwc.symm, e2, rfl, ?_, ?_⟩
    · have := flush_ready h; exact ⟨this.1, this.2, this.3⟩
    · intro t ht; simp at ht; subst ht; exact Nat.le_refl _
    · unfold LexState.done
      rw [flush_of_empty (by exact hcur)]; simp
    · rintro ⟨c', e', _, hne⟩
      rw [e] at e'; cases e'
      refine ⟨hcur, ?_⟩
      intro t ht ht'; simp at ht; subst ht
      exfalso; apply hne
      have : c.toString = ";" := ht'
      rw [← String.toList_inj] at this
      simpa [Char.toString] using this
    · exact ⟨rfl, rfl, Nat.lt_succ_self _⟩
  · have hf : Fresh s := by
      rcases hf with hf | ⟨c, e, hc, _⟩
      · exact hf
      · exact absurd ⟨c, e, hc⟩ hsolo
    -- 1 文字目と残りに分け、文字の種類がそろっていることを取り出す
    have key : ∃ a as, w.toList = a :: as ∧ classify a ≠ 0 ∧ isSolo a = false ∧
        (∀ c ∈ as, classify c = classify a ∧ isSolo c = false) ∧
        (classify a = 1 ∨ noComment (a :: as) = true) := by
      unfold oneWord at hw
      split at hw
      · cases hw
      · rename_i c e
        have hns : isSolo c = false := by
          cases hh : isSolo c with
          | false => rfl
          | true => exact absurd ⟨c, e, hh⟩ hsolo
        simp [hns] at hw
        exact ⟨c, [], e, hw, hns, by simp, .inr rfl⟩
      · rename_i h0 h1
        cases e : w.toList with
        | nil => exact absurd e h0
        | cons a as =>
          rw [e] at hw
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
            Bool.not_eq_true'] at hw
          rcases hw with hw | ⟨hw, hn⟩
          · have ha := hw a (by simp)
            refine ⟨a, as, rfl, by rw [ha]; decide, word_not_solo ha, ?_, .inl ha⟩
            intro c hc
            have := hw c (by simp [hc])
            exact ⟨by rw [this, ha], word_not_solo this⟩
          · have ha := hw a (by simp)
            refine ⟨a, as, rfl, by rw [ha.1]; decide, ha.2, ?_, .inr hn⟩
            intro c hc
            have := hw c (by simp [hc])
            exact ⟨by rw [this.1, ha.1], this.2⟩
    obtain ⟨a, as, e, hk, hs, has, hcom⟩ := key
    have hstep := step_first h hk hs hf.1
    obtain ⟨s', e', r, c1, c2, c3, c4, c5, c6⟩ := steps_more as
      { s with pos := ⟨s.pos.line, s.pos.col + 1⟩, cur := "".push a, curStart := s.pos,
               curGlued := s.glued, glued := true }
      a [] (classify a) ⟨h.1, h.2, h.3⟩ hk (by simp) rfl has (by simpa using hcom)
    have hcur' : s'.cur = w := by
      rw [← String.toList_inj, c1, e]; simp
    have hne : s'.cur.isEmpty = false := by
      apply isEmpty_false.2; intro h'; rw [hcur'] at h'; rw [h'] at e; simp at e
    refine ⟨s', ⟨s'.cur, ⟨s'.curStart, s'.pos⟩, s'.curGlued, false, false, false⟩, ?_, r, ?_, ?_, hcur', c3, rfl, ?_,
      by rw [c5], c6, c4⟩
    · rw [e, List.foldlM_cons, hstep]; exact e'
    · intro t ht
      rw [c2] at ht
      exact Nat.le_trans (hb t ht) (Nat.le_trans (Nat.le_succ _) c4)
    · unfold LexState.done
      rw [flush_of_empty hf.1]
      unfold LexState.flush
      simp [hne, c2]
    · rintro ⟨c, e1, hc, _⟩; exact absurd ⟨c, e1, hc⟩ hsolo

/-! ## 語の列 -/

/-- 語の直後に、空白なしで次の語を書いてよい語。 -/
def isOpen (w : String) : Bool := w == "(" || w == "["
/-- 前の語の直後に、空白なしで書いてよい語。 -/
def isClose (w : String) : Bool := [")", "]", "[", ","].contains w

/-- 並べて書いても、語がくっつかない。`o` は、すぐ前が開き括弧（か、先頭）かどうか。 -/
def Good : Bool → List Piece → Prop
  | _, [] => True
  | o, p :: ps =>
    oneWord p.text = true ∧ (p.glued = true → o = true ∨ isClose p.text = true) ∧ Good (isOpen p.text) ps

/-- トークンの列が、語の列を表す。空白がないと言えるのは、`glued` の語だけ。 -/
def Fits : List Token → List Piece → Prop
  | [], [] => True
  | t :: ts, p :: ps => t.text = p.text ∧ (t.glued = true → p.glued = true) ∧ t.detached = false ∧ Fits ts ps
  | _, _ => False

/-- 1 行 `L` に並ぶ語の位置。`p` は前の語の終わりの桁で、間の空白は多くても 1 つ。
`g` は、先頭の語が `glued` でもよいか。 -/
def Placed (L : Nat) : Nat → Bool → List Token → Prop
  | _, _, [] => True
  | p, g, t :: ts => t.span.start.line = L ∧ t.span.stop.line = L ∧ p ≤ t.span.start.col ∧
      t.span.start.col ≤ p + 1 ∧ t.span.start.col < t.span.stop.col ∧ (t.glued = true → g = true) ∧
      Placed L t.span.stop.col true ts

theorem placed_mono {L p : Nat} {ts : List Token} {g : Bool} (h : Placed L p g ts) : Placed L p true ts := by
  cases ts with
  | nil => trivial
  | cons t ts => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ => rfl, h.2.2.2.2.2.2⟩

theorem isClose_solo {w : String} (h : isClose w = true) :
    ∃ c, w.toList = [c] ∧ isSolo c = true ∧ c ≠ ';' := by
  simp [isClose] at h
  rcases h with h | h | h | h <;> subst h
  · exact ⟨')', by chars⟩
  · exact ⟨']', by chars⟩
  · exact ⟨'[', by chars⟩
  · exact ⟨',', by chars⟩

theorem isOpen_solo {w : String} (h : isOpen w = true) :
    ∃ c, w.toList = [c] ∧ isSolo c = true ∧ c ≠ ';' := by
  simp [isOpen] at h
  rcases h with h | h <;> subst h
  · exact ⟨'(', by chars⟩
  · exact ⟨'[', by chars⟩

theorem render_cons (p : Piece) (ps : List Piece) :
    render (p :: ps) = (if p.glued then p.text else " " ++ p.text) ++ render ps := rfl

theorem read_pieces : ∀ (ps : List Piece) (o : Bool) (s : LexState),
    Good o ps → Ready s → Behind s → (o = true → Fresh s) →
    ∃ s' ts, (render ps).toList.foldlM LexState.step s = .ok s' ∧ Ready s' ∧
      s'.done = s.done ++ ts ∧ Fits ts ps ∧ Placed s.pos.line s.pos.col s.glued ts
  | [], _, s, _, h, _, _ => ⟨s, [], rfl, h, by simp, trivial, trivial⟩
  | p :: ps, o, s, hg, h, hb, hf => by
    obtain ⟨hw, hgl, hg⟩ := hg
    cases hp : p.glued with
    | true =>
      have hf' : Fresh s ∨ ∃ c, p.text.toList = [c] ∧ isSolo c = true ∧ c ≠ ';' := by
        rcases hgl hp with h1 | h1
        · exact .inl (hf h1)
        · exact .inr (isClose_solo h1)
      obtain ⟨s1, t, e1, r1, b1, d1, t1, t2, t3, f1, q1, q2, q3⟩ := read_word h hb hw hf'
      obtain ⟨s2, ts, e2, r2, d2, g2, q4⟩ := read_pieces ps _ s1 hg r1 b1 (fun ho => f1 (isOpen_solo ho))
      refine ⟨s2, t :: ts, ?_, r2, by rw [d2, d1]; simp, ⟨t1, fun _ => hp, t3, g2⟩, ?_⟩
      · rw [render_cons, hp, ite_eq_left rfl, String.toList_append, List.foldlM_append, e1]; exact e2
      · rw [q2] at q4
        refine ⟨by rw [q1], by rw [q1]; exact q2, by rw [q1]; exact Nat.le_refl _, by rw [q1]; exact Nat.le_succ _,
          by rw [q1]; exact q3, by rw [t2]; exact id, ?_⟩
        rw [q1]; exact placed_mono q4
    | false =>
      have hs := step_space h
      have hb0 := flush_behind hb
      have hp0 := flush_pos s
      have r0 := flush_ready h
      obtain ⟨s1, t, e1, r1, b1, d1, t1, t2, t3, f1, q1, q2, q3⟩ := read_word
        (s := { s.flush with pos := ⟨s.pos.line, s.pos.col + 1⟩, glued := false })
        ⟨r0.1, r0.2, r0.3⟩
        (by intro t ht; have := hb0 t ht; rw [hp0] at this; exact Nat.le_succ_of_le this) hw
        (.inl ⟨flush_cur s, by
          intro t ht _ h'
          have := hb0 t ht
          rw [hp0, h'] at this
          exact absurd this (Nat.not_succ_le_self _)⟩)
      obtain ⟨s2, ts, e2, r2, d2, g2, q4⟩ := read_pieces ps _ s1 hg r1 b1 (fun ho => f1 (isOpen_solo ho))
      have hd0 : LexState.done { s.flush with pos := ⟨s.pos.line, s.pos.col + 1⟩, glued := false } = s.done := by
        unfold LexState.done
        rw [flush_of_empty (by exact flush_cur s)]
      refine ⟨s2, t :: ts, ?_, r2, by rw [d2, d1, hd0]; simp, ⟨t1, ?_, t3, g2⟩, ?_⟩
      · rw [render_cons, hp, ite_eq_right (by simp), String.toList_append, String.toList_append]
        have : (" " : String).toList = [' '] := by simp
        rw [this, List.append_assoc, List.singleton_append, List.foldlM_cons, hs]
        show List.foldlM LexState.step _ _ = _
        rw [List.foldlM_append, e1]; exact e2
      · intro h'; rw [t2] at h'; cases h'
      · rw [q2] at q4
        refine ⟨by rw [q1], by rw [q1]; exact q2, by rw [q1]; exact Nat.le_succ _, by rw [q1]; exact Nat.le_refl _,
          by rw [q1]; exact q3, fun h' => by (rw [t2] at h'; cases h'), ?_⟩
        rw [q1]; exact placed_mono q4

/-- 語の列を文字列にして読むと、同じ語の列になる。 -/
theorem lex_render {ps : List Piece} (h : Good true ps) :
    ∃ ts, lex (render ps) = .ok ts ∧ Fits ts ps ∧ Placed 1 1 false ts := by
  obtain ⟨s', ts, e, r, d, f, q⟩ := read_pieces ps true {} h ⟨rfl, rfl, rfl⟩
    (by intro t ht; simp at ht) (fun _ => ⟨rfl, by intro t ht; simp at ht⟩)
  refine ⟨ts, ?_, f, q⟩
  have hd : LexState.done {} = [] := by unfold LexState.done; rw [flush_of_empty rfl]
  rw [hd] at d
  unfold lex
  rw [e]
  have he : s'.endDashes = s' := by unfold LexState.endDashes; rw [r.1]
  have : lexEnd s' = .ok ts := by
    unfold lexEnd; rw [r.2, he]; exact congrArg Except.ok d
  exact this

end Mixfix
