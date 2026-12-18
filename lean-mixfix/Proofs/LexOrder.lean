import Proofs.ItemRead

/-!
# `lex` の語は、前から順に並ぶ

項目の区切りの定理（`split_iff`）の前提 `Ordered` を、`lex` の結果について示す。見るのは行だけ。
-/
namespace Mixfix.Spec
open File

theorem ordered_snoc : ∀ {p : Option Token} {l : List Token} {t : Token}, Ordered p l →
    t.span.start.line ≤ t.span.stop.line →
    (∀ a, (l.getLast?.or p) = some a → a.span.start.line ≤ t.span.start.line) → Ordered p (l ++ [t])
  | p, [], t, _, h1, h2 => ⟨h1, fun a e => h2 a (by simpa using e), trivial⟩
  | p, u :: l, t, ⟨o1, o2, o3⟩, h1, h2 => by
    refine ⟨o1, o2, ordered_snoc o3 h1 ?_⟩
    intro a e
    apply h2 a
    cases l with
    | nil => simpa using e
    | cons v l =>
      simp only [List.getLast?_cons_cons] at e ⊢
      cases hx : (v :: l).getLast? with
      | none => simp at hx
      | some x => rw [hx] at e; simpa using e

theorem ordered_dropLast : ∀ {p : Option Token} {l : List Token}, Ordered p l → Ordered p l.dropLast
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: v :: l, ⟨o1, o2, o3⟩ => ⟨o1, o2, ordered_dropLast (l := v :: l) o3⟩

theorem ordered_last {old new : Token} (hs : new.span.start = old.span.start)
    (h1 : new.span.start.line ≤ new.span.stop.line) :
    ∀ {p : Option Token} (ys : List Token), Ordered p (ys ++ [old]) → Ordered p (ys ++ [new])
  | p, [], ⟨_, o2, _⟩ => ⟨h1, fun a e => by rw [hs]; exact o2 a e, trivial⟩
  | p, y :: ys, ⟨o1, o2, o3⟩ => ⟨o1, o2, ordered_last hs h1 ys o3⟩

/-- `l` の最後が `old` のとき、最後を、始まりの同じ `new` に替えてもよい。 -/
theorem ordered_replace {l : List Token} {old new : Token} (h : Ordered none l) (hl : l.getLast? = some old)
    (hs : new.span.start = old.span.start) (h1 : new.span.start.line ≤ new.span.stop.line) :
    Ordered none (l.dropLast ++ [new]) := by
  rw [List.getLast?_eq_some_iff] at hl
  obtain ⟨ys, rfl⟩ := hl
  rw [List.dropLast_concat]
  exact ordered_last hs h1 ys h

/-- 字句解析の途中の状態の不変条件（行だけ）。 -/
structure LInv (s : LexState) : Prop where
  ord : Ordered none s.toks.toList
  pos : ∀ t, s.toks.toList.getLast? = some t → t.span.start.line ≤ s.pos.line
  cur : s.cur ≠ "" → s.curStart.line ≤ s.pos.line ∧
    ∀ t, s.toks.toList.getLast? = some t → t.span.start.line ≤ s.curStart.line
  dash : ∀ st n g, s.dashes = some (st, n, g) → st.line ≤ s.pos.line ∧
    ∀ t, s.toks.toList.getLast? = some t → t.span.start.line ≤ st.line
  dcur : ∀ st n g, s.dashes = some (st, n, g) → s.cur = ""

theorem linv_init : LInv {} := ⟨trivial, by simp, by simp, by simp, by simp⟩

theorem advance_line (s : LexState) (c : Char) : s.pos.line ≤ (s.advance c).pos.line := by
  unfold LexState.advance; split <;> simp

theorem LInv.advance {s : LexState} (h : LInv s) (c : Char) : LInv (s.advance c) := by
  have e := advance_line s c
  have ht : (s.advance c).toks = s.toks := by unfold LexState.advance; split <;> rfl
  have hc : (s.advance c).cur = s.cur := by unfold LexState.advance; split <;> rfl
  have hs : (s.advance c).curStart = s.curStart := by unfold LexState.advance; split <;> rfl
  have hd : (s.advance c).dashes = s.dashes := by unfold LexState.advance; split <;> rfl
  refine ⟨by rw [ht]; exact h.ord, ?_, ?_, ?_, ?_⟩
  · intro t et; rw [ht] at et; have := h.pos t et; omega
  · intro hn; rw [hc] at hn; rw [hs, ht]; have := h.cur hn; exact ⟨by omega, this.2⟩
  · intro st n g ed; rw [hd] at ed; rw [ht]; have := h.dash st n g ed; exact ⟨by omega, this.2⟩
  · intro st n g ed; rw [hd] at ed; rw [hc]; exact h.dcur st n g ed

/-- 語を 1 つ足す。足す語の始まりは、今までの最後の語の始まりより前でなく、終わりは今の位置。 -/
theorem ord_push {s : LexState} (h : LInv s) {t : Token} (h1 : t.span.start.line ≤ t.span.stop.line)
    (h2 : ∀ a, s.toks.toList.getLast? = some a → a.span.start.line ≤ t.span.start.line) :
    Ordered none (s.toks.push t).toList := by
  rw [Array.toList_push]
  exact ordered_snoc h.ord h1 (by simpa using h2)

theorem LInv.flush {s : LexState} (h : LInv s) (hd : s.dashes = none) :
    LInv s.flush ∧ s.flush.cur = "" ∧ s.flush.pos = s.pos ∧ s.flush.dashes = s.dashes ∧
      ∀ t, s.flush.toks.toList.getLast? = some t → t.span.start.line ≤ s.pos.line ∧
        (s.cur = "" → ∀ a, s.toks.toList.getLast? = some a → a.span.start.line ≤ t.span.start.line) := by
  unfold LexState.flush
  split
  · rename_i he
    have he : s.cur = "" := String.isEmpty_iff.1 he
    exact ⟨h, he, rfl, rfl, fun t et => ⟨h.pos t et, fun _ a ea => by rw [et] at ea; cases ea; exact Nat.le_refl _⟩⟩
  · rename_i he
    have hn : s.cur ≠ "" := fun e => he (String.isEmpty_iff.2 e)
    obtain ⟨c1, c2⟩ := h.cur hn
    refine ⟨⟨ord_push h c1 c2, ?_, by simp, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
    · intro t et; simp at et; subst et; exact c1
    · intro st n g ed; simp [hd] at ed
    · intro st n g ed; simp [hd] at ed
    · intro t et; simp at et; subst et; exact ⟨c1, fun e => absurd e hn⟩

/-- 位置の行だけを変えずに、ほかの欄を変えてもよい。 -/
theorem LInv.mk' {s s' : LexState} (h : LInv s) (ht : s'.toks = s.toks) (hc : s'.cur = s.cur)
    (hs : s'.curStart = s.curStart) (hp : s.pos.line ≤ s'.pos.line) (hd : s'.dashes = s.dashes) : LInv s' := by
  refine ⟨by rw [ht]; exact h.ord, ?_, ?_, ?_, ?_⟩
  · intro t et; rw [ht] at et; have := h.pos t et; omega
  · intro hn; rw [hc] at hn; rw [hs, ht]; have := h.cur hn; exact ⟨by omega, this.2⟩
  · intro st n g ed; rw [hd] at ed; rw [ht]; have := h.dash st n g ed; exact ⟨by omega, this.2⟩
  · intro st n g ed; rw [hd] at ed; rw [hc]; exact h.dcur st n g ed

theorem LInv.solo {s : LexState} (h : LInv s) (hd : s.dashes = none) (c : Char) : LInv (s.solo c) := by
  obtain ⟨h1, hc1, hp1, hd1, hl1⟩ := h.flush hd
  have h2 := h1.advance c
  unfold LexState.solo
  dsimp only
  have hp2 := advance_line s.flush c
  have ht2 : (s.flush.advance c).toks = s.flush.toks := by unfold LexState.advance; split <;> rfl
  have hc2 : (s.flush.advance c).cur = "" := by rw [← hc1]; unfold LexState.advance; split <;> rfl
  have hd2 : (s.flush.advance c).dashes = none := by rw [← hd]; rw [← hd1]; unfold LexState.advance; split <;> rfl
  generalize s.flush.advance c = s2 at h2 hp2 ht2 hc2 hd2
  rw [hp1] at hp2
  have key : ∀ T : Array Token, T = s2.toks → (∀ t, T.toList.getLast? = some t → t.span.start.line ≤ s.pos.line) →
      Ordered none T.toList → LInv { s2 with toks := pushSolo T s.flush.pos s2.pos s.flush.glued c, glued := true } := by
    intro T eT hT oT
    rw [hp1]
    unfold pushSolo
    rw [back_eq]
    split
    · rename_i t et
      split
      · rename_i hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        have hs : t.span.stop = s.pos := pos_beq.1 hx.2
        have e1 := hT t et
        refine ⟨?_, ?_, by simp [hc2], by simp [hd2], by simp [hd2]⟩
        · show Ordered none (T.pop.push _).toList
          rw [Array.toList_push, Array.toList_pop]
          exact ordered_replace oT et rfl (by simp; omega)
        · intro u eu; simp at eu; subst eu; simp; omega
      · refine ⟨?_, ?_, by simp [hc2], by simp [hd2], by simp [hd2]⟩
        · show Ordered none (T.push _).toList
          rw [Array.toList_push]
          exact ordered_snoc oT (by simp; omega) (by intro a e; simp [et] at e; subst e; simpa using hT t et)
        · intro u eu; simp at eu; subst eu; simp; omega
    · rename_i et
      refine ⟨?_, ?_, by simp [hc2], by simp [hd2], by simp [hd2]⟩
      · show Ordered none (T.push _).toList
        rw [Array.toList_push]
        exact ordered_snoc oT (by simp; omega) (by intro a e; simp [et] at e)
      · intro u eu; simp at eu; subst eu; simp; omega
  exact key s2.toks rfl (fun t et => by rw [ht2] at et; exact (hl1 t et).1) (by rw [ht2]; exact h1.ord)

theorem LInv.letter {s : LexState} (h : LInv s) (hd : s.dashes = none) (c : Char) : LInv (s.letter c) := by
  unfold LexState.letter
  dsimp only
  -- 1 段目: 必要なら今の語を終える
  obtain ⟨s1, e1, h1, hd1, hp1⟩ : ∃ s1, (if (!s.cur.isEmpty && classify s.cur.front == classify c) = true then s
      else s.flush) = s1 ∧ LInv s1 ∧ s1.dashes = none ∧ s1.pos = s.pos := by
    split
    · exact ⟨s, rfl, h, hd, rfl⟩
    · obtain ⟨h1, _, hp, hd1, _⟩ := h.flush hd
      exact ⟨_, rfl, h1, by rw [hd1, hd], hp⟩
  rw [e1]
  -- 2 段目: 語の始まりを決める
  obtain ⟨s2, e2, h2, hd2, hc2⟩ : ∃ s2, (if s1.cur.isEmpty = true then { s1 with curStart := s1.pos, curGlued := s1.glued }
      else s1) = s2 ∧ LInv s2 ∧ s2.dashes = none ∧
      (s2.curStart.line ≤ s2.pos.line ∧ ∀ t, s2.toks.toList.getLast? = some t → t.span.start.line ≤ s2.curStart.line) := by
    split
    · rename_i he
      refine ⟨_, rfl, ⟨h1.ord, h1.pos, ?_, by simp [hd1], by simp [hd1]⟩, hd1, Nat.le_refl _, h1.pos⟩
      intro _; exact ⟨Nat.le_refl _, h1.pos⟩
    · rename_i he
      have hn : s1.cur ≠ "" := fun e => he (String.isEmpty_iff.2 e)
      exact ⟨s1, rfl, h1, hd1, h1.cur hn⟩
  rw [e2]
  have hp := advance_line s2 c
  have ht : (s2.advance c).toks = s2.toks := by unfold LexState.advance; split <;> rfl
  have hs : (s2.advance c).curStart = s2.curStart := by unfold LexState.advance; split <;> rfl
  have hdd : (s2.advance c).dashes = none := by rw [← hd2]; unfold LexState.advance; split <;> rfl
  refine ⟨by rw [ht]; exact h2.ord, ?_, ?_, by simp [hdd], by simp [hdd]⟩
  · intro t et; rw [ht] at et; have := h2.pos t et
    show t.span.start.line ≤ (s2.advance c).pos.line; omega
  · intro _
    refine ⟨show (s2.advance c).curStart.line ≤ (s2.advance c).pos.line by rw [hs]; omega, ?_⟩
    intro t et
    show t.span.start.line ≤ (s2.advance c).curStart.line
    rw [hs]; rw [ht] at et; exact hc2.2 t et

theorem LInv.second {s : LexState} (h : LInv s) (hd : s.dashes = none) (c : Char) : LInv (s.second c) := by
  unfold LexState.second
  dsimp only
  -- 最後の 1 文字を除いた語を、1 つ前の位置で終える
  have h0 : LInv { s with cur := String.ofList s.cur.toList.dropLast, pos := ⟨s.pos.line, s.pos.col - 1⟩ } := by
    refine ⟨h.ord, h.pos, ?_, by simp [hd], by simp [hd]⟩
    intro hn
    have : s.cur ≠ "" := by
      intro e; apply hn; rw [e]; rfl
    exact h.cur this
  obtain ⟨hb, hc, hp, hdb, hl⟩ := h0.flush (by simp [hd])
  generalize ({ s with cur := String.ofList s.cur.toList.dropLast, pos := ⟨s.pos.line, s.pos.col - 1⟩ } :
    LexState).flush = before at hb hc hp hdb hl
  have h3 : LInv { before with cur := "", pos := s.pos } :=
    ⟨hb.ord, fun t et => by have := (hl t et).1; simpa using this, by simp, by simp [hdb, hd], by simp [hdb, hd]⟩
  have h4 := h3.advance c
  have hp4 := advance_line { before with cur := "", pos := s.pos } c
  have ht4 : (({ before with cur := "", pos := s.pos } : LexState).advance c).toks = before.toks := by
    unfold LexState.advance; split <;> rfl
  have hc4 : (({ before with cur := "", pos := s.pos } : LexState).advance c).cur = "" := by
    unfold LexState.advance; split <;> rfl
  generalize ({ before with cur := "", pos := s.pos } : LexState).advance c = s' at h4 hp4 ht4 hc4
  have hlast : ∀ t, s'.toks.toList.getLast? = some t → t.span.start.line ≤ s.pos.line := by
    intro t et
    rw [ht4] at et
    simpa using (hl t et).1
  split
  · refine ⟨h4.ord, h4.pos, ?_, ?_, ?_⟩
    · intro hn; exact h4.cur hn
    · intro st n g ed
      simp only [Option.some.injEq, Prod.mk.injEq] at ed
      obtain ⟨rfl, _, _⟩ := ed
      exact ⟨by simpa using hp4, fun t et => by simpa using hlast t et⟩
    · intro st n g ed; exact hc4
  · exact h4.mk' rfl rfl rfl (Nat.le_refl _) rfl

theorem LInv.read {s s' : LexState} (h : LInv s) (hd : s.dashes = none) {c : Char}
    (hr : s.read c = .ok s') : LInv s' := by
  have ha := h.advance c
  have hpa := advance_line s c
  unfold LexState.read at hr
  split at hr
  · cases hr
    unfold LexState.inBlock
    dsimp only
    split
    · exact ha.mk' rfl rfl rfl (Nat.le_refl _) rfl
    split
    · exact ha.mk' rfl rfl rfl (Nat.le_refl _) rfl
    · exact ha.mk' rfl rfl rfl (Nat.le_refl _) rfl
  rcases ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
  · cases hr; exact ha.mk' rfl rfl rfl (Nat.le_refl _) rfl
  rcases ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
  · cases hr
    have := ((h.flush hd).1.advance c)
    exact this.mk' rfl rfl rfl (Nat.le_refl _) rfl
  rcases ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
  · cases hr; exact h.solo hd c
  rcases ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
  · cases hr; exact h.second hd c
  rcases ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
  · cases hr
  · cases hr; exact h.letter hd c

theorem LInv.endDashes {s : LexState} (h : LInv s) : LInv s.endDashes ∧ s.endDashes.dashes = none := by
  unfold LexState.endDashes
  split
  · rename_i hd; exact ⟨h, hd⟩
  · rename_i st n g hd
    obtain ⟨d1, d2⟩ := h.dash st n g hd
    have hc := h.dcur st n g hd
    split
    · exact ⟨⟨h.ord, h.pos, h.cur, by simp, by simp⟩, rfl⟩
    · refine ⟨⟨ord_push h (t := ⟨"---", ⟨st, s.pos⟩, g, false, false, false⟩) d1 d2, ?_, ?_, by simp, by simp⟩, rfl⟩
      · intro t et; simp at et; subst et; exact d1
      · intro hn; exact absurd hc hn

theorem LInv.step {s s' : LexState} (h : LInv s) {c : Char} (hs : s.step c = .ok s') : LInv s' := by
  unfold LexState.step at hs
  split at hs
  · rename_i st n g hd
    rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · cases hs
      have ha := h.advance c
      have hp := advance_line s c
      have ht : (s.advance c).toks = s.toks := by unfold LexState.advance; split <;> rfl
      have hc : (s.advance c).cur = s.cur := by unfold LexState.advance; split <;> rfl
      obtain ⟨d1, d2⟩ := h.dash st n g hd
      refine ⟨ha.ord, ha.pos, ha.cur, ?_, ?_⟩
      · intro st' n' g' ed
        simp only [Option.some.injEq, Prod.mk.injEq] at ed
        obtain ⟨rfl, _, _⟩ := ed
        refine ⟨show st.line ≤ (s.advance c).pos.line by omega, ?_⟩
        intro t et
        show t.span.start.line ≤ st.line
        exact d2 t (by rw [← ht]; exact et)
      · intro _ _ _ _
        show (s.advance c).cur = ""
        rw [hc]; exact h.dcur st n g hd
    · obtain ⟨h1, h2⟩ := h.endDashes
      exact h1.read h2 hs
  · rename_i hd
    exact h.read hd hs

/-- `lex` の語は、前から順に並ぶ。 -/
theorem lex_ordered {src : String} {T : List Token} (h : lex src = .ok T) : Ordered none T := by
  unfold lex at h
  obtain ⟨s, h1, h⟩ := bind_ok h
  have run : ∀ (cs : List Char) (s s' : LexState), cs.foldlM LexState.step s = .ok s' → LInv s → LInv s' := by
    intro cs
    induction cs with
    | nil => intro s s' h hs; cases h; exact hs
    | cons c cs ih =>
      intro s s' h hs
      rw [List.foldlM_cons] at h
      obtain ⟨s1, h1, h⟩ := bind_ok h
      exact ih _ _ h (hs.step h1)
  have hs := run _ _ _ h1 linv_init
  unfold lexEnd at h
  split at h
  · cases h
  · cases h
    obtain ⟨h2, h3⟩ := hs.endDashes
    exact (h2.flush h3).1.ord

/-! ## ファイルの項目の区切り -/

/-- 空行の行番号（`File.file` と同じ計算）。 -/
def blanks (ls : List String) (k : Nat) : List Nat :=
  (ls.zipIdx k).filterMap fun (l, i) => if l.toList.all Char.isWhitespace then some (i + 1) else none

theorem blanks_sorted : ∀ (ls : List String) (k : Nat), (blanks ls k).Pairwise (· < ·) ∧ ∀ x ∈ blanks ls k, k < x
  | [], k => by simp [blanks]
  | a :: ls, k => by
    obtain ⟨h1, h2⟩ := blanks_sorted ls (k + 1)
    unfold blanks at h1 h2 ⊢
    by_cases hw : a.toList.all Char.isWhitespace = true
    · simp only [List.zipIdx_cons, List.filterMap_cons, hw, ite_true]
      refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, h1⟩, fun x hx => ?_⟩
      · have := h2 x hx; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := h2 x hx; omega
    · simp only [List.zipIdx_cons, List.filterMap_cons, hw, Bool.false_eq_true, ite_false]
      exact ⟨h1, fun x hx => by have := h2 x hx; omega⟩

/-- ファイル `src` の項目の区切り。実装（`File.file` の中の、印を付けて `nextItem` を繰り返す部分）は、
仕様 `Items` と同じ結果になる。前提はない。 -/
theorem file_items_iff {src : String} {T : List Token} {items : List Words} (hl : lex src = .ok T) :
    (∃ Is, cutAll (T.length + 1) (markRuled (markPara (blanks (src.splitOn "\n") 0) [] T)) = some Is ∧
        Is.map (·.map clean) = items) ↔
      Items (blanks (src.splitOn "\n") 0) T items := by
  apply split_iff _ (blanks_sorted _ 0).1 (lex_ordered hl)
  intro t ht
  obtain ⟨_, h2, h3, _⟩ := lex_plain hl t ht
  unfold clean
  cases t
  simp only at h2 h3
  rw [h2, h3]

/-- info: 'Mixfix.Spec.file_items_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_items_iff

end Mixfix.Spec
