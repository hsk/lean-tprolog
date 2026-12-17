import Proofs.Sound

/-!
# 字句解析は、1 行ずつ分けて考えてよい

何行かの文字列を読んだ結果は、各行を別々に読んで、行番号をずらして並べたものになる（`lex_lines`）。
`Sim` は「途中から読んでいる状態」と「その行だけを初めから読んでいる状態」の対応。
-/
namespace Mixfix

def Pos.down (d : Nat) (p : Pos) : Pos := ⟨p.line + d, p.col⟩
def Token.down (d : Nat) (t : Token) : Token := { t with span := ⟨t.span.start.down d, t.span.stop.down d⟩ }

theorem down_inj {d : Nat} {p q : Pos} (h : p.down d = q.down d) : p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  simp [Pos.down] at h
  rw [h.1, h.2]

theorem pos_beq {p q : Pos} : (p == q) = true ↔ p = q := by
  constructor
  · exact pos_eq
  · rintro rfl
    obtain ⟨a, b⟩ := p
    show (a == a && b == b) = true
    simp

theorem beq_down {d : Nat} (p q : Pos) : (p.down d == q.down d) = (p == q) := by
  rw [Bool.eq_iff_iff, pos_beq, pos_beq]
  exact ⟨down_inj, fun h => by rw [h]⟩

/-- `s` は、`d` 行と語の列 `pre` の後で、`s0` と同じように読み進んだ状態。 -/
structure Sim (d : Nat) (pre : List Token) (s0 s : LexState) : Prop where
  toks : s.toks.toList = pre ++ s0.toks.toList.map (Token.down d)
  cur : s.cur = s0.cur
  start : s0.cur ≠ "" → s.curStart = s0.curStart.down d ∧ s.curGlued = s0.curGlued
  pos : s.pos = s0.pos.down d
  comment : s.comment = s0.comment
  glued : s.glued = s0.glued
  blocks : s.blocks = s0.blocks.map (Pos.down d)
  prev : s0.blocks ≠ [] → s.prev = s0.prev
  dashes : s.dashes = s0.dashes.map fun x => (x.1.down d, x.2)
  /-- コメントや横線の途中では、読みかけの語はない。 -/
  idle : s0.dashes ≠ none ∨ s0.comment = true ∨ s0.blocks ≠ [] → s0.cur = ""
  line : 1 ≤ s0.pos.line

variable {d : Nat} {pre : List Token}

theorem sim_flush {s0 s : LexState} (h : Sim d pre s0 s) : Sim d pre s0.flush s.flush := by
  unfold LexState.flush
  rw [h.cur]
  by_cases hc : s0.cur.isEmpty = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h
  · rw [ite_eq_right hc, ite_eq_right hc]
    obtain ⟨h1, h2⟩ := h.start (fun h' => hc (String.isEmpty_iff.2 h'))
    refine ⟨?_, rfl, fun h' => absurd rfl h', h.pos, h.comment, h.glued, h.blocks, h.prev, h.dashes,
      fun _ => rfl, h.line⟩
    simp [h.toks, h1, h2, h.pos, Token.down]

theorem advance_pos (s : LexState) (c : Char) :
    (s.advance c) = { s with pos := if c == '\n' then ⟨s.pos.line + 1, 1⟩ else ⟨s.pos.line, s.pos.col + 1⟩ } := by
  unfold LexState.advance; split <;> rfl

theorem sim_advance {s0 s : LexState} (h : Sim d pre s0 s) (c : Char) :
    Sim d pre (s0.advance c) (s.advance c) := by
  rw [advance_pos, advance_pos]
  refine ⟨h.toks, h.cur, h.start, ?_, h.comment, h.glued, h.blocks, h.prev, h.dashes, h.idle, ?_⟩
  · dsimp only; rw [h.pos]
    split <;> simp [Pos.down] <;> omega
  · have := h.line
    dsimp only; split <;> dsimp only <;> omega

theorem sim_endDashes {s0 s : LexState} (h : Sim d pre s0 s) : Sim d pre s0.endDashes s.endDashes := by
  unfold LexState.endDashes
  have hd := h.dashes
  cases e : s0.dashes with
  | none =>
    rw [e] at hd
    rw [hd]; exact h
  | some x =>
    obtain ⟨st, n, g⟩ := x
    rw [e] at hd
    rw [hd]
    dsimp only [Option.map_some]
    have hcur := h.idle (.inl (by simp [e]))
    by_cases hn : (n == 2) = true
    · rw [ite_eq_left hn, ite_eq_left hn]
      exact ⟨h.toks, h.cur, h.start, h.pos, rfl, h.glued, h.blocks, h.prev, rfl, fun _ => hcur, h.line⟩
    · rw [ite_eq_right hn, ite_eq_right hn]
      refine ⟨?_, h.cur, h.start, h.pos, h.comment, rfl, h.blocks, h.prev, rfl, fun _ => hcur, h.line⟩
      simp [h.toks, h.pos, Token.down]

theorem back_eq (a : Array Token) : a.back? = a.toList.getLast? := by
  rw [Array.back?_eq_getElem?, List.getLast?_eq_getElem?]; simp

theorem sim_push {s0 s : LexState} (h : Sim d pre s0 s) (hpre : ∀ t ∈ pre, t.span.stop.line ≤ d)
    (q : Pos) (g : Bool) (c : Char) :
    (pushSolo s.toks s.pos (q.down d) g c).toList =
      pre ++ (pushSolo s0.toks s0.pos q g c).toList.map (Token.down d) := by
  have hb : s.toks.back? = (pre ++ s0.toks.toList.map (Token.down d)).getLast? := by
    rw [back_eq, h.toks]
  unfold pushSolo
  cases e : s0.toks.back? with
  | none =>
    rw [back_eq, List.getLast?_eq_none_iff] at e
    rw [e, List.map_nil, List.append_nil] at hb
    cases e2 : s.toks.back? with
    | none => simp [h.toks, h.pos, e, Token.down]
    | some t =>
      rw [e2] at hb
      have hm := hpre t (List.mem_of_getLast? hb.symm)
      have hne : (t.span.stop == s.pos) = false := by
        rw [← Bool.not_eq_true, pos_beq, h.pos]
        intro h'
        have := h.line
        rw [h'] at hm; simp only [Pos.down] at hm; omega
      dsimp only
      rw [ite_eq_right (by rw [hne]; simp)]
      simp [h.toks, h.pos, e, Token.down]
  | some t =>
    rw [back_eq] at e
    obtain ⟨ts, ht⟩ := List.getLast?_eq_some_iff.1 e
    rw [ht] at hb
    have hb : s.toks.back? = some (t.down d) := by rw [hb]; simp
    rw [hb]
    dsimp only
    have hp : (t.down d).span.stop = t.span.stop.down d := rfl
    rw [hp, h.pos, beq_down]
    have hx : (t.down d).text = t.text := rfl
    rw [hx]
    by_cases hc : (c == ';' && t.text == ";" && t.span.stop == s0.pos) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      simp only [Array.toList_push, Array.toList_pop, h.toks, ht]
      rw [List.map_append, ← List.append_assoc]
      simp [Token.down]
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp [h.toks, Token.down]

theorem sim_read {s0 s s0' : LexState} {c : Char} (h : Sim d pre s0 s) (hd : s0.dashes = none)
    (hpre : ∀ t ∈ pre, t.span.stop.line ≤ d) (hs : s0.read c = .ok s0') :
    ∃ s', s.read c = .ok s' ∧ Sim d pre s0' s' ∧ (c ≠ '\n' → s0'.pos.line = s0.pos.line) := by
  have hline : ∀ s : LexState, c ≠ '\n' → (s.advance c).pos.line = s.pos.line := by
    intro s hc; rw [advance_pos]; simp [hc]
  have hfp := fun s => flush_pos s
  have ha := sim_advance h c
  have hf := sim_advance (sim_flush h) c
  unfold LexState.read at hs ⊢
  cases hb : s0.blocks with
  | cons o os =>
    have hcur := h.idle (.inr (.inr (by simp [hb])))
    have hbs := h.blocks
    rw [hb] at hs hbs
    rw [hbs]
    dsimp only [List.map_cons] at hs ⊢
    cases hs
    refine ⟨_, rfl, ?_, ?_⟩
    · unfold LexState.inBlock
      rw [h.prev (by simp [hb])]
      have hcur' : (s0.advance c).cur = "" := by rw [advance_pos]; exact hcur
      dsimp only
      split
      · exact ⟨ha.toks, ha.cur, ha.start, ha.pos, ha.comment, rfl, by simp [h.pos, Pos.down],
          fun _ => rfl, ha.dashes, fun _ => hcur', ha.line⟩
      split
      · exact ⟨ha.toks, ha.cur, ha.start, ha.pos, ha.comment, rfl, rfl,
          fun _ => rfl, ha.dashes, fun _ => hcur', ha.line⟩
      · exact ⟨ha.toks, ha.cur, ha.start, ha.pos, ha.comment, rfl, rfl,
          fun _ => rfl, ha.dashes, fun _ => hcur', ha.line⟩
    · intro hc
      unfold LexState.inBlock
      dsimp only
      split
      · exact hline _ hc
      split <;> exact hline _ hc
  | nil =>
    have hbs := h.blocks
    rw [hb] at hs hbs
    rw [hbs]
    dsimp only [List.map_nil] at hs ⊢
    rw [h.comment]
    rcases ite_cases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · rw [ite_eq_left hc]
      cases hs
      have hcur' : (s0.advance c).cur = "" := by rw [advance_pos]; exact h.idle (.inr (.inl hc))
      exact ⟨_, rfl, ⟨ha.toks, ha.cur, ha.start, ha.pos, rfl, rfl, ha.blocks, ha.prev, ha.dashes,
        fun _ => hcur', ha.line⟩, hline _⟩
    have hcom : s0.comment = false := by simpa using hc
    have nidle : ∀ s : LexState, s.dashes = s0.dashes → s.comment = s0.comment → s.blocks = s0.blocks →
        (s.dashes ≠ none ∨ s.comment = true ∨ s.blocks ≠ []) → s.cur = "" := by
      intro s h1 h2 h3 h4
      rw [h1, h2, h3, hd, hcom, hb] at h4; simp at h4
    have fl : s0.flush.dashes = s0.dashes ∧ s0.flush.comment = s0.comment ∧ s0.flush.blocks = s0.blocks := by
      unfold LexState.flush; split <;> exact ⟨rfl, rfl, rfl⟩
    have fl' := hf.idle
    rw [ite_eq_right hc]
    rcases ite_cases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · rw [ite_eq_left hc]
      cases hs
      exact ⟨_, rfl, ⟨hf.toks, hf.cur, hf.start, hf.pos, hf.comment, rfl, hf.blocks, hf.prev, hf.dashes,
        hf.idle, hf.line⟩, fun hc => by rw [← hfp s0]; exact hline _ hc⟩
    rw [ite_eq_right hc]
    rcases ite_cases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · rw [ite_eq_left hc]
      cases hs
      refine ⟨_, rfl, ?_, fun hc => by rw [← hfp s0]; exact hline _ hc⟩
      unfold LexState.solo
      refine ⟨?_, hf.cur, hf.start, hf.pos, hf.comment, rfl, hf.blocks, hf.prev, hf.dashes,
        hf.idle, hf.line⟩
      dsimp only
      rw [Spec.advance_toks, Spec.advance_toks, hf.pos, (sim_flush h).glued]
      exact sim_push (sim_flush h) hpre _ _ _
    rw [ite_eq_right hc, h.cur]
    rcases ite_cases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · rw [ite_eq_left hc]
      cases hs
      have hne : s0.cur ≠ "" := by
        intro h'; simp [h'] at hc
      obtain ⟨p1, p2⟩ := h.start hne
      have hbef : Sim d pre
          { s0 with cur := String.ofList s0.cur.toList.dropLast, pos := ⟨s0.pos.line, s0.pos.col - 1⟩ }
          { s with cur := String.ofList s.cur.toList.dropLast, pos := ⟨s.pos.line, s.pos.col - 1⟩ } :=
        ⟨h.toks, by simp [h.cur], fun _ => ⟨p1, p2⟩, by simp [h.pos, Pos.down], h.comment, h.glued, h.blocks,
          h.prev, h.dashes, nidle _ rfl rfl rfl, h.line⟩
      have hbf := sim_flush hbef
      have h2 := sim_advance (c := c) (s0 := { LexState.flush { s0 with cur := String.ofList s0.cur.toList.dropLast, pos := ⟨s0.pos.line, s0.pos.col - 1⟩ } with cur := "", pos := s0.pos })
        (s := { LexState.flush { s with cur := String.ofList s.cur.toList.dropLast, pos := ⟨s.pos.line, s.pos.col - 1⟩ } with cur := "", pos := s.pos })
        (d := d) (pre := pre)
        ⟨hbf.toks, rfl, fun h => absurd rfl h, h.pos, hbf.comment, hbf.glued, hbf.blocks, hbf.prev,
          hbf.dashes, fun _ => rfl, h.line⟩
      have hcur' : ∀ s : LexState, ((({ s with cur := "", pos := s0.pos } : LexState).advance c)).cur = "" := by
        intro s; rw [advance_pos]
      refine ⟨_, rfl, ?_, ?_⟩
      · unfold LexState.second
        rw [h.cur] at h2 ⊢
        dsimp only
        split
        · exact ⟨h2.toks, h2.cur, h2.start, h2.pos, h2.comment, h2.glued, h2.blocks, h2.prev,
            by simp [h.pos, Pos.down, p2], fun _ => hcur' _, h2.line⟩
        · exact ⟨h2.toks, h2.cur, h2.start, h2.pos, h2.comment, rfl, by simp [h.pos, Pos.down],
            fun _ => rfl, h2.dashes, fun _ => hcur' _, h2.line⟩
      · intro hc
        unfold LexState.second
        dsimp only
        split <;> exact hline _ hc
    rw [ite_eq_right hc]
    rcases ite_cases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · cases hs
    rw [ite_eq_right hc]
    cases hs
    refine ⟨_, rfl, ?_, ?_⟩
    · unfold LexState.letter
      rw [h.cur]
      dsimp only
      have base : Sim d pre (if !s0.cur.isEmpty && classify s0.cur.front == classify c then s0 else s0.flush)
          (if !s0.cur.isEmpty && classify s0.cur.front == classify c then s else s.flush) := by
        split
        · exact h
        · exact sim_flush h
      have fl2 : ∀ b : Bool, (if b then s0 else s0.flush).dashes = s0.dashes ∧
          (if b then s0 else s0.flush).comment = s0.comment ∧ (if b then s0 else s0.flush).blocks = s0.blocks := by
        intro b; cases b
        · exact fl
        · exact ⟨rfl, rfl, rfl⟩
      have fl2 := fl2 (!s0.cur.isEmpty && classify s0.cur.front == classify c)
      generalize (if !s0.cur.isEmpty && classify s0.cur.front == classify c then s0 else s0.flush) = u0 at base fl2
      generalize (if !s0.cur.isEmpty && classify s0.cur.front == classify c then s else s.flush) = u at base
      have hce : u.cur.isEmpty = u0.cur.isEmpty := by rw [base.cur]
      rw [hce]
      have base2 : Sim d pre (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0)
          (if u0.cur.isEmpty then { u with curStart := u.pos, curGlued := u.glued } else u) ∧
          (if u0.cur.isEmpty then { u with curStart := u.pos, curGlued := u.glued } else u).curStart =
            (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0).curStart.down d ∧
          (if u0.cur.isEmpty then { u with curStart := u.pos, curGlued := u.glued } else u).curGlued =
            (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0).curGlued ∧
          (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0).dashes = s0.dashes ∧
          (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0).comment = s0.comment ∧
          (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0).blocks = s0.blocks := by
        by_cases he : u0.cur.isEmpty = true
        · simp only [he, ite_true]
          exact ⟨⟨base.toks, base.cur, fun _ => ⟨base.pos, base.glued⟩, base.pos, base.comment, base.glued,
            base.blocks, base.prev, base.dashes, base.idle, base.line⟩, base.pos, base.glued, fl2⟩
        · simp only [he, Bool.false_eq_true, ite_false]
          obtain ⟨p1, p2⟩ := base.start (fun h' => he (String.isEmpty_iff.2 h'))
          exact ⟨base, p1, p2, fl2⟩
      generalize (if u0.cur.isEmpty then { u0 with curStart := u0.pos, curGlued := u0.glued } else u0) = v0 at base2
      generalize (if u0.cur.isEmpty then { u with curStart := u.pos, curGlued := u.glued } else u) = v at base2
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base2
      have b7 := sim_advance b1 c
      refine ⟨b7.toks, by simp [b1.cur], fun _ => ?_, b7.pos, b7.comment, rfl, b7.blocks, b7.prev, b7.dashes, ?_, b7.line⟩
      · rw [advance_pos, advance_pos]; exact ⟨b2, b3⟩
      · intro h4
        rw [advance_pos] at h4
        dsimp only at h4
        rw [b4, b5, b6, hd, hcom, hb] at h4; simp at h4
    · intro hc
      unfold LexState.letter
      dsimp only
      rw [hline _ hc]
      split <;> split <;> first | rfl | exact congrArg Pos.line (hfp s0)

theorem sim_step {s0 s s0' : LexState} {c : Char} (h : Sim d pre s0 s)
    (hpre : ∀ t ∈ pre, t.span.stop.line ≤ d) (hs : s0.step c = .ok s0') :
    ∃ s', s.step c = .ok s' ∧ Sim d pre s0' s' ∧ (c ≠ '\n' → s0'.pos.line = s0.pos.line) := by
  have hd := h.dashes
  unfold LexState.step at hs ⊢
  cases e : s0.dashes with
  | none =>
    rw [e] at hs hd
    rw [hd]
    exact sim_read h e hpre hs
  | some x =>
    obtain ⟨st, n, g⟩ := x
    rw [e] at hs hd
    rw [hd]
    dsimp only [Option.map_some] at hs ⊢
    have ha := sim_advance h c
    rcases ite_cases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · rw [ite_eq_left hc]
      cases hs
      refine ⟨_, rfl, ⟨ha.toks, ha.cur, ha.start, ha.pos, ha.comment, ha.glued, ha.blocks, ha.prev, rfl,
        fun _ => ?_, ha.line⟩, ?_⟩
      · rw [advance_pos]; exact h.idle (.inl (by simp [e]))
      · intro hc; rw [advance_pos]; simp [hc]
    · rw [ite_eq_right hc]
      have hp : s0.endDashes.pos = s0.pos := by unfold LexState.endDashes; rw [e]; dsimp only; split <;> rfl
      have hn : s0.endDashes.dashes = none := by unfold LexState.endDashes; rw [e]; dsimp only; split <;> rfl
      rw [← hp]
      exact sim_read (sim_endDashes h) hn hpre hs

theorem sim_run (hpre : ∀ t ∈ pre, t.span.stop.line ≤ d) : ∀ (cs : List Char) {s0 s s0' : LexState},
    Sim d pre s0 s → cs.foldlM LexState.step s0 = .ok s0' →
    ∃ s', cs.foldlM LexState.step s = .ok s' ∧ Sim d pre s0' s' ∧ ('\n' ∉ cs → s0'.pos.line = s0.pos.line)
  | [], s0, s, s0', h, hs => by cases hs; exact ⟨s, rfl, h, fun _ => rfl⟩
  | c :: cs, s0, s, s0', h, hs => by
    rw [List.foldlM_cons] at hs
    obtain ⟨s1, h1, hs⟩ := bind_ok hs
    obtain ⟨s2, e1, h2, l1⟩ := sim_step h hpre h1
    obtain ⟨s3, e2, h3, l2⟩ := sim_run hpre cs h2 hs
    refine ⟨s3, by rw [List.foldlM_cons, e1]; exact e2, h3, fun hc => ?_⟩
    simp only [List.mem_cons, not_or] at hc
    rw [l2 hc.2, l1 (Ne.symm hc.1)]

/-- 行の始まり。 -/
structure AtLine (d : Nat) (pre : List Token) (s : LexState) : Prop where
  toks : s.toks.toList = pre
  cur : s.cur = ""
  pos : s.pos = ⟨d + 1, 1⟩
  comment : s.comment = false
  glued : s.glued = false
  blocks : s.blocks = []
  dashes : s.dashes = none

theorem AtLine.sim {s : LexState} (h : AtLine d pre s) : Sim d pre {} s :=
  ⟨by simp [h.toks], h.cur, fun h => absurd rfl h, by rw [h.pos]; simp [Pos.down]; omega, h.comment, h.glued,
    h.blocks, fun h => absurd rfl h, h.dashes, fun _ => rfl, Nat.le_refl _⟩

theorem sim_end {s0 s : LexState} {T : List Token} (h : Sim d pre s0 s) (he : lexEnd s0 = .ok T) :
    lexEnd s = .ok (pre ++ T.map (Token.down d)) := by
  unfold lexEnd at he ⊢
  have hb := h.blocks
  split at he
  · cases he
  · rename_i e
    rw [e] at hb; rw [hb]
    cases he
    exact congrArg Except.ok (sim_flush (sim_endDashes h)).toks

/-- 行の終わりの改行。 -/
theorem sim_newline {s0 s : LexState} {T : List Token} (h : Sim d pre s0 s) (hl : s0.pos.line = 1)
    (he : lexEnd s0 = .ok T) :
    ∃ s', s.step '\n' = .ok s' ∧ AtLine (d + 1) (pre ++ T.map (Token.down d)) s' := by
  have ht : T = s0.endDashes.flush.toks.toList ∧ s0.blocks = [] := by
    unfold lexEnd at he
    split at he
    · cases he
    · rename_i e; cases he; exact ⟨rfl, e⟩
  have h1 := sim_endDashes h
  have e1 : s.step '\n' = s.endDashes.read '\n' := by
    unfold LexState.step
    cases e : s.dashes with
    | none => unfold LexState.endDashes; rw [e]
    | some x => simp
  have hn : s0.endDashes.dashes = none := by
    unfold LexState.endDashes
    cases e : s0.dashes with
    | none => exact e
    | some x => dsimp only; split <;> rfl
  have hb : s0.endDashes.blocks = [] := by
    rw [← ht.2]; unfold LexState.endDashes; split
    · rfl
    · split <;> rfl
  have hp : s0.endDashes.pos.line = 1 := by
    rw [← hl]; unfold LexState.endDashes; split
    · rfl
    · split <;> rfl
  rw [e1, ht.1]
  generalize s0.endDashes = u0 at *
  generalize s.endDashes = u at *
  have h2 := sim_flush h1
  have hpos : u.pos.line = d + 1 := by rw [h1.pos]; simp [Pos.down, hp]; omega
  unfold LexState.read
  rw [h1.blocks, hb]
  dsimp only [List.map_nil]
  rw [h1.comment]
  by_cases hc : u0.comment = true
  · rw [ite_eq_left hc, advance_pos]
    have hcur := h1.idle (.inr (.inl hc))
    rw [flush_of_empty hcur]
    exact ⟨_, rfl, h1.toks, by rw [← hcur, ← h1.cur], by simp [hpos], by simp, rfl, by simp [h1.blocks, hb],
      by simp [h1.dashes, hn]⟩
  · have hw : ('\n' : Char).isWhitespace = true := by decide
    rw [ite_eq_right hc, ite_eq_left hw, advance_pos]
    have fl : u.flush.dashes = u.dashes ∧ u.flush.comment = u.comment ∧ u.flush.blocks = u.blocks := by
      unfold LexState.flush; split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨_, rfl, h2.toks, flush_cur u, by simp [flush_pos, hpos], ?_, rfl, ?_, ?_⟩
    · exact fl.2.1.trans (h1.comment.trans (by simpa using hc))
    · exact fl.2.2.trans (by simp [h1.blocks, hb])
    · exact fl.1.trans (by simp [h1.dashes, hn])

/-! ## 何行かをつなぐ -/

/-- 行ごとの語の列を、行番号をずらしてつなぐ。 -/
def stack : Nat → List (List Token) → List Token
  | _, [] => []
  | d, T :: Ts => T.map (Token.down d) ++ stack (d + 1) Ts

/-- `l` は改行のない 1 行で、読むと `T` になる。 -/
structure LineOf (l : String) (T : List Token) : Prop where
  flat : '\n' ∉ l.toList
  lex : lex l = .ok T
  stop : ∀ t ∈ T, t.span.stop.line = 1

/-- 行のそれぞれに改行を付けて、最後の行につなぐ。 -/
def joinLines (ls : List String) (last : String) : String := ls.foldr (fun l s => l ++ "\n" ++ s) last

theorem lex_lines_from {last : String} {Tl : List Token} (hl : lex last = .ok Tl) :
    ∀ (xs : List (String × List Token)) (d : Nat) (pre : List Token) (s : LexState),
    (∀ x ∈ xs, LineOf x.1 x.2) → AtLine d pre s → (∀ t ∈ pre, t.span.stop.line ≤ d) →
    ∃ s', (joinLines (xs.map (·.1)) last).toList.foldlM LexState.step s = .ok s' ∧
      lexEnd s' = .ok (pre ++ stack d (xs.map (·.2) ++ [Tl]))
  | [], d, pre, s, _, hs, hpre => by
    unfold lex at hl
    obtain ⟨s0, h1, h2⟩ := bind_ok hl
    obtain ⟨s', e, h3, _⟩ := sim_run hpre _ hs.sim h1
    exact ⟨s', e, by rw [sim_end h3 h2]; simp [stack]⟩
  | (l, T) :: xs, d, pre, s, hx, hs, hpre => by
    have h : LineOf l T := hx (l, T) (by simp)
    have h0 := h.lex
    unfold lex at h0
    obtain ⟨s0, h1, h2⟩ := bind_ok h0
    obtain ⟨s1, e1, h3, hline⟩ := sim_run hpre _ hs.sim h1
    obtain ⟨s2, e2, h4⟩ := sim_newline h3 (hline h.flat) h2
    obtain ⟨s3, e3, h5⟩ := lex_lines_from hl xs (d + 1) _ s2 (fun x h => hx x (by simp [h])) h4 (by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact Nat.le_succ_of_le (hpre t ht)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        have := h.stop t' ht'
        simp [Token.down, Pos.down]; omega)
    refine ⟨s3, ?_, by rw [h5]; simp [stack]⟩
    have hn : ("\n" : String).toList = ['\n'] := by simp
    have : (joinLines (((l, T) :: xs).map (·.1)) last).toList =
        l.toList ++ '\n' :: (joinLines (xs.map (·.1)) last).toList := by
      unfold joinLines
      rw [List.map_cons, List.foldr_cons, String.toList_append, String.toList_append, hn]; simp
    rw [this, List.foldlM_append, e1]
    show List.foldlM LexState.step s1 ('\n' :: _) = _
    rw [List.foldlM_cons, e2]; exact e3

theorem lex_lines {xs : List (String × List Token)} {last : String} {Tl : List Token}
    (h : ∀ x ∈ xs, LineOf x.1 x.2) (hl : lex last = .ok Tl) :
    lex (joinLines (xs.map (·.1)) last) = .ok (stack 0 (xs.map (·.2) ++ [Tl])) := by
  obtain ⟨s', e, h1⟩ := lex_lines_from hl xs 0 [] {} h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp)
  unfold lex
  rw [e]; exact h1

end Mixfix
