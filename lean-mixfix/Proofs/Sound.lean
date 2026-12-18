import Proofs.Spec
import Proofs.Read

/-!
# 構文解析の健全性

実装が返した木は、仕様でも読める。演算子の表は何でもよい（宣言の検査を通っていなくてもよい）。

燃料についての帰納法で、6 つの関数をまとめて示す。`loop` の主張が要で、
「左の式がここまで仕様で読めているなら、`loop` が返す木も、続きを足した語の列で読める」と書く。
-/
namespace Mixfix.Spec

theorem erase_node (a : Span) (l : Label) (cs : List Tree) :
    (Hedge.node a l cs).erase = .node () l (cs.map Hedge.erase) := by
  rw [Hedge.erase]

theorem isName_iff {ops : Ops} {w : String} :
    IsName ops w ↔ isName w = true ∧ ops.reserved w = false := by
  unfold IsName isName
  simp [and_assoc]

/-- 引数の始まりの判定は、仕様と実装で同じ。 -/
theorem startsArg_iff {ops : Ops} {app : Op} {t : Token} :
    StartsArg ops app t ↔ startsArg ops app t.text = true ∧ ¬ (t.text = "_" ∧ t.glued = true) := by
  have hk : ∀ p : Op, p.kind = .op ↔ (p.kind == .op) = true := fun p => isOp_iff.symm
  unfold StartsArg startsArg; simp only [Ops.lookup_prefixOf, Ops.lookup_reserved, Ops.lookup_inner]; unfold Ops.inner
  cases ops.prefixOf t.text with
  | some o =>
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, List.contains_iff_mem, hk, not_and, Bool.not_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h3, h4⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4⟩, h2⟩; exact ⟨h1, h2, h3, h4⟩
  | none =>
    simp only [isName_iff, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      Bool.not_eq_true', not_and, Bool.not_eq_true]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by simpa [or_assoc] using h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, by simpa [or_assoc] using h3⟩

/-- 横線の上の「離れた」語がない（`lex` の結果はこうなっている）。 -/
def Joined (T : List Token) : Prop := ∀ t ∈ T, t.detached = false

theorem expect_ok {s : State} {w ctx : String} {sp : Span} {s' : State}
    (h : s.expect w ctx = .ok (sp, s')) : ∃ t, s.toks = t :: s'.toks ∧ t.text = w := by
  unfold State.expect at h
  split at h
  · rename_i t rest e
    split at h
    · rename_i e'
      cases h; exact ⟨t, e, by simpa using e'⟩
    · unfold State.fail at h; split at h <;> cases h
  · unfold State.fail at h; split at h <;> cases h

theorem fail_ok {α : Type} {s : State} {m : String} {r : α} (h : s.fail m = .ok r) : False := by
  unfold State.fail at h; split at h <;> cases h

section
variable (ops : Ops)

def SExpr (f : Nat) : Prop := ∀ m s t s', expr ops f m s = .ok (t, s') → Joined s.toks →
  ∃ ws level, s.toks = ws ++ s'.toks ∧ Expr ops m s'.toks.head? ws t.erase level ∧
    Stops ops m level s'.toks.head?

def SLoop (f : Nat) : Prop := ∀ m left level s t s', loop ops f m left level s = .ok (t, s') → Joined s.toks →
  ∀ W, Expr ops m s.toks.head? W left.erase level →
  ∃ ws level', s.toks = ws ++ s'.toks ∧ Expr ops m s'.toks.head? (W ++ ws) t.erase level' ∧
    Stops ops m level' s'.toks.head?

def SHoles (f : Nat) : Prop := ∀ o ns stop s es p s', holes ops f o ns stop s = .ok (es, p, s') → Joined s.toks →
  ∃ ws₁ cs₁ ws₂ cs₂, s.toks = ws₁ ++ ws₂ ++ s'.toks ∧ es.map Hedge.erase = cs₁ ++ cs₂ ∧
    Inner ops ns ws₁ cs₁ ∧ RightEnd ops o s'.toks.head? ws₂ cs₂

def SChildren (f : Nat) : Prop := ∀ s es p s', children ops f s = .ok (es, p, s') → Joined s.toks →
  ∃ ws, s.toks = ws ++ s'.toks ∧ Args ops ws (es.map Hedge.erase)

def STail (f : Nat) : Prop := ∀ start s t s', listTail ops f start s = .ok (t, s') → Joined s.toks →
  ∃ ws, s.toks = ws ++ s'.toks ∧ ListTail ops ws t.erase

def SItems (f : Nat) : Prop := ∀ s es p s', items ops f s = .ok (es, p, s') → Joined s.toks →
  ∃ ws, s.toks = ws ++ s'.toks ∧ Args ops ws (es.map Hedge.erase) ∧ es ≠ []
end

theorem Joined.right {a b : List Token} (h : Joined (a ++ b)) : Joined b :=
  fun t ht => h t (List.mem_append_right _ ht)

theorem Joined.tail {a : Token} {b : List Token} (h : Joined (a :: b)) : Joined b :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

variable {ops : Ops}

theorem sLoop {f} (hl : SLoop ops f) (he : SExpr ops f) (hh : SHoles ops f) : SLoop ops (f + 1) := by
  intro m left level ⟨T, eof⟩ t s' h hj W hW
  unfold loop at h; simp only [Ops.lookup_infixOf, Ops.lookup_juxta] at h
  cases T with
  | nil =>
    cases h
    exact ⟨[], level, rfl, by simpa using hW, by rintro ⟨t, h, _⟩; cases h⟩
  | cons a T =>
    dsimp only at h hj hW
    cases hi : ops.infixOf a.text with
    | none =>
      rw [hi] at h
      dsimp only at h
      cases hx : ops.juxta with
      | none =>
        rw [hx] at h; cases h
        refine ⟨[], level, rfl, by simpa using hW, ?_⟩
        rintro ⟨t, h, h'⟩
        cases h
        rw [hi] at h'
        obtain ⟨app, h, _⟩ := h'
        rw [hx] at h; cases h
      | some app =>
        rw [hx] at h
        dsimp only at h
        rcases ite_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
        · cases h
          refine ⟨[], level, rfl, by simpa using hW, ?_⟩
          rintro ⟨t, h, h'⟩
          cases h
          rw [hi] at h'
          obtain ⟨app', h, h1, h2, h3⟩ := h'
          rw [hx] at h; cases h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
          rcases hc with (((hc | hc) | hc) | hc) | hc
          · rw [hj a (by simp)] at hc; cases hc
          · rw [h1.2.1 hc.1] at hc; cases hc.2
          · rw [(startsArg_iff.1 h1).1] at hc; cases hc
          · omega
          · omega
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
            not_or, Nat.not_lt, Bool.not_eq_false] at hc
          obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩ := hc
          obtain ⟨⟨arg, s1⟩, e1, h⟩ := bind_ok h
          obtain ⟨wa, la, eT, ha, hs⟩ := he _ _ _ _ e1 hj
          dsimp only at eT
          have hj1 : Joined s1.toks := by rw [eT] at hj; exact hj.right
          cases wa with
          | nil => exact (expr_nonempty ha rfl).elim
          | cons a' wa =>
            rw [List.cons_append, List.cons.injEq] at eT
            obtain ⟨rfl, eT⟩ := eT
            obtain ⟨w2, l2, e2, r2, st⟩ := hl _ _ _ _ _ _ h hj1 (W ++ a :: wa) (by
              rw [erase_node]
              exact .app hx hW hi (startsArg_iff.2 ⟨h2, by simpa using h1⟩) h3 h4 ha hs)
            refine ⟨a :: wa ++ w2, l2, ?_, by simpa using r2, st⟩
            show a :: T = _
            rw [eT, e2]; simp
    | some o =>
      rw [hi] at h
      dsimp only at h
      rcases ite_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · cases h
        refine ⟨[], level, rfl, by simpa using hW, ?_⟩
        rintro ⟨t, h, h'⟩
        cases h
        rw [hi] at h'
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        have := h'.1; have := h'.2; omega
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hc
        obtain ⟨⟨args, p, s1⟩, e1, h⟩ := bind_ok h
        obtain ⟨w1, c1, w2, c2, eT, ec, hin, hre⟩ := hh _ _ _ _ _ _ _ e1 hj.tail
        dsimp only at eT
        have hj1 : Joined s1.toks := by have := hj.tail; rw [eT] at this; exact this.right
        obtain ⟨w3, l3, e3, r3, st⟩ := hl _ _ _ _ _ _ h hj1 (W ++ a :: w1 ++ w2) (by
          rw [erase_node, List.map_cons, ec]
          exact .infixOp hi hW hc.1 hc.2 hin hre)
        refine ⟨a :: w1 ++ w2 ++ w3, l3, ?_, by simpa using r3, st⟩
        show a :: T = _
        rw [eT, e3]; simp
where
  expr_nonempty {m next ws t l} (h : Expr ops m next ws t l) (e : ws = []) : False := by
    cases h <;> simp at e

theorem sHoles {f} (he : SExpr ops f) (hh : SHoles ops f) : SHoles ops (f + 1) := by
  intro o ns stop s es p s' h hj
  cases ns with
  | nil =>
    unfold holes at h
    rcases ite_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · obtain ⟨⟨e, s1⟩, e1, h⟩ := bind_ok h
      cases h
      obtain ⟨ws, l, eT, r, st⟩ := he _ _ _ _ e1 hj
      exact ⟨[], [], ws, [e.erase], by simpa using eT, rfl, .nil, .opened hc r st⟩
    · cases h
      exact ⟨[], [], [], [], rfl, rfl, .nil, .closed (by simpa using hc)⟩
  | cons n ns =>
    unfold holes at h
    obtain ⟨⟨e, s1⟩, e1, h⟩ := bind_ok h
    obtain ⟨⟨sp, s2⟩, e2, h⟩ := bind_ok h
    obtain ⟨⟨es', p', s3⟩, e3, h⟩ := bind_ok h
    cases h
    obtain ⟨ws, l, eT, r, _⟩ := he _ _ _ _ e1 hj
    obtain ⟨x, ex, hx⟩ := expect_ok e2
    have hj1 : Joined s2.toks := by rw [eT, ex] at hj; exact hj.right.tail
    obtain ⟨w1, c1, w2, c2, e4, ec, hin, hre⟩ := hh _ _ _ _ _ _ _ e3 hj1
    subst hx
    rw [ex] at r
    refine ⟨ws ++ x :: w1, e.erase :: c1, w2, c2, ?_, by rw [List.map_cons, ec]; rfl, .cons r hin, hre⟩
    rw [eT, ex, e4]; simp

theorem sItems {f} (he : SExpr ops f) (hi : SItems ops f) : SItems ops (f + 1) := by
  intro s es p s' h hj
  unfold items at h
  obtain ⟨⟨e, s1⟩, e1, h⟩ := bind_ok h
  obtain ⟨ws, l, eT, r, _⟩ := he _ _ _ _ e1 hj
  dsimp only at h
  split at h
  · rename_i x rest ex
    rw [ex] at r eT
    rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
    · obtain ⟨⟨es', p', s3⟩, e3, h⟩ := bind_ok h
      cases h
      obtain ⟨w2, e4, ha, hne⟩ := hi _ _ _ _ e3 (by rw [eT] at hj; exact hj.right.tail)
      dsimp only at e4
      refine ⟨ws ++ x :: w2, by rw [eT, e4]; simp, ?_, by simp⟩
      exact .more (by simpa using hc) r ha (by simpa using hne)
    · rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
      · cases h
        exact ⟨ws ++ [x], by rw [eT]; simp, .last (by simpa using hc) r, by simp⟩
      · exact (fail_ok h).elim
  · exact (fail_ok h).elim

theorem sChildren {f} (hi : SItems ops f) : SChildren ops (f + 1) := by
  intro s es p s' h hj
  unfold children at h
  split at h
  · rename_i x rest ex
    rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
    · cases h
      exact ⟨[x], ex, .empty (by simpa using hc)⟩
    · obtain ⟨ws, e, ha, _⟩ := hi _ _ _ _ h hj
      exact ⟨ws, e, ha⟩
  · exact (fail_ok h).elim

theorem sTail {f} (he : SExpr ops f) (ht : STail ops f) : STail ops (f + 1) := by
  intro start s t s' h hj
  unfold listTail at h
  split at h
  · exact (fail_ok h).elim
  rename_i x rest ex
  rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
  · cases h
    exact ⟨[x], ex, by rw [erase_node]; exact .nil (by simpa using hc)⟩
  obtain ⟨⟨e, s1⟩, e1, h⟩ := bind_ok h
  obtain ⟨ws, l, eT, r, st⟩ := he _ _ _ _ e1 hj
  dsimp only at h eT
  split at h
  · rename_i c more ec
    rw [ec] at r eT st
    rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
    · rcases ite_cases h with ⟨_, h⟩ | ⟨hn, h⟩
      · exact (fail_ok h).elim
      obtain ⟨⟨t', s2⟩, e2, h⟩ := bind_ok h
      cases h
      obtain ⟨w2, e3, ha⟩ := ht _ _ _ _ e2 (by rw [eT] at hj; exact hj.right.tail)
      dsimp only at e3
      cases w2 with
      | nil => cases ha_nil ha
      | cons y w2 =>
        refine ⟨ws ++ c :: y :: w2, by rw [eT, e3]; simp, ?_⟩
        rw [erase_node]
        exact .more (by simpa using hc) r st ha (by rw [e3] at hn; simpa using hn)
    · rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
      · obtain ⟨⟨t', s2⟩, e2, h⟩ := bind_ok h
        obtain ⟨⟨sp, s3⟩, e3, h⟩ := bind_ok h
        cases h
        obtain ⟨w2, l2, e4, r2, st2⟩ := he _ _ _ _ e2 (by rw [eT] at hj; exact hj.right.tail)
        obtain ⟨z, ez, hz⟩ := expect_ok e3
        dsimp only at e4 ez
        rw [ez] at e4 r2 st2
        refine ⟨ws ++ c :: w2 ++ [z], by rw [eT, e4]; simp, ?_⟩
        rw [erase_node]
        exact .tail (by simpa using hc) hz r st r2 st2
      · rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
        · cases h
          refine ⟨ws ++ [c], by rw [eT]; simp, ?_⟩
          simp only [erase_node, List.map_cons, List.map_nil]
          exact .last (by simpa using hc) r st
        · exact (fail_ok h).elim
  · exact (fail_ok h).elim
where
  ha_nil {t} (h : ListTail ops [] t) : False := by
    generalize e : ([] : Words) = ws at h
    cases h <;> simp at e

theorem sExpr {f} (hl : SLoop ops f) (he : SExpr ops f) (hh : SHoles ops f) (hc : SChildren ops f)
    (ht : STail ops f) : SExpr ops (f + 1) := by
  intro m ⟨T, eof⟩ t s' h hj
  unfold expr at h
  cases T with
  | nil => exact (fail_ok h).elim
  | cons a T =>
    dsimp only at h hj
    have next : ∀ {W left level s1}, loop ops f m left level s1 = .ok (t, s') → a :: T = W ++ s1.toks →
        Expr ops m s1.toks.head? W left.erase level →
        ∃ ws level, a :: T = ws ++ s'.toks ∧ Expr ops m s'.toks.head? ws t.erase level ∧
          Stops ops m level s'.toks.head? := by
      intro W left level s1 h e r
      obtain ⟨w, l, e2, r2, st⟩ := hl _ _ _ _ _ _ h (by rw [e] at hj; exact hj.right) W r
      exact ⟨W ++ w, l, by rw [e, e2]; simp, r2, st⟩
    split at h
    · rename_i o ho
      rcases ite_cases h with ⟨_, h⟩ | ⟨hm, h⟩
      · obtain ⟨_, h1, _⟩ := bind_ok h; exact (fail_ok h1).elim
      obtain ⟨⟨args, p, s1⟩, e1, h⟩ := bind_ok h
      obtain ⟨w1, c1, w2, c2, eT, ec, hin, hre⟩ := hh _ _ _ _ _ _ _ e1 hj.tail
      dsimp only at eT
      refine next h (W := a :: w1 ++ w2) (by rw [eT]; simp) ?_
      rw [erase_node, ec]
      exact .prefixOp ho (by omega) hin hre
    rcases ite_cases h with ⟨hc1, h⟩ | ⟨_, h⟩
    · obtain ⟨⟨e, s1⟩, e1, h⟩ := bind_ok h
      obtain ⟨⟨sp, s2⟩, e2, h⟩ := bind_ok h
      obtain ⟨ws, l, eT, r, _⟩ := he _ _ _ _ e1 hj.tail
      obtain ⟨b, eb, hb⟩ := expect_ok e2
      dsimp only at eT eb
      rw [eb] at r eT
      exact next h (W := a :: ws ++ [b]) (by rw [eT]; simp) (.paren (by simpa using hc1) hb r)
    rcases ite_cases h with ⟨hc1, h⟩ | ⟨_, h⟩
    · rcases ite_cases h with ⟨_, h⟩ | ⟨hg, h⟩
      · exact (fail_ok h).elim
      refine next h (W := [a]) rfl ?_
      rw [erase_node]
      refine .anon (by simpa using hc1) ?_
      rintro ⟨n, h1, h2, c, h3, h4⟩
      dsimp only at h1
      apply hg
      simp [h1, h2, h3, h4]
    rcases ite_cases h with ⟨hc1, h⟩ | ⟨_, h⟩
    · obtain ⟨⟨e, s1⟩, e1, h⟩ := bind_ok h
      obtain ⟨ws, eT, r⟩ := ht _ _ _ _ e1 hj.tail
      exact next h (W := a :: ws) (by rw [List.cons_append, ← eT]) (.list (by simpa using hc1) r)
    rcases ite_cases h with ⟨_, h⟩ | ⟨hn, h⟩
    · exact (fail_ok h).elim
    have hn : IsName ops a.text := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hn
      exact isName_iff.2 hn
    cases T with
    | cons b rest =>
      dsimp only at h
      rcases ite_cases h with ⟨hb, h⟩ | ⟨hb, h⟩
      · obtain ⟨⟨es, p, s1⟩, e1, h⟩ := bind_ok h
        obtain ⟨ws, eT, r⟩ := hc _ _ _ _ e1 hj.tail.tail
        dsimp only at eT
        refine next h (W := a :: b :: ws) (by rw [eT]; simp) ?_
        rw [erase_node]
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact .node hn hb.1 r
      · refine next h (W := [a]) rfl ?_
        rw [erase_node]
        refine .name hn ?_
        intro n h1 h2
        cases h1
        apply hb
        simp [h2, hj b (by simp)]
    | nil =>
      refine next h (W := [a]) rfl ?_
      rw [erase_node]
      exact .name hn (by intro n h1; cases h1)

theorem sound_all (f : Nat) : SExpr ops f ∧ SLoop ops f ∧ SHoles ops f ∧ SChildren ops f ∧
    STail ops f ∧ SItems ops f := by
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m s t s' h; unfold expr at h; exact (fail_ok h).elim
    · intro m l k s t s' h; unfold loop at h; exact (fail_ok h).elim
    · intro o ns st s es p s' h; unfold holes at h; exact (fail_ok h).elim
    · intro s es p s' h; unfold children at h; exact (fail_ok h).elim
    · intro st s t s' h; unfold listTail at h; exact (fail_ok h).elim
    · intro s es p s' h; unfold items at h; exact (fail_ok h).elim
  | succ f ih =>
    obtain ⟨he, hl, hh, hc, ht, hi⟩ := ih
    exact ⟨sExpr hl he hh hc ht, sLoop hl he hh, sHoles he hh, sChildren hi, sTail he ht, sItems he hi⟩

/-! ## `lex` は、後で付ける印を付けない -/

/-- 項目を切り出すときに付ける印が、まだない。 -/
def Plain (t : Token) : Prop := t.detached = false ∧ t.para = false ∧ t.ruled = false

theorem flush_joined {s : LexState} (h : ∀ t ∈ s.toks, Plain t) :
    ∀ t ∈ s.flush.toks, Plain t := by
  unfold LexState.flush
  split
  · exact h
  · intro t ht
    rcases Array.mem_push.1 ht with ht | ht
    · exact h t ht
    · rw [ht]; exact ⟨rfl, rfl, rfl⟩

theorem endDashes_joined {s : LexState} (h : ∀ t ∈ s.toks, Plain t) :
    ∀ t ∈ s.endDashes.toks, Plain t := by
  unfold LexState.endDashes
  split
  · exact h
  · split
    · exact h
    · intro t ht
      rcases Array.mem_push.1 ht with ht | ht
      · exact h t ht
      · rw [ht]; exact ⟨rfl, rfl, rfl⟩

theorem advance_toks (s : LexState) (c : Char) : (s.advance c).toks = s.toks := by
  unfold LexState.advance; split <;> rfl

theorem push_joined {ts : Array Token} {a : Token} (h : ∀ t ∈ ts, Plain t)
    (ha : Plain a) : ∀ t ∈ ts.push a, Plain t := by
  intro t ht
  rcases Array.mem_push.1 ht with ht | ht
  · exact h t ht
  · rw [ht]; exact ha

theorem read_joined {s s' : LexState} {c : Char} (h : ∀ t ∈ s.toks, Plain t)
    (hs : s.read c = .ok s') : ∀ t ∈ s'.toks, Plain t := by
  have h2 := flush_joined h
  unfold LexState.read at hs
  split at hs
  · cases hs
    unfold LexState.inBlock
    dsimp only
    split
    · simpa only [advance_toks] using h
    split <;> simpa only [advance_toks] using h
  rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
  · cases hs; simpa only [advance_toks] using h
  rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
  · cases hs; simpa only [advance_toks] using h2
  rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
  · cases hs
    unfold LexState.solo pushSolo
    simp only [advance_toks]
    split
    · split
      · refine push_joined (fun t ht => h2 t ?_) ⟨rfl, rfl, rfl⟩
        rw [Array.mem_def, Array.toList_pop] at ht
        exact Array.mem_def.2 (List.dropLast_subset _ ht)
      · exact push_joined h2 ⟨rfl, rfl, rfl⟩
    · exact push_joined h2 ⟨rfl, rfl, rfl⟩
  rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
  · cases hs
    unfold LexState.second
    dsimp only
    split <;> (simp only [advance_toks]; exact flush_joined h)
  rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
  · cases hs
  cases hs
  unfold LexState.letter
  simp only [advance_toks]
  split <;> split <;> assumption

theorem step_joined {s s' : LexState} {c : Char} (h : ∀ t ∈ s.toks, Plain t)
    (hs : s.step c = .ok s') : ∀ t ∈ s'.toks, Plain t := by
  unfold LexState.step at hs
  split at hs
  · rcases ite_cases hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · cases hs; simpa only [advance_toks] using h
    · exact read_joined (endDashes_joined h) hs
  · exact read_joined h hs

theorem lex_plain {src : String} {toks : List Token} (h : lex src = .ok toks) : ∀ t ∈ toks, Plain t := by
  unfold lex at h
  obtain ⟨s, h1, h⟩ := bind_ok h
  have run : ∀ (cs : List Char) (s s' : LexState), cs.foldlM LexState.step s = .ok s' →
      (∀ t ∈ s.toks, Plain t) → ∀ t ∈ s'.toks, Plain t := by
    intro cs
    induction cs with
    | nil => intro s s' h hj; cases h; exact hj
    | cons c cs ih =>
      intro s s' h hj
      rw [List.foldlM_cons] at h
      obtain ⟨s1, h1, h⟩ := bind_ok h
      exact ih _ _ h (step_joined hj h1)
  have hj := run _ _ _ h1 (by simp)
  unfold lexEnd at h
  split at h
  · cases h
  · cases h
    intro t ht
    exact flush_joined (endDashes_joined hj) t (Array.mem_def.2 ht)

theorem lex_joined {src : String} {toks : List Token} (h : lex src = .ok toks) : Joined toks :=
  fun t ht => (lex_plain h t ht).1

/-- 健全性。実装が返した木は、仕様でも読める。 -/
theorem sound (ops : Ops) (src : String) (toks : List Token) (t : Tree)
    (hl : lex src = .ok toks) (hp : parse ops src = .ok t) : Reads ops toks t.erase := by
  rw [parse_eq] at hp; unfold parseWith at hp
  obtain ⟨toks', h1, hp⟩ := bind_ok hp
  rw [hl] at h1; cases h1
  obtain ⟨⟨e, s⟩, h2, hp⟩ := bind_ok hp
  rcases ite_cases hp with ⟨he, hp⟩ | ⟨_, hp⟩
  · cases hp
    obtain ⟨ws, level, eT, r, _⟩ := (sound_all _).1 _ _ _ _ h2 (lex_joined hl)
    have he : s.toks = [] := by simpa using he
    dsimp only at eT
    rw [he, List.append_nil] at eT
    rw [he] at r
    exact ⟨level, eT ▸ r⟩
  · exact (fail_ok hp).elim

end Mixfix.Spec
