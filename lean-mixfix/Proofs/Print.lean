import Proofs.Read

/-!
# 表示の各部分が、読めて、語もくっつかない

`pieces`、`holePieces`、`itemPieces`、`tailPieces` の再帰に沿った、1 つの帰納法。
-/
namespace Mixfix

/-! ## 語の列の補題 -/

theorem fits_split : ∀ {a b : List Piece} {T : List Token}, Fits T (a ++ b) →
    ∃ A B, T = A ++ B ∧ Fits A a ∧ Fits B b
  | [], _, T, h => ⟨[], T, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | p :: a, b, t :: T, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨A, B, e, ha, hb⟩ := fits_split h4
    exact ⟨t :: A, B, by rw [e]; rfl, ⟨h1, h2, h3, ha⟩, hb⟩

theorem fits_cons {p : Piece} {b : List Piece} {T : List Token} (h : Fits T (p :: b)) :
    ∃ t B, T = t :: B ∧ t.text = p.text ∧ (p.glued = false → t.glued = false) ∧ t.detached = false ∧
      Fits B b := by
  cases T with
  | nil => exact h.elim
  | cons t B =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨t, B, rfl, h1, ?_, h3, h4⟩
    intro hp
    cases hg : t.glued with
    | false => rfl
    | true => rw [h2 hg] at hp; cases hp

theorem fits_nil {T : List Token} (h : Fits T []) : T = [] := by
  cases T with
  | nil => rfl
  | cons _ _ => exact h.elim

theorem fits_spaced {a : List Piece} {T : List Token} (h : Fits T (spaced a)) : Fits T a := by
  cases a with
  | nil => exact h
  | cons p a =>
    cases T with
    | nil => exact h.elim
    | cons t T =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨h1, fun hg => absurd (h2 hg) (by simp), h3, h4⟩

theorem good_mono {a : List Piece} (o : Bool) (h : Good false a) : Good o a := by
  cases a with
  | nil => trivial
  | cons p a => exact ⟨h.1, fun hg => .inr ((h.2.1 hg).resolve_left (by simp)), h.2.2⟩

theorem good_true {a : List Piece} {o : Bool} (h : Good o a) : Good true a := by
  cases a with
  | nil => trivial
  | cons p a => exact ⟨h.1, fun _ => .inl rfl, h.2.2⟩

theorem good_append : ∀ {a b : List Piece} {o : Bool}, Good o a → Good false b → Good o (a ++ b)
  | [], _, o, _, hb => good_mono o hb
  | _ :: _, _, _, ha, hb => ⟨ha.1, ha.2.1, good_append ha.2.2 hb⟩

theorem good_spaced {a : List Piece} (h : Good true a) : Good false (spaced a) := by
  cases a with
  | nil => trivial
  | cons p a => exact ⟨h.1, fun hg => absurd hg (by simp), h.2.2⟩

theorem word_solo {w : String} (h : isOpen w = true ∨ isClose w = true ∨ w = "_" ∨ w = "|") :
    oneWord w = true := by
  simp [isOpen, isClose, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
    simp [oneWord, isSolo, classify, isWordChar, isSymbolChar, String.contains_char_eq]

theorem good_close {w : String} {o' : Bool} (h : isClose w = true ∧ isOpen w = o') {b : List Piece}
    (hb : Good o' b) (o : Bool) : Good o (⟨w, true⟩ :: b) :=
  ⟨word_solo (.inr (.inl h.1)), fun _ => .inr h.1, by rw [h.2]; exact hb⟩

theorem good_last {w : String} (h : w = ")" ∨ w = "]") (o : Bool) : Good o [⟨w, true⟩] := by
  rcases h with h | h <;> subst h <;> exact good_close (o' := false) (b := []) (by decide) trivial o

theorem good_wrap {b : Bool} {a : List Piece} (h : Good true a) : Good true (wrap b a) := by
  cases b with
  | false => exact h
  | true =>
    exact ⟨word_solo (.inl (by decide)), fun _ => .inl rfl,
      good_append (a := a) h (good_last (by simp) _)⟩

/-! ## 後ろに来る語の補題 -/

theorem next_close {ops : Ops} (ht : Table ops) {follow} {t : Token} {R}
    (h : t.text = ")" ∨ t.text = "]") : Next ops follow (t :: R) := by
  refine ⟨?_, fun _ => ?_, .inl (stop_close ht h)⟩
  · rcases h with h | h <;> rw [h] <;> simp
  · rcases h with h | h <;> rw [h] <;> decide

theorem next_word {ops : Ops} {fol} {t : Token} {R} (h1 : t.text ≠ "[") (h2 : t.glued = false)
    (h3 : Stop ops t.text ∨ ∃ p, fol = some p ∧
      ((∃ q, ops.infixOf t.text = some q ∧ q.prec = p) ∨
       (ops.infixOf t.text = none ∧ ∃ app, ops.juxta = some app ∧ app.prec = p))) :
    Next ops fol (t :: R) :=
  ⟨fun h => absurd h h1, fun h => absurd h (by simp [h2]), h3.imp id .inr⟩

theorem next_sep {ops : Ops} (ht : Table ops) {w : String} (hw : w = "," ∨ w = "|") {t : Token} {R}
    (h : t.text = w) (hg : w = "|" → t.glued = false) : Next ops (sepPrec ops w) (t :: R) := by
  refine ⟨?_, fun hg' => ?_, ?_⟩
  · rw [h]; rcases hw with h | h <;> subst h <;> simp
  · rcases hw with h' | h'
    · rw [h, h']; decide
    · rw [hg h'] at hg'; cases hg'
  · rw [h]
    cases e : ops.infixOf w with
    | none =>
      refine .inl ⟨e, fun app => ?_⟩
      rcases hw with h | h <;> subst h
      · exact not_arg_comma ht app
      · exact not_arg_bar app
    | some q => exact .inr (.inr ⟨q.prec, by simp [sepPrec, e], .inl ⟨q, rfl, rfl⟩⟩)

theorem below_sep {ops : Ops} (ht : Table ops) {w : String} (hw : w = "," ∨ w = "|") :
    Below (sepPrec ops w) argLevel := by
  intro p hp
  unfold sepPrec at hp
  cases e : ops.infixOf w with
  | none => rw [e] at hp; cases hp
  | some q =>
    rw [e] at hp; cases hp
    obtain ⟨h1, h2, h3, h4⟩ := infixOf_some e
    have hf := ht.fine q h1 h2
    rcases hw with h | h <;> subst h
    · exact hf.commaPrec h4
    · exact hf.barPrec h3 h4

theorem below_list {ops : Ops} (ht : Table ops) (t : Hedge Unit) : Below (listFollow ops t) argLevel := by
  obtain ⟨_, l, cs⟩ := t
  unfold listFollow
  dsimp only
  by_cases h1 : l = .mix "[_|_]" ∧ cs.length = 2
  · rw [ite_eq_left h1]; exact below_sep ht (.inl rfl)
  rw [ite_eq_right h1]
  by_cases h2 : l = .sym "[]" ∧ cs = []
  · rw [ite_eq_left h2]; exact below_none _
  · rw [ite_eq_right h2]; exact below_sep ht (.inr rfl)

/-! ## 括弧 -/

theorem reads_paren {ops : Ops} (ht : Table ops) {h : Hedge Unit} {ps : List Piece}
    {mp₀ fol₀} (hr : Reads ops h mp₀ fol₀ ps) {mp : Nat} (hmp : mp ≤ atomLevel) (follow : Option Nat) :
    Reads ops h mp follow (wrap true ps) := by
  intro T hT m hm R eof hn f hf
  obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hT
  obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hB
  obtain ⟨c, D, rfl, h2, _, _, hD⟩ := fits_cons hC
  cases fits_nil hD
  simp at hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨e, he, hh⟩ := hr.done (f := g) hA (Nat.zero_le _) (R := c :: R) eof (next_close ht (.inl h2))
    (next_close ht (.inl h2)) (below_none _) (by omega)
  refine ⟨e.setAnn ⟨t.span.start, c.span.stop⟩, atomLevel, g, ?_, by simpa using hh, hmp, by simp⟩
  have := expr_paren (R := R) (m := m) ht h1 h2 he
  simpa using this

/-! ## 本体 -/

/-- 最初の名前より後ろを読む。 -/
def ReadsHoles (ops : Ops) (o : Op) (follow : Option Nat) (ns : List String)
    (cs : List (Hedge Unit)) (ps : List Piece) : Prop :=
  ∀ T, Fits T ps → ∀ R eof, Next ops follow R → (o.rightOpen = true → Below follow o.rightMin) →
    ∀ f stop, 2 * T.length + 3 ≤ f →
    ∃ ts stop', holes ops f o ns stop ⟨T ++ R, eof⟩ = .ok (ts, stop', ⟨R, eof⟩) ∧ ts.map Hedge.erase = cs

/-- `f[` の後ろを読む。 -/
def ReadsItems (ops : Ops) (cs : List (Hedge Unit)) (ps : List Piece) : Prop :=
  ∀ T, Fits T ps → ∀ R eof f, 2 * T.length + 2 ≤ f →
    ∃ ts stop, items ops f ⟨T ++ R, eof⟩ = .ok (ts, stop, ⟨R, eof⟩) ∧ ts.map Hedge.erase = cs

/-- リストの 1 つ目の要素 `h` と、その後ろ `t` を読む。 -/
def ReadsTail (ops : Ops) (t : Hedge Unit) (ps : List Piece) : Prop :=
  ∀ h a, Reads ops h argLevel (listFollow ops t) a → ∀ A, Fits A a → ∀ T, Fits T ps →
    ∀ R eof start f, 2 * (A.length + T.length) + 2 ≤ f →
    ∃ e, listTail ops f start ⟨A ++ T ++ R, eof⟩ = .ok (e, ⟨R, eof⟩) ∧
      e.erase = .node () (.mix "[_|_]") [h, t]

theorem erase_node (a : Span) (l : Label) (cs : List Tree) :
    (Hedge.node a l cs).erase = .node () l (cs.map Hedge.erase) := by
  simp [Hedge.erase]

/-- 木 `h` の表示は、どの場所でも読める。 -/
def PiecesOk (ops : Ops) (h : Hedge Unit) : Prop :=
  ∀ (mp : Nat) (fol : Option Nat) (ps : List Piece), mp ≤ atomLevel → pieces ops mp fol h = .ok ps →
    Good true ps ∧ Reads ops h mp fol ps

theorem holes_ok {ops : Ops} (ht : Table ops) {o : Op} (ho : o ∈ ops) (hk : o.isOp) (fol : Option Nat) :
    ∀ (ns : List String) (cs : List (Hedge Unit)) (ps : List Piece),
    (∀ c ∈ cs, PiecesOk ops c) →
    (∀ n ∈ ns, oneWord n = true ∧ n ≠ "[" ∧ Stop ops n) → holePieces ops o fol ns cs = .ok ps →
    Good false ps ∧ ReadsHoles ops o fol ns cs ps
  | [], [], ps, _, _, hp => by
    unfold holePieces at hp
    obtain ⟨hr, hp⟩ := ite_ok hp
    cases hp
    refine ⟨trivial, ?_⟩
    intro T hT R eof _ _ f stop hf
    cases fits_nil hT
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨[], stop, ?_, rfl⟩
    unfold holes; rw [ite_eq_right hr]; rfl
  | [], [c], ps, ih, _, hp => by
    unfold holePieces at hp
    rcases ite_cases hp with ⟨hr, hp⟩ | ⟨_, hp⟩
    case inr => cases hp
    obtain ⟨a, ha, hp⟩ := bind_ok hp
    cases hp
    obtain ⟨g1, r1⟩ := ih c (by simp) _ _ a (rightMin_le ht ho hk hr) ha
    refine ⟨good_spaced g1, ?_⟩
    intro T hT R eof hn hb f stop hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨e, he, hh⟩ := r1.done (f := g) (fits_spaced hT) (Nat.le_refl _) eof hn hn (hb hr) (by omega)
    refine ⟨[e], e.ann.stop, ?_, by simp [hh]⟩
    unfold holes; rw [ite_eq_left hr]; simp [he, bind, Except.bind, pure, Except.pure]
  | [], _ :: _ :: _, _, _, _, hp => by unfold holePieces at hp; cases hp
  | _ :: _, [], _, _, _, hp => by unfold holePieces at hp; cases hp
  | n :: ns, c :: cs, ps, ih, hns, hp => by
    unfold holePieces at hp
    obtain ⟨a, ha, hp⟩ := bind_ok hp
    obtain ⟨b, hb, hp⟩ := bind_ok hp
    cases hp
    obtain ⟨hw, hne, hstop⟩ := hns n (by simp)
    obtain ⟨g1, r1⟩ := ih c (by simp) _ _ a (Nat.zero_le _) ha
    obtain ⟨g2, r2⟩ := holes_ok ht ho hk fol ns cs b (fun c hc => ih c (by simp [hc]))
      (fun n hn => hns n (by simp [hn])) hb
    refine ⟨good_append (good_spaced g1) ⟨hw, fun hg => absurd hg (by simp), good_mono _ g2⟩, ?_⟩
    intro T hT R eof hn hbe f stop hf
    obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hT
    obtain ⟨t, B, rfl, h1, h2, _, hB⟩ := fits_cons hC
    simp at hf h1
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hnx : Next ops none (t :: (B ++ R)) :=
      next_word (by rw [h1]; exact hne) (h2 rfl) (.inl (by rw [h1]; exact hstop))
    obtain ⟨e, he, hh⟩ := r1.done (f := g) (fits_spaced hA) (Nat.le_refl _) eof hnx hnx (below_none _) (by omega)
    obtain ⟨es, stop', hes, hhs⟩ := r2 B hB R eof hn hbe g t.span.stop (by omega)
    refine ⟨e :: es, stop', ?_, by simp [hh, hhs]⟩
    unfold holes
    simp [he, hes, State.expect, h1, bind, Except.bind, pure, Except.pure]

theorem items_ok {ops : Ops} (ht : Table ops) : ∀ (cs : List (Hedge Unit)) (ps : List Piece),
    (∀ c ∈ cs, PiecesOk ops c) → cs ≠ [] → itemPieces ops cs = .ok ps →
    Good true ps ∧ ReadsItems ops cs ps ∧ ∀ T, Fits T ps → ∃ t ts, T = t :: ts ∧ t.text ≠ "]"
  | [], _, _, h, _ => absurd rfl h
  | [c], ps, ih, _, hp => by
    unfold itemPieces at hp
    obtain ⟨a, ha, hp⟩ := bind_ok hp
    cases hp
    obtain ⟨g1, r1⟩ := ih c (by simp) _ _ a (by decide) ha
    refine ⟨good_append g1 (good_last (by simp) _), ?_, ?_⟩
    · intro T hT R eof f hf
      obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hT
      obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hC
      cases fits_nil hB
      simp at hf h1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hnx : Next ops none (t :: R) := next_close ht (.inr h1)
      obtain ⟨e, he, hh⟩ := r1.done (f := g) hA (Nat.le_refl _) eof hnx hnx (below_none _) (by omega)
      refine ⟨[e], t.span.stop, ?_, by simp [hh]⟩
      unfold items
      simp [he, h1, bind, Except.bind, pure, Except.pure]
    · intro T hT
      obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hT
      obtain ⟨t, ts, rfl, h, _⟩ := r1.head ht hA
      exact ⟨t, ts ++ C, rfl, h⟩
  | c :: d :: cs, ps, ih, _, hp => by
    unfold itemPieces at hp
    obtain ⟨a, ha, hp⟩ := bind_ok hp
    obtain ⟨b, hb, hp⟩ := bind_ok hp
    cases hp
    obtain ⟨g1, r1⟩ := ih c (by simp) _ _ a (by decide) ha
    obtain ⟨g2, r2, _⟩ := items_ok ht (d :: cs) b (fun c hc => ih c (List.mem_cons_of_mem _ hc)) (by simp) hb
    refine ⟨good_append g1 (good_close (o' := false) (by decide) (good_spaced g2) _), ?_, ?_⟩
    · intro T hT R eof f hf
      obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hT
      obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hC
      simp at hf h1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hnx : Next ops (sepPrec ops ",") (t :: (B ++ R)) := next_sep ht (.inl rfl) h1 (by simp)
      obtain ⟨e, he, hh⟩ := r1.done (f := g) hA (Nat.le_refl _) eof hnx hnx (below_sep ht (.inl rfl)) (by omega)
      obtain ⟨es, stop, hes, hhs⟩ := r2 B (fits_spaced hB) R eof g (by omega)
      refine ⟨e :: es, stop, ?_, by simp [hh, hhs]⟩
      unfold items
      simp [he, h1, hes, bind, Except.bind, pure, Except.pure]
    · intro T hT
      obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hT
      obtain ⟨t, ts, rfl, h, _⟩ := r1.head ht hA
      exact ⟨t, ts ++ C, rfl, h⟩

theorem tail_ok {ops : Ops} (ht : Table ops) : ∀ (t : Hedge Unit) (ps : List Piece),
    (∀ c, sizeOf c ≤ sizeOf t → PiecesOk ops c) →
    tailPieces ops t = .ok ps → Good false ps ∧ ReadsTail ops t ps
  | .node _ l cs, ps, ih, hp => by
    unfold tailPieces at hp
    by_cases h1 : l = .mix "[_|_]" ∧ cs.length = 2
    · rw [ite_eq_left h1] at hp
      have hfol : ∀ u, listFollow ops (.node u l cs) = sepPrec ops "," := by
        intro u; unfold listFollow; dsimp only; rw [ite_eq_left h1]
      obtain ⟨rfl, hlen⟩ := h1
      match cs, hlen, hp, ih, hfol with
      | [h, t], _, hp, ih, hfol =>
      obtain ⟨a, ha, hp⟩ := bind_ok hp
      obtain ⟨b, hb, hp⟩ := bind_ok hp
      cases hp
      obtain ⟨g1, r1⟩ := ih h (by simp; omega) _ _ a (by decide) ha
      obtain ⟨g2, r2⟩ := tail_ok ht t b (fun c hc => ih c (by simp; omega)) hb
      refine ⟨good_close (o' := false) (by decide) (good_append (good_spaced g1) g2) _, ?_⟩
      intro x p rx X hX T hT R eof start f hf
      obtain ⟨c, B, rfl, h1, _, _, hB⟩ := fits_cons hT
      obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hB
      simp at hf h1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [hfol] at rx
      have hnx : Next ops (sepPrec ops ",") (c :: (A ++ (C ++ R))) := next_sep ht (.inl rfl) h1 (by simp)
      obtain ⟨e, he, hh⟩ := rx.done (f := g) hX (Nat.le_refl _) eof hnx hnx (below_sep ht (.inl rfl)) (by omega)
      obtain ⟨t0, ts, rfl, hx, _⟩ := rx.head ht hX
      obtain ⟨e2, he2, hh2⟩ := r2 h a r1 A (fits_spaced hA) C hC R eof c.span.stop g (by omega)
      obtain ⟨t1, ts1, rfl, hx1, _⟩ := r1.head ht (fits_spaced hA)
      simp at he he2
      refine ⟨.node ⟨start, e2.ann.stop⟩ (.mix "[_|_]") [e, e2], ?_, ?_⟩
      · unfold listTail
        simp [hx, he, h1, hx1, he2, bind, Except.bind, pure, Except.pure, Hedge.ann]
      · simp [erase_node, hh, hh2]
    rw [ite_eq_right h1] at hp
    by_cases h2 : l = .sym "[]" ∧ cs = []
    · rw [ite_eq_left h2] at hp
      cases hp
      have hfol : ∀ u, listFollow ops (.node u l cs) = none := by
        intro u; unfold listFollow; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
      obtain ⟨rfl, rfl⟩ := h2
      refine ⟨good_last (by simp) _, ?_⟩
      intro x p rx X hX T hT R eof start f hf
      obtain ⟨c, B, rfl, h1, _, _, hB⟩ := fits_cons hT
      cases fits_nil hB
      simp at hf h1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [hfol] at rx
      have hnx : Next ops none (c :: R) := next_close ht (.inr h1)
      obtain ⟨e, he, hh⟩ := rx.done (f := g) hX (Nat.le_refl _) eof hnx hnx (below_none _) (by omega)
      obtain ⟨t0, ts, rfl, hx, _⟩ := rx.head ht hX
      simp at he
      refine ⟨.node ⟨start, c.span.stop⟩ (.mix "[_|_]") [e, .node c.span (.sym "[]") []], ?_, ?_⟩
      · unfold listTail
        simp [hx, he, h1, bind, Except.bind, pure, Except.pure, Hedge.ann]
      · simp [erase_node, hh]
    · rw [ite_eq_right h2] at hp
      obtain ⟨a, ha, hp⟩ := bind_ok hp
      cases hp
      have hfol : ∀ u, listFollow ops (.node u l cs) = sepPrec ops "|" := by
        intro u; unfold listFollow; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]
      obtain ⟨g1, r1⟩ := ih _ (Nat.le_refl _) _ _ a (by decide) ha
      refine ⟨good_append (a := ⟨"|", false⟩ :: spaced a)
        ⟨word_solo (by simp), fun hg => absurd hg (by simp), good_mono _ (good_spaced g1)⟩ (good_last (by simp) _), ?_⟩
      intro x p rx X hX T hT R eof start f hf
      obtain ⟨c, B, rfl, h1, h2, _, hB⟩ := fits_cons hT
      obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hB
      obtain ⟨d, D, rfl, h3, _, _, hD⟩ := fits_cons hC
      cases fits_nil hD
      simp at hf h1 h3
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [hfol] at rx
      have hnx : Next ops (sepPrec ops "|") (c :: (A ++ (d :: R))) :=
        next_sep ht (.inr rfl) h1 (fun _ => h2 rfl)
      obtain ⟨e, he, hh⟩ := rx.done (f := g) hX (Nat.le_refl _) eof hnx hnx (below_sep ht (.inr rfl)) (by omega)
      obtain ⟨t0, ts, rfl, hx, _⟩ := rx.head ht hX
      have hnx2 : Next ops none (d :: R) := next_close ht (.inr h3)
      obtain ⟨e2, he2, hh2⟩ := r1.done (f := g) (fits_spaced hA) (Nat.le_refl _) eof hnx2 hnx2 (below_none _) (by omega)
      simp at he
      refine ⟨.node ⟨start, d.span.stop⟩ (.mix "[_|_]") [e, e2], ?_, ?_⟩
      · unfold listTail
        simp [hx, he, h1, he2, State.expect, h3, bind, Except.bind, pure, Except.pure]
      · simp [erase_node, hh, hh2]

theorem node_ok {ops : Ops} (ht : Table ops) : ∀ (h : Hedge Unit),
    (∀ c, sizeOf c < sizeOf h → PiecesOk ops c) → PiecesOk ops h
  | .node _ (.rule _) _, _, _, _, _, _, hp => by unfold pieces at hp; cases hp
  | .node _ (.sym n) cs, ih, mp, fol, ps, hmp, hp => by
    unfold pieces at hp
    rcases ite_cases hp with ⟨hc, hp⟩ | ⟨_, hp⟩
    · -- []
      obtain ⟨rfl, rfl⟩ := hc
      cases hp
      refine ⟨⟨word_solo (.inl (by decide)), fun _ => .inl rfl, good_last (by simp) _⟩, ?_⟩
      intro T hT m hm R eof hn f hf
      obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hT
      obtain ⟨c, D, rfl, h2, _, _, hD⟩ := fits_cons hB
      cases fits_nil hD
      simp at hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      refine ⟨_, _, _, expr_list (T := [c]) (e := .node ⟨t.span.start, c.span.stop⟩ (.sym "[]") []) ht h1 ?_,
        by simp [erase_node], hmp, by simp⟩
      unfold listTail; simp [h2]; rfl
    rcases ite_cases hp with ⟨hc, hp⟩ | ⟨_, hp⟩
    · -- _
      obtain ⟨rfl, rfl⟩ := hc
      cases hp
      refine ⟨⟨word_solo (by simp), fun _ => .inl rfl, trivial⟩, ?_⟩
      intro T hT m hm R eof hn f hf
      obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hT
      cases fits_nil hB
      simp at hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      exact ⟨_, _, _, expr_anon ht h1 hn, by simp [erase_node], hmp, by simp⟩
    obtain ⟨hname, hp⟩ := ite_ok hp
    simp [printableName] at hname
    obtain ⟨⟨hres, hisn⟩, hone⟩ := hname
    rcases ite_cases hp with ⟨hc, hp⟩ | ⟨hne, hp⟩
    · -- 名前
      subst hc
      cases hp
      refine ⟨⟨hone, fun _ => .inl rfl, trivial⟩, ?_⟩
      intro T hT m hm R eof hn f hf
      obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hT
      cases fits_nil hB
      simp at hf h1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      exact ⟨_, _, _, expr_name ht (by rw [h1]; exact hres) (by rw [h1]; exact hisn) hn,
        by simp [erase_node, h1], hmp, by simp⟩
    · -- f[..]
      obtain ⟨is, hi, hp⟩ := bind_ok hp
      cases hp
      obtain ⟨g1, r1⟩ := items_ok ht cs is (fun c hc => ih c (by
        have := List.sizeOf_lt_of_mem hc; simp; omega)) hne hi
      refine ⟨⟨hone, fun _ => .inl rfl, good_close (o' := true) (by decide) g1 _⟩, ?_⟩
      intro T hT m hm R eof hn f hf
      obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hT
      obtain ⟨b, D, rfl, h2, _, hd, hD⟩ := fits_cons hB
      simp at hf h1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      obtain ⟨ts, stop, hits, hts⟩ := r1.1 D hD R eof g (by omega)
      obtain ⟨d, ds, rfl, hdw⟩ := r1.2 D hD
      refine ⟨_, _, g + 1, expr_args ht (by rw [h1]; exact hres) (by rw [h1]; exact hisn) h2 hd
        (cs := ts) (stop := stop) ?_, by simp [erase_node, h1, hts], hmp, by simp; omega⟩
      unfold children; simp [hdw]; simpa using hits
  | .node _ (.mix p) cs, ih, mp, fol, ps, hmp, hp => by
    unfold pieces at hp
    rcases ite_cases hp with ⟨hc, hp⟩ | ⟨_, hp⟩
    · -- リスト
      obtain ⟨rfl, hlen⟩ := hc
      match cs, hlen, hp with
      | [h, t], _, hp =>
        obtain ⟨a, ha, hp⟩ := bind_ok hp
        obtain ⟨b, hb, hp⟩ := bind_ok hp
        cases hp
        obtain ⟨g1, r1⟩ := ih h (by simp; omega) _ _ a (by decide) ha
        obtain ⟨g2, r2⟩ := tail_ok ht t b (fun c hc => ih c (by simp; omega)) hb
        refine ⟨⟨word_solo (.inl (by decide)), fun _ => .inl rfl, good_append (a := a) g1 g2⟩, ?_⟩
        intro T hT m hm R eof hn f hf
        obtain ⟨t', B, rfl, h1, _, _, hB⟩ := fits_cons hT
        obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hB
        simp at hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        obtain ⟨e, he, hh⟩ := r2 h a r1 A hA C hC R eof t'.span.start g (by omega)
        exact ⟨_, _, _, expr_list ht h1 he, hh, hmp, by simp⟩
    · -- 演算子
      cases hfind : ops.find? (fun o => o.kind == .op && o.pattern == p) with
      | none => rw [hfind] at hp; cases hp
      | some o =>
      have ho := List.mem_of_find?_eq_some hfind
      have hk := List.find?_some hfind
      simp only [Bool.and_eq_true] at hk
      obtain ⟨hk, hpat⟩ := hk
      have hpat : o.pattern = p := by simpa using hpat
      have hk : o.isOp := hk
      rw [hfind] at hp
      obtain ⟨_, hp⟩ := ite_ok hp
      dsimp only at hp
      -- 括弧を付けるかどうかを決めた後は、`mp'` と `fol'` だけを見る
      generalize hparen : (decide (o.level < mp) || (o.rightOpen && fol.any (o.rightMin ≤ ·))) = paren at hp
      generalize hmp' : (if paren = true then 0 else mp) = mp' at hp
      generalize hfol' : (if paren = true then none else fol) = fol' at hp
      have hlevel : mp' ≤ o.level := by
        subst hmp'; cases paren with
        | true => exact Nat.zero_le _
        | false => simp at hparen; simpa using hparen.1
      have hbelow : o.rightOpen = true → Below fol' o.rightMin := by
        intro hr; subst hfol'; cases paren with
        | true => exact below_none _
        | false =>
          intro q hq
          simp at hq
          simp [hr, hq] at hparen; exact hparen.2
      have hmp1 : mp' ≤ atomLevel := by
        subst hmp'; split
        · exact Nat.zero_le _
        · exact hmp
      suffices hbody : ∃ body, ps = wrap paren body ∧ Good true body ∧
          Reads ops (.node () (.mix p) cs) mp' fol' body by
        obtain ⟨body, rfl, g, r⟩ := hbody
        refine ⟨good_wrap g, ?_⟩
        subst hmp' hfol'
        cases paren with
        | true => exact reads_paren ht r hmp fol
        | false => exact r
      have hfine := ht.fine o ho hk
      rcases ite_cases hp with ⟨hl, hp⟩ | ⟨hl, hp⟩
      · match cs, hp with
        | l :: cs, hp =>
        obtain ⟨a, ha, hp⟩ := bind_ok hp
        have hlm := leftMin_le ht ho hk hl
        obtain ⟨g1, r1⟩ := ih l (by simp; omega) _ _ a (Nat.max_le.2 ⟨hlm, hmp1⟩) ha
        have hlev : o.level = o.prec := by simp [Op.level, hl]
        rcases ite_cases hp with ⟨happ, hp⟩ | ⟨happ, hp⟩
        · -- 適用
          match cs, hp with
          | [x], hp =>
          obtain ⟨b, hb, hp⟩ := bind_ok hp
          cases hp
          have hro : o.rightOpen = true := by
            rcases hfine.shape with h | h
            · exact h.2.2
            · exact absurd (h.2 "" (by rw [happ]; simp)) (by simp [oneWord])
          have hrm := rightMin_le ht ho hk hro
          obtain ⟨g2, r2⟩ := ih x (by simp; omega) _ _ b hrm hb
          have hj : ops.juxta = some o := by
            have := infixOf_lead ht ho hk hl
            have h0 : o.lead = "" := by unfold Op.lead; rw [happ]; rfl
            rw [h0] at this; exact this
          refine ⟨_, rfl, good_append g1 (good_spaced (good_wrap g2)), ?_⟩
          have r3 : Reads ops x o.rightMin fol' (wrap (argNeedsParen ops o b) b) := by
            cases hn : argNeedsParen ops o b with
            | false => exact r2
            | true => exact reads_paren ht r2 hrm fol'   -- 括弧の中では、下限も後ろの語も効かない
          intro T hT m hm R eof hn f hf
          obtain ⟨A, B, rfl, hA, hB⟩ := fits_split hT
          -- 引数の先頭の語は、引数の始まりと読まれる
          have hhead : ∃ t ts, B = t :: ts ∧ t.detached = false ∧ t.glued = false ∧
              ops.infixOf t.text = none ∧ startsArg ops o t.text = true := by
            obtain ⟨t, ts, rfl, _⟩ := r3.head ht (fits_spaced hB)
            cases hn : argNeedsParen ops o b with
            | true =>
              rw [hn] at hB
              obtain ⟨h1, h2, h3, _⟩ := hB
              have h1 : t.text = "(" := h1
              refine ⟨t, ts, rfl, h3, ?_, ?_, ?_⟩
              · cases hg : t.glued with
                | false => rfl
                | true => exact absurd (h2 hg) (by simp)
              · rw [h1]; exact infixOf_bad ht (by decide)
              · rw [h1]; unfold startsArg; simp only [Ops.lookup_prefixOf, Ops.lookup_reserved, Ops.lookup_inner]; rw [prefixOf_bad ht (.inl (by decide))]; simp
            | false =>
              rw [hn] at hB
              cases b with
              | nil => exact hB.elim
              | cons p b =>
                obtain ⟨h1, h2, h3, _⟩ := hB
                have h1 : t.text = p.text := h1
                simp [argNeedsParen] at hn
                refine ⟨t, ts, rfl, h3, ?_, by rw [h1]; exact hn.1, by rw [h1]; exact hn.2⟩
                cases hg : t.glued with
                | false => rfl
                | true => exact absurd (h2 hg) (by simp)
          obtain ⟨t, ts, rfl, hd, hg, hinf, hsa⟩ := hhead
          simp at hf
          have hnx : Next ops (some o.prec) (t :: (ts ++ R)) := by
            refine next_word ?_ hg (.inr ⟨o.prec, rfl, .inr ⟨hinf, o, hj, rfl⟩⟩)
            intro h; rw [h, not_arg_open ht] at hsa; cases hsa
          obtain ⟨le, lvl, f1, e1, he1, hlvl, hf1⟩ :=
            r1 A hA m (Nat.le_trans hm (Nat.le_max_right _ _)) _ eof hnx f (by omega)
          obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 1 := ⟨f1 - 1, by omega⟩
          have hA1 : 1 ≤ A.length := by obtain ⟨_, _, h, _⟩ := r1.head ht hA; rw [h]; simp
          obtain ⟨re, e2, he2⟩ := r3.done (f := g) (fits_spaced hB) (Nat.le_refl _) eof hn hn (hbelow hro)
            (by simp; omega)
          have e3 := e1.trans (loop_app hinf hj (Nat.le_trans hm (hlev ▸ hlevel))
              (Nat.le_trans (Nat.le_max_left _ _) hlvl) hd hg hsa e2)
          rw [← List.cons_append, ← List.append_assoc] at e3
          exact ⟨_, _, _, e3, by simp [erase_node, hpat, he1, he2], hlev ▸ hlevel, by simp; omega⟩
        · -- 中置・後置
          obtain ⟨b, hb, hp⟩ := bind_ok hp
          cases hp
          obtain ⟨g2, r2⟩ := holes_ok ht ho hk fol' o.names.tail cs b
            (fun c hc => ih c (by have := List.sizeOf_lt_of_mem hc; simp; omega))
            (fun n hn => ⟨(word_of_name ht ho hk happ (List.mem_of_mem_tail hn)).1,
              (word_of_name ht ho hk happ (List.mem_of_mem_tail hn)).2, stop_inner ht ho hk hn⟩) hb
          have hlw := word_of_name ht ho hk happ (lead_mem hfine.shape)
          refine ⟨_, rfl, good_append g1 ⟨hlw.1, fun hg => absurd hg (by simp), good_mono _ g2⟩, ?_⟩
          intro T hT m hm R eof hn f hf
          obtain ⟨A, C, rfl, hA, hC⟩ := fits_split hT
          obtain ⟨t, B, rfl, h1, h2, _, hB⟩ := fits_cons hC
          simp at hf h1
          have hinf : ops.infixOf t.text = some o := by rw [h1]; exact infixOf_lead ht ho hk hl
          have hnx : Next ops (some o.prec) (t :: (B ++ R)) :=
            next_word (by rw [h1]; exact hlw.2) (h2 rfl) (.inr ⟨o.prec, rfl, .inl ⟨o, hinf, rfl⟩⟩)
          obtain ⟨le, lvl, f1, e1, he1, hlvl, hf1⟩ :=
            r1 A hA m (Nat.le_trans hm (Nat.le_max_right _ _)) _ eof hnx f (by omega)
          obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 1 := ⟨f1 - 1, by omega⟩
          obtain ⟨es, stop, e2, he2⟩ := r2 B hB R eof hn hbelow g t.span.stop (by omega)
          have e3 := e1.trans (loop_infix hinf (Nat.le_trans hm (hlev ▸ hlevel))
              (Nat.le_trans (Nat.le_max_left _ _) hlvl) e2)
          rw [← List.cons_append, ← List.append_assoc] at e3
          exact ⟨_, _, _, e3, by simp [erase_node, hpat, he1, he2], hlev ▸ hlevel, by simp; omega⟩
      · -- 前置、閉じた形
        obtain ⟨b, hb, hp⟩ := bind_ok hp
        cases hp
        have hl : o.leftOpen = false := by simpa using hl
        have happ : o.names ≠ [""] := by
          intro h
          rcases hfine.shape with h' | h'
          · rw [h'.2.1] at hl; cases hl
          · exact absurd (h'.2 "" (by rw [h]; simp)) (by simp [oneWord])
        obtain ⟨g2, r2⟩ := holes_ok ht ho hk fol' o.names.tail cs b
          (fun c hc => ih c (by have := List.sizeOf_lt_of_mem hc; simp; omega))
          (fun n hn => ⟨(word_of_name ht ho hk happ (List.mem_of_mem_tail hn)).1,
            (word_of_name ht ho hk happ (List.mem_of_mem_tail hn)).2, stop_inner ht ho hk hn⟩) hb
        have hlw := word_of_name ht ho hk happ (lead_mem hfine.shape)
        refine ⟨_, rfl, ⟨hlw.1, fun _ => .inl rfl, good_mono _ g2⟩, ?_⟩
        intro T hT m hm R eof hn f hf
        obtain ⟨t, B, rfl, h1, _, _, hB⟩ := fits_cons hT
        simp at hf h1
        have hpre : ops.prefixOf t.text = some o := by rw [h1]; exact prefixOf_lead ht ho hk hl
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        obtain ⟨es, stop, e2, he2⟩ := r2 B hB R eof hn hbelow g t.span.stop (by omega)
        exact ⟨_, _, _, expr_prefix hpre (Nat.le_trans hm hlevel) e2, by simp [erase_node, hpat, he2],
          hlevel, by simp⟩

/-- どの木でも、表示できたなら読める。 -/
theorem pieces_ok {ops : Ops} (ht : Table ops) (h : Hedge Unit) : PiecesOk ops h :=
  node_ok ht h fun c _ => pieces_ok ht c
termination_by sizeOf h

end Mixfix
