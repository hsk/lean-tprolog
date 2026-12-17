import Proofs.Lines
import Proofs.Print

/-!
# 横線の規則を表示した文字列の、語の並び

`print` は規則を「前提 1 行ずつ、横線の行、結論の行」で書く。
読むときは、ファイルから項目を切り出し（`nextItem`）、横線を見つけ（`splitRule`）、
前提の並びを分ける（`premises`）。それぞれの段が、元の行に沿って切れることを示す。
-/
namespace Mixfix
open File

/-! ## 1 行 -/

/-- 行 `L` の語の列 `T` が、木 `h` を表す。 -/
structure OnLine (ops : Ops) (h : Hedge Unit) (L : Nat) (T : List Token) : Prop where
  reads : ∃ ps, Fits T ps ∧ Reads ops h 0 none ps
  placed : Placed L 1 false T
  head : ∃ t ts, T = t :: ts ∧ ops.infixOf t.text = none ∧ t.text ≠ "#"
  words : ∀ t ∈ T, t.text ≠ ";;" ∧ t.text ≠ "---" ∧ t.para = false ∧ t.detached = false

def depths (d : Nat) (T : List Token) : Nat := T.foldl (fun d t => depthAfter d t.text) d

theorem placed_all {L : Nat} : ∀ {T : List Token} {p : Nat} {g : Bool}, Placed L p g T →
    ∀ t ∈ T, t.span.start.line = L ∧ t.span.stop.line = L ∧ p ≤ t.span.start.col
  | [], _, _, _ => by simp
  | a :: T, p, g, h => by
    obtain ⟨h1, h2, h3, _, h5, _, h7⟩ := h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨h1, h2, h3⟩
    · obtain ⟨q1, q2, q3⟩ := placed_all h7 t ht
      exact ⟨q1, q2, by omega⟩

/-- 印 `ruled` を消す。読み方には関係しない。 -/
def unr (t : Token) : Token := { t with ruled := false }

theorem unr_eq {a b : Token} (h : unr a = unr b) :
    a.text = b.text ∧ a.span = b.span ∧ a.glued = b.glued ∧ a.detached = b.detached := by
  unfold unr at h
  injection h with h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem fits_unr : ∀ {T T' : List Token} {ps : List Piece}, T.map unr = T'.map unr → Fits T ps → Fits T' ps
  | [], [], _, _, h => h
  | [], _ :: _, _, e, _ => by simp at e
  | _ :: _, [], _, e, _ => by simp at e
  | a :: T, b :: T', ps, e, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    cases ps with
    | nil => exact h.elim
    | cons p ps =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have t1 : a.text = b.text := (unr_eq e1).1
      have t2 : a.glued = b.glued := (unr_eq e1).2.2.1
      have t3 : a.detached = b.detached := (unr_eq e1).2.2.2
      exact ⟨t1 ▸ h1, t2 ▸ h2, t3 ▸ h3, fits_unr e2 h4⟩

theorem placed_unr {L : Nat} : ∀ {T T' : List Token} {p : Nat} {g : Bool}, T.map unr = T'.map unr →
    Placed L p g T → Placed L p g T'
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, e, _ => by simp at e
  | _ :: _, [], _, _, e, _ => by simp at e
  | a :: T, b :: T', p, g, e, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have t1 : a.span = b.span := (unr_eq e1).2.1
    have t2 : a.glued = b.glued := (unr_eq e1).2.2.1
    rw [t1] at h1 h2 h3 h4 h5 h7
    exact ⟨h1, h2, h3, h4, h5, t2 ▸ h6, placed_unr e2 h7⟩

/-- `ruled` を見ない性質は、印を付けても変わらない。 -/
theorem all_unr {P : Token → Prop} (hP : ∀ t, P (unr t) ↔ P t) {T T' : List Token}
    (e : T.map unr = T'.map unr) (h : ∀ t ∈ T, P t) : ∀ t ∈ T', P t := by
  intro t ht
  have : unr t ∈ T.map unr := by rw [e]; exact List.mem_map_of_mem ht
  obtain ⟨t', h1, h2⟩ := List.mem_map.1 this
  exact (hP t).1 (h2 ▸ (hP t').2 (h t' h1))

theorem depths_unr {T T' : List Token} (e : T.map unr = T'.map unr) (d : Nat) : depths d T = depths d T' := by
  have : ∀ T : List Token, depths d T = depths d (T.map unr) := by
    intro T; unfold depths; rw [List.foldl_map]; rfl
  rw [this T, this T', e]

theorem OnLine.unr {ops h L T T'} (e : T.map unr = T'.map unr) (hl : OnLine ops h L T) : OnLine ops h L T' := by
  obtain ⟨⟨ps, h1, h2⟩, h3, ⟨t, ts, rfl, h4, h5⟩, h6⟩ := hl
  refine ⟨⟨ps, fits_unr e h1, h2⟩, placed_unr e h3, ?_, all_unr (fun _ => Iff.rfl) e h6⟩
  cases T' with
  | nil => simp at e
  | cons b T' =>
    rw [List.map_cons, List.map_cons, List.cons.injEq] at e
    have t1 : t.text = b.text := (unr_eq e.1).1
    exact ⟨b, T', rfl, t1 ▸ h4, t1 ▸ h5⟩

theorem fits_down {d : Nat} : ∀ {T : List Token} {ps : List Piece}, Fits T ps → Fits (T.map (Token.down d)) ps
  | [], _, h => h
  | a :: T, ps, h => by
    cases ps with
    | nil => exact h.elim
    | cons p ps => exact ⟨h.1, h.2.1, h.2.2.1, fits_down h.2.2.2⟩

theorem placed_down {L d : Nat} : ∀ {T : List Token} {p : Nat} {g : Bool}, Placed L p g T →
    Placed (L + d) p g (T.map (Token.down d))
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨congrArg (· + d) h1, congrArg (· + d) h2, h3, h4, h5, h6, placed_down h7⟩

theorem OnLine.down {ops h L T} (d : Nat) (hl : OnLine ops h L T) :
    OnLine ops h (L + d) (T.map (Token.down d)) := by
  obtain ⟨⟨ps, h1, h2⟩, h3, ⟨t, ts, rfl, h4, h5⟩, h6⟩ := hl
  refine ⟨⟨ps, fits_down h1, h2⟩, placed_down h3, ⟨_, _, rfl, h4, h5⟩, ?_⟩
  intro t ht
  obtain ⟨t', h7, rfl⟩ := List.mem_map.1 ht
  exact h6 t' h7

/-! ## 前提の並び -/

inductive Prems (ops : Ops) : Nat → List (Hedge Unit) → List Token → Prop where
  | nil {L} : Prems ops L [] []
  | cons {L h T hs A} : OnLine ops h L T → depths 0 T = 0 → Prems ops (L + 1) hs A →
      Prems ops L (h :: hs) (T ++ A)

variable {ops : Ops}

theorem Prems.unr {L hs A} (h : Prems ops L hs A) : ∀ {A'}, A.map unr = A'.map unr → Prems ops L hs A' := by
  induction h with
  | nil => intro A' e; cases A' with
    | nil => exact .nil
    | cons => simp at e
  | cons h1 h2 _ ih =>
    intro A' e
    rw [List.map_append] at e
    obtain ⟨T', B', rfl, e1, e2⟩ := List.map_eq_append_iff.1 e.symm
    exact .cons (h1.unr e1.symm) (by rw [← depths_unr e1.symm]; exact h2) (ih e2.symm)

theorem Prems.depth {L hs A} (h : Prems ops L hs A) : depths 0 A = 0 := by
  induction h with
  | nil => rfl
  | cons _ h2 _ ih =>
    unfold depths at *
    rw [List.foldl_append, h2, ih]

theorem Prems.words {L hs A} (h : Prems ops L hs A) : ∀ t ∈ A,
    t.text ≠ ";;" ∧ t.text ≠ "---" ∧ t.para = false ∧ t.span.stop.line < L + hs.length ∧
      ¬ (t.text = "#" ∧ t.span.start.col = 1) := by
  induction h with
  | nil => simp
  | cons h1 _ _ ih =>
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨w1, w2, w3, _⟩ := h1.words t ht
      obtain ⟨_, p2, _⟩ := placed_all h1.placed t ht
      refine ⟨w1, w2, w3, by simp only [List.length_cons]; omega, ?_⟩
      exact noHash h1 t ht
    · obtain ⟨w1, w2, w3, w4, w5⟩ := ih t ht
      exact ⟨w1, w2, w3, by simp only [List.length_cons]; omega, w5⟩
where
  noHash {h L T} (h1 : OnLine ops h L T) : ∀ t ∈ T, ¬ (t.text = "#" ∧ t.span.start.col = 1) := by
    intro t ht ⟨e1, e2⟩
    obtain ⟨a, ts, rfl, _, h4⟩ := h1.head
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h4 e1
    · have := h1.placed
      have h5 := (placed_all this.2.2.2.2.2.2 t ht).2.2
      have := this.2.2.2.2.1
      have := h1.placed.2.2.1
      omega

/-! ## `markPara`: 行が続いていれば、空行の印は付かない -/

def Near : Nat → List Token → Prop
  | _, [] => True
  | p, t :: ts => t.para = false ∧ t.span.start.line ≤ p + 1 ∧ Near t.span.stop.line ts

theorem near_line {L : Nat} {Y : List Token} (hY : Near L Y) : ∀ {T : List Token} {p : Nat}, T ≠ [] → L ≤ p + 1 →
    (∀ t ∈ T, t.para = false ∧ t.span.start.line = L ∧ t.span.stop.line = L) → Near p (T ++ Y)
  | [], _, h, _, _ => absurd rfl h
  | [t], p, _, hp, h => by
    obtain ⟨h1, h2, h3⟩ := h t (by simp)
    exact ⟨h1, by omega, by rw [h3]; exact hY⟩
  | t :: t2 :: T, p, _, hp, h => by
    obtain ⟨h1, h2, h3⟩ := h t (by simp)
    exact ⟨h1, by omega, near_line hY (by simp) (by omega) (fun x hx => h x (by simp [hx]))⟩

theorem Prems.near {L hs A} (h : Prems ops L hs A) {Y : List Token} : ∀ {p}, L ≤ p + 1 →
    (∀ p, L + hs.length ≤ p + 1 → Near p Y) → Near p (A ++ Y) := by
  induction h with
  | nil => intro p hp hY; exact hY p (by simpa using hp)
  | @cons L h T hs A h1 _ _ ih =>
    intro p hp hY
    rw [List.append_assoc]
    refine near_line (L := L) (ih (Nat.le_refl _) (fun q hq => hY q (by simp only [List.length_cons]; omega))) ?_ hp ?_
    · obtain ⟨t, ts, rfl, _⟩ := h1.head; simp
    · intro t ht
      have := placed_all h1.placed t ht
      exact ⟨(h1.words t ht).2.2.1, this.1, this.2.1⟩

theorem markPara_near : ∀ (T : List Token) (blank : List Nat) (acc : List Token) (p : Nat),
    (∀ a, acc.head? = some a → a.span.stop.line = p) → Near p T → markPara blank acc T = acc.reverse ++ T
  | [], _, _, _, _, _ => by simp [markPara]
  | t :: T, blank, acc, p, ha, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hpara : (acc.head?.any fun prev =>
        (blank.takeWhile (· < t.span.start.line)).any (prev.span.stop.line < ·)) = false := by
      rw [← Bool.not_eq_true]
      intro h
      obtain ⟨a, e, h⟩ := (Option.any_eq_true _ _).1 h
      obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
      have h4 := ha a e
      have h5 := List.all_eq_true.1 (List.all_takeWhile (p := (· < t.span.start.line)) (l := blank)) b hb
      simp only [decide_eq_true_eq] at h h5
      omega
    unfold markPara
    dsimp only
    rw [hpara]
    have ht : { t with para := false } = t := by rw [← h1]
    rw [ht, markPara_near T _ (t :: acc) t.span.stop.line (by intro a e; cases e; rfl) h3]
    simp

theorem markPara_id {T : List Token} {blank : List Nat} (h : Near 0 T) : markPara blank [] T = T := by
  rw [markPara_near T blank [] 0 (by intro a e; cases e) h]; rfl

/-! ## `markRuled`: 前提の先頭に、横線のある塊の印が付く -/

theorem markRuled_cons (t : Token) (T : List Token) :
    ∃ b, markRuled (t :: T) = { t with ruled := b } :: markRuled T ∧
      (∀ n N, markRuled T = n :: N → n.text ≠ ";;" → ¬ (n.text = "#" ∧ n.span.start.col = 1) → n.para = false →
        (n.ruled = true ∨ n.text = "---" ∧ t.span.stop.line < n.span.start.line) → b = true) := by
  unfold markRuled
  rw [List.reverse_cons, List.foldl_append]
  refine ⟨_, rfl, ?_⟩
  intro n N e h1 h2 h3 h4
  rw [e]
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · have : (n.text == "#" && n.span.start.col == 1) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact h2
    rw [this, h3]; simp [h1]
  · rcases h4 with h4 | ⟨h4, h5⟩
    · simp [h4]
    · simp [h4, h5]

theorem markRuled_unr : ∀ T : List Token, (markRuled T).map unr = T.map unr
  | [] => rfl
  | t :: T => by
    obtain ⟨b, e, _⟩ := markRuled_cons t T
    rw [e, List.map_cons, List.map_cons, markRuled_unr T]; rfl

theorem markRuled_head {bar : Token} {Y : List Token} (hb : bar.text = "---") (hp : bar.para = false) :
    ∀ (A : List Token) (a : Token), (∀ t ∈ a :: A, t.text ≠ ";;" ∧ t.para = false ∧
      t.span.stop.line < bar.span.start.line ∧ ¬ (t.text = "#" ∧ t.span.start.col = 1)) →
    ∃ a' A', markRuled (a :: A ++ bar :: Y) = a' :: A' ∧ a'.ruled = true
  | [], a, h => by
    obtain ⟨b, e, _⟩ := markRuled_cons bar Y
    obtain ⟨b', e', hb'⟩ := markRuled_cons a (bar :: Y)
    refine ⟨_, _, e', hb' _ _ e ?_ ?_ hp (.inr ⟨hb, (h a (by simp)).2.2.1⟩)⟩
    · show bar.text ≠ ";;"; rw [hb]; decide
    · show ¬ (bar.text = "#" ∧ _); rw [hb]; rintro ⟨h, _⟩; exact absurd h (by decide)
  | a2 :: A, a, h => by
    obtain ⟨a', A', e, hr⟩ := markRuled_head hb hp A a2 (fun t ht => h t (by simp at ht ⊢; exact .inr ht))
    obtain ⟨b, e1, _⟩ := markRuled_cons a2 (A ++ bar :: Y)
    obtain ⟨b', e', hb'⟩ := markRuled_cons a (a2 :: A ++ bar :: Y)
    obtain ⟨h1, h2, _, h4⟩ := h a2 (by simp)
    refine ⟨_, _, e', hb' _ _ e1 h1 h4 h2 (.inl ?_)⟩
    rw [List.cons_append, e1] at e
    cases e; exact hr

/-! ## 項目の切り出しと、横線 -/

def NoCut (t : Token) : Prop := t.text ≠ ";;" ∧ t.para = false ∧ ¬ (t.text = "#" ∧ t.span.start.col = 1)

theorem splitItem_all : ∀ (T : List Token) (d : Nat) (acc : List Token), (∀ t ∈ T, NoCut t) →
    splitItem true d acc T = (acc.reverse ++ T, [])
  | [], _, _, _ => by simp [splitItem]
  | t :: T, d, acc, h => by
    obtain ⟨h1, h2, h3⟩ := h t (by simp)
    unfold splitItem
    rw [ite_eq_right (by simpa using h1), ite_eq_right, splitItem_all T _ _ (fun x hx => h x (by simp [hx]))]
    · simp
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, h2]
      rintro ⟨⟨_, h4⟩, _, h5⟩
      simp at h5
      exact h3 ⟨h5, h4⟩

theorem splitRule_skip : ∀ (X Y : List Token) (d : Nat) (acc : List Token), (∀ t ∈ X, t.text ≠ "---") →
    splitRule d acc (X ++ Y) = splitRule (depths d X) (X.reverse ++ acc) Y
  | [], _, _, _, _ => rfl
  | t :: X, Y, d, acc, h => by
    have h1 := h t (by simp)
    rw [List.cons_append]
    conv => lhs; unfold splitRule
    rw [ite_eq_right (by simp [h1]), splitRule_skip X Y _ _ (fun x hx => h x (by simp [hx]))]
    simp [depths]

/-! ## 前提を並べて読む -/

/-- `expr` は、先頭の語が離れているかを見ない。 -/
theorem expr_detached (f m : Nat) (t : Token) (b : Bool) (T : List Token) (eof : Pos) :
    expr ops f m ⟨{ t with detached := b } :: T, eof⟩ = expr ops f m ⟨t :: T, eof⟩ := by
  cases f with
  | zero => unfold expr; rfl
  | succ f => unfold expr; rfl

theorem detach_line {L : Nat} {Y : List Token} : ∀ (T : List Token) (d : Nat) (p : Token),
    p.span.stop.line = L → Placed L p.span.stop.col true T → (∀ t ∈ T, t.detached = false) →
    ∃ q, q.span.stop.line = L ∧ detach d (some p) (T ++ Y) = T ++ detach (depths d T) (some q) Y
  | [], d, p, hp, _, _ => ⟨p, hp, rfl⟩
  | t :: T, d, p, hp, ⟨h1, h2, h3, h4, h5, _, h7⟩, hd => by
    obtain ⟨q, hq, e⟩ := detach_line (Y := Y) T (depthAfter d t.text) t h2 h7 (fun x hx => hd x (by simp [hx]))
    refine ⟨q, hq, ?_⟩
    rw [List.cons_append]
    conv => lhs; unfold detach
    rw [e]
    have : (d == 0 && (some p).any fun p =>
        p.span.stop.line < t.span.start.line || t.span.start.col ≥ p.span.stop.col + 3) = false := by
      rw [Bool.and_eq_false_iff]; right
      simp only [Option.any_some, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    dsimp only
    rw [this]
    have ht : { t with detached := false } = t := by rw [← hd t (by simp)]
    rw [ht]; rfl

def Before (L : Nat) (prev : Option Token) : Prop := ∀ p, prev = some p → p.span.stop.line < L

theorem detach_first {L : Nat} {h : Hedge Unit} {T Y : List Token} (hl : OnLine ops h L T) (hd : depths 0 T = 0)
    {prev : Option Token} (hp : Before L prev) :
    ∃ t ts q, T = t :: ts ∧ q.span.stop.line = L ∧
      detach 0 prev (T ++ Y) = { t with detached := prev.isSome } :: ts ++ detach 0 (some q) Y := by
  obtain ⟨t, ts, rfl, _, _⟩ := hl.head
  obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hl.placed
  obtain ⟨q, hq, e⟩ := detach_line (Y := Y) ts (depthAfter 0 t.text) t h2 h7
    (fun x hx => (hl.words x (by simp [hx])).2.2.2)
  refine ⟨t, ts, q, rfl, hq, ?_⟩
  rw [List.cons_append]
  conv => lhs; unfold detach
  rw [e]
  have hd' : depths (depthAfter 0 t.text) ts = 0 := hd
  rw [hd']
  cases prev with
  | none => simp
  | some p =>
    have := hp p rfl
    simp [h1, this]

theorem detach_next {L : Nat} {hs : List (Hedge Unit)} {A : List Token} (h : Prems ops L hs A) {q : Token}
    (hq : q.span.stop.line < L) : Next ops none (detach 0 (some q) A) := by
  cases h with
  | nil => unfold detach; trivial
  | cons h1 h2 _ =>
    obtain ⟨t, ts, q', rfl, _, e⟩ := detach_first (Y := _) h1 h2 (prev := some q) (by intro p hp; cases hp; exact hq)
    rw [e, List.cons_append]
    obtain ⟨t', ts', e', hi, _⟩ := h1.head
    cases e'
    refine next_detached (t := { t with detached := true }) rfl ?_ hi none
    cases hg : t.glued with
    | false => rfl
    | true => have := h1.placed.2.2.2.2.2.1 hg; cases this

/-- 式 1 つは、ちょうどその行を読む。 -/
theorem OnLine.expr {h : Hedge Unit} {L : Nat} {T R : List Token} (hl : OnLine ops h L T) (hn : Next ops none R)
    (eof : Pos) {f : Nat} (hf : 2 * T.length + 2 ≤ f) :
    ∃ t, expr ops f 0 ⟨T ++ R, eof⟩ = .ok (t, ⟨R, eof⟩) ∧ t.erase = h := by
  obtain ⟨ps, h1, h2⟩ := hl.reads
  exact h2.done h1 (Nat.le_refl _) eof hn hn (below_none _) hf

theorem premises_ok (eof : Pos) {L : Nat} {hs : List (Hedge Unit)} {A : List Token} (h : Prems ops L hs A) :
    ∀ {prev : Option Token} {n : Nat}, Before L prev → A.length ≤ n →
    ∃ ts, premises ops eof n (detach 0 prev A) = .ok ts ∧ ts.map Hedge.erase = hs := by
  induction h with
  | nil => intro prev n _ _; exact ⟨[], by unfold detach premises; rfl, rfl⟩
  | @cons L h T hs A h1 h2 h3 ih =>
    intro prev n hp hn
    obtain ⟨t, ts, q, rfl, hq, e⟩ := detach_first (Y := A) h1 h2 hp
    rw [e]
    have hq' : q.span.stop.line < L + 1 := by omega
    have hx := detach_next h3 hq'
    simp only [List.cons_append, List.length_cons, List.length_append] at hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨us, e2, h5⟩ := ih (prev := some q) (n := n) (by intro p hp; cases hp; exact hq') (by omega)
    obtain ⟨u, e1, h4⟩ := h1.expr hx eof
      (f := fuelFor ({ t with detached := prev.isSome } :: ts ++ detach 0 (some q) A))
      (by unfold fuelFor; simp only [List.cons_append, List.length_cons, List.length_append]; omega)
    refine ⟨u :: us, ?_, by rw [List.map_cons, h4, h5]⟩
    simp only [List.cons_append] at e1 ⊢
    unfold premises
    rw [expr_detached, e1]
    show (do let r ← premises ops eof n _; Except.ok (u :: r)) = _
    rw [e2]; rfl

/-! ## 規則の名前 -/

theorem span_eq (p : Token → Bool) (l : List Token) : l.span p = (l.takeWhile p, l.dropWhile p) := by
  have loop : ∀ (l acc : List Token), List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p) := by
    intro l
    induction l with
    | nil => intro acc; simp [List.span.loop]
    | cons a l ih =>
      intro acc
      unfold List.span.loop
      cases h : p a with
      | true => simp [ih, h]
      | false => simp [h]
  exact loop l []

theorem span_split {p : Token → Bool} : ∀ {N C : List Token}, (∀ t ∈ N, p t = true) →
    (∀ t, C.head? = some t → p t = false) → (N ++ C).span p = (N, C) := by
  intro N C h1 h2
  rw [span_eq, List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]
  cases C with
  | nil => simp
  | cons c C => have := h2 c rfl; simp [this]

theorem takePattern_glued : ∀ (T : List Token) (acc : String), (∀ t ∈ T, t.glued = true) →
    takePattern T acc = (T.foldl (fun a t => a ++ t.text) acc, [])
  | [], _, _ => rfl
  | t :: T, acc, h => by
    unfold takePattern
    rw [ite_eq_left (by simp [h t (by simp)]), takePattern_glued T _ (fun x hx => h x (by simp [hx]))]
    rfl

theorem takePattern_name {N : List Token} (hg : N.tail.all (·.glued) = true) :
    takePattern N "" = (String.join (N.map (·.text)), []) := by
  cases N with
  | nil => rfl
  | cons t T =>
    unfold takePattern
    rw [ite_eq_left (by simp), takePattern_glued T _ (by simpa using hg)]
    unfold String.join
    rw [List.foldl_map]; rfl

theorem ruleName_ok {eof : Pos} {bar : Token} {N C : List Token} {name : String}
    (hN : ∀ t ∈ N, t.span.start.line = bar.span.start.line ∧ t.text ≠ "(")
    (hC : ∀ t, C.head? = some t → t.span.start.line ≠ bar.span.start.line)
    (he : N.isEmpty = name.isEmpty) (hj : String.join (N.map (·.text)) = name)
    (hg : N.tail.all (·.glued) = true) (hb : name.toList.any "()[]{},".toList.contains = false) :
    ruleName eof bar (N ++ C) = .ok (name, C) := by
  unfold ruleName
  rw [span_split (N := N) (C := C) (by intro t ht; simpa using (hN t ht).1) (by intro t ht; simpa using hC t ht)]
  cases N with
  | nil =>
    have : name = "" := String.isEmpty_iff.1 he.symm
    rw [this]; rfl
  | cons t T =>
    have h1 := (hN t (by simp)).2
    have hc : (t.text == "(" && T.getLast?.any (·.text == ")")) = false := by simp [h1]
    have he' : name.isEmpty = false := by rw [← he]; rfl
    dsimp only
    rw [hc]
    simp only [Bool.false_eq_true, ite_false, takePattern_name hg, hj, he', hb]
    rfl

/-! ## 先頭の `(名前)` -/

theorem takePattern_unr : ∀ (T : List Token) (acc : String),
    takePattern (T.map unr) acc = ((takePattern T acc).1, (takePattern T acc).2.map unr)
  | [], _ => rfl
  | t :: T, acc => by
    rw [List.map_cons]
    unfold takePattern
    by_cases h : (acc.isEmpty || t.glued) = true
    · rw [ite_eq_left h, ite_eq_left (show (acc.isEmpty || (unr t).glued) = true from h)]
      exact takePattern_unr T _
    · rw [ite_eq_right h, ite_eq_right (show ¬ (acc.isEmpty || (unr t).glued) = true from h)]; rfl

theorem leadingName_unr (T : List Token) : (leadingName ops (T.map unr)).isSome = (leadingName ops T).isSome := by
  cases T with
  | nil => rfl
  | cons a T =>
    rw [List.map_cons]
    unfold leadingName
    dsimp only
    have ha : (unr a).text = a.text := rfl
    rw [ha]
    split
    · rfl
    have hc : ((fun t : Token => t.text != ")") ∘ unr) = fun t => t.text != ")" := rfl
    rw [span_eq, span_eq, List.takeWhile_map,
      List.dropWhile_map, hc]
    dsimp only
    cases T.dropWhile (fun t => t.text != ")") with
    | nil => rfl
    | cons c X =>
      cases X with
      | nil => rfl
      | cons n X =>
        rw [takePattern_unr]
        simp only [List.map_cons]
        have : ((takePattern (T.takeWhile fun t => t.text != ")") "").2.map unr).isEmpty =
            (takePattern (T.takeWhile fun t => t.text != ")") "").2.isEmpty := by
          cases (takePattern (T.takeWhile fun t => t.text != ")") "").2 <;> rfl
        rw [this]
        split <;> rfl

/-! ## 1 行の表示 -/

theorem not_newline {w : String} (h : oneWord w = true) : '\n' ∉ w.toList := by
  have hn : classify '\n' = 0 ∧ isSolo '\n' = false := by
    constructor
    · chars
    · chars
  intro hm
  unfold oneWord at h
  split at h
  · rename_i e; rw [e] at hm; cases hm
  · rename_i c e
    rw [e, List.mem_singleton] at hm
    subst hm; simp [hn] at h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · have := List.all_eq_true.1 h _ hm
      simp [hn] at this
    · have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 _ hm
      simp [hn] at this

theorem render_flat : ∀ {ps : List Piece} {o : Bool}, Good o ps → '\n' ∉ (render ps).toList
  | [], _, _ => by simp [render]
  | p :: ps, _, h => by
    rw [render_cons, String.toList_append, List.mem_append]
    rintro (h1 | h1)
    · split at h1
      · exact not_newline h.1 h1
      · rw [String.toList_append, List.mem_append] at h1
        rcases h1 with h1 | h1
        · simp at h1
        · exact not_newline h.1 h1
    · exact render_flat h.2.2 h1

theorem good_words : ∀ {ps : List Piece} {T : List Token} {o : Bool}, Good o ps → Fits T ps →
    ∀ t ∈ T, t.text ≠ ";;" ∧ t.text ≠ "---"
  | _, [], _, _, _ => by simp
  | [], _ :: _, _, _, h => h.elim
  | p :: ps, t :: T, o, hg, h => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have hw := hg.1
      rw [← h.1] at hw
      constructor <;> intro e <;> rw [e] at hw
      · exact absurd hw (by simp [oneWord, isSolo, classify, isWordChar, isSymbolChar, String.contains_char_eq])
      · exact absurd hw (by simp [oneWord, isSolo, classify, isWordChar, isSymbolChar, String.contains_char_eq, noComment])
    · exact good_words hg.2.2 h.2.2.2 x hx

theorem render_append : ∀ a b : List Piece, render (a ++ b) = render a ++ render b
  | [], b => by simp [render]
  | p :: a, b => by rw [List.cons_append, render_cons, render_cons, render_append a b, String.append_assoc]

/-- `printLine` が書いた 1 行。 -/
theorem printLine_ok (ht : Table ops) {h : Hedge Unit} {s : String} (hp : printLine ops h = .ok s) :
    ∃ T, LineOf s T ∧ OnLine ops h 1 T := by
  unfold printLine at hp
  obtain ⟨s0, h1, hp⟩ := bind_ok hp
  obtain ⟨ps, h2, h3⟩ := bind_ok h1
  cases h3
  obtain ⟨good, reads⟩ := pieces_ok ht h 0 none ps (Nat.zero_le _) h2
  obtain ⟨T, hlex, hfit, hplace⟩ := lex_render good
  have done : ∀ {ps : List Piece}, Good true ps → Reads ops h 0 none ps →
      (∀ T t ts, Fits T ps → T = t :: ts → ops.infixOf t.text = none) →
      ∃ T, LineOf (render ps) T ∧ OnLine ops h 1 T := by
    intro ps g r hi
    obtain ⟨T, hlex, hfit, hplace⟩ := lex_render g
    refine ⟨T, ⟨render_flat g, hlex, fun t ht => (placed_all hplace t ht).2.1⟩, ⟨ps, hfit, r⟩, hplace, ?_, ?_⟩
    · obtain ⟨t, ts, e, _, h4⟩ := r.head ht hfit
      exact ⟨t, ts, e, hi T t ts hfit e, h4⟩
    · intro t ht
      obtain ⟨w1, w2⟩ := good_words g hfit t ht
      obtain ⟨w3, w4, _⟩ := Spec.lex_plain hlex t ht
      exact ⟨w1, w2, w4, w3⟩
  obtain ⟨t, ts, e, _⟩ := reads.head ht hfit
  rw [hlex, e] at hp
  cases hp
  cases hi : ops.infixOf t.text with
  | none =>
    refine done good reads ?_
    intro T' t' ts' hf' e'
    cases ps with
    | nil => rw [e] at hfit; exact hfit.elim
    | cons p ps =>
      rw [e] at hfit; rw [e'] at hf'
      rw [hf'.1, ← hfit.1]; exact hi
  | some o =>
    have : parens (some o).isSome (render ps) = render (wrap true ps) := by
      unfold wrap parens
      rw [← String.toList_inj]
      simp [render_append, render_cons, toString]
      simp [render]
    rw [this]
    refine done (good_wrap good) (reads_paren ht reads (Nat.zero_le _) none) ?_
    intro T' t' ts' hf' e'
    rw [e'] at hf'
    rw [hf'.1]
    exact infixOf_bad ht (by decide)

theorem balanced_ok {s : String} {T : List Token} (h : lex s = .ok T) (hb : balanced s = true) :
    depths 0 T = 0 := by
  unfold balanced at hb
  rw [h] at hb
  simpa [depths] using hb

theorem premises_lines (ht : Table ops) : ∀ {cs : List (Hedge Unit)} {ps : List String},
    cs.mapM (printPremise ops) = .ok ps →
    ∃ xs : List (String × List Token), xs.map (·.1) = ps ∧ xs.length = cs.length ∧
      (∀ x ∈ xs, LineOf x.1 x.2) ∧ ∀ d, Prems ops (1 + d) cs (stack d (xs.map (·.2)))
  | [], ps, h => by
    rw [List.mapM_nil] at h; cases h
    exact ⟨[], rfl, rfl, by simp, fun _ => .nil⟩
  | c :: cs, ps, h => by
    rw [List.mapM_cons] at h
    obtain ⟨s, h1, h⟩ := bind_ok h
    obtain ⟨ss, h2, h⟩ := bind_ok h
    cases h
    unfold printPremise at h1
    obtain ⟨s', h3, h1⟩ := bind_ok h1
    rcases ite_cases h1 with ⟨_, h1⟩ | ⟨hb, h1⟩
    · cases h1
    cases h1
    obtain ⟨T, h4, h5⟩ := printLine_ok ht h3
    obtain ⟨xs, e1, e2, h6, h7⟩ := premises_lines ht h2
    refine ⟨(s, T) :: xs, by simp [e1], by simp [e2], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h4
      · exact h6 x hx
    · intro d
      refine .cons (h5.down d) ?_ (h7 (d + 1))
      have h8 := balanced_ok h4.lex (by simpa using hb)
      unfold depths at h8 ⊢
      rw [List.foldl_map]; exact h8

theorem stack_append : ∀ (Xs Ys : List (List Token)) (d : Nat),
    stack d (Xs ++ Ys) = stack d Xs ++ stack (d + Xs.length) Ys
  | [], Ys, d => by simp [stack]
  | X :: Xs, Ys, d => by
    simp only [List.cons_append, stack, List.length_cons, stack_append Xs Ys (d + 1), List.append_assoc]
    rw [show d + 1 + Xs.length = d + (Xs.length + 1) by omega]

/-! ## 横線の行 -/

/-- 行 `L` の横線 `bar` と、その後ろの名前 `N`。 -/
structure BarLine (name : String) (L : Nat) (bar : Token) (N : List Token) : Prop where
  text : bar.text = "---"
  line : ∀ t ∈ bar :: N, t.para = false ∧ t.span.start.line = L ∧ t.span.stop.line = L
  words : ∀ t ∈ N, t.text ≠ "(" ∧ t.text ≠ ";;" ∧ t.span.start.col ≠ 1
  empty : N.isEmpty = name.isEmpty
  join : String.join (N.map (·.text)) = name
  glued : N.tail.all (·.glued) = true
  bracket : name.toList.any "()[]{},".toList.contains = false

theorem barLine_ok {name : String} (h : printableBar name = true) :
    ∃ bar N, LineOf (barLine name) (bar :: N) ∧ BarLine name 1 bar N := by
  unfold printableBar at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i bar N e
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h3
    obtain ⟨⟨⟨⟨⟨⟨h4, h5⟩, h5'⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h3
    refine ⟨bar, N, ⟨by simpa using h1, e, ?_⟩, h4, ?_, fun t ht => ?_, h6, h7, ?_, by simpa using h2⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact h5'
      · exact (h9 t ht).1.2
    · intro t ht
      refine ⟨(Spec.lex_plain e t ht).2.1, ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨h5, h5'⟩
      · exact ⟨(h9 t ht).1.1.2, (h9 t ht).1.2⟩
    · exact ⟨(h9 t ht).1.1.1.1, (h9 t ht).1.1.1.2, (h9 t ht).2⟩
    · rw [List.all_eq_true]; exact h8
  · cases h3

theorem BarLine.down {name bar N} (d : Nat) (h : BarLine name 1 bar N) :
    BarLine name (1 + d) (bar.down d) (N.map (Token.down d)) := by
  refine ⟨h.text, ?_, ?_, by rw [← h.empty]; cases N <;> rfl, ?_, ?_, h.bracket⟩
  · intro t ht
    rw [← List.map_cons] at ht
    obtain ⟨t', h1, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h2, h3, h4⟩ := h.line t' h1
    exact ⟨h2, congrArg (· + d) h3, congrArg (· + d) h4⟩
  · intro t ht
    obtain ⟨t', h1, rfl⟩ := List.mem_map.1 ht
    exact h.words t' h1
  · rw [List.map_map]; exact h.join
  · rw [← List.map_tail, List.all_map]; exact h.glued

theorem BarLine.unr {name L bar N bar' N'} (h : BarLine name L bar N)
    (e : (bar :: N).map unr = (bar' :: N').map unr) : BarLine name L bar' N' := by
  have e2 := e
  rw [List.map_cons, List.map_cons, List.cons.injEq] at e2
  obtain ⟨e1, e2⟩ := e2
  have ht : N.map (·.text) = N'.map (·.text) := by
    have := congrArg (List.map Token.text) e2
    rw [List.map_map, List.map_map] at this; exact this
  have hg : N.map (·.glued) = N'.map (·.glued) := by
    have := congrArg (List.map Token.glued) e2
    rw [List.map_map, List.map_map] at this; exact this
  refine ⟨(unr_eq e1).1 ▸ h.text, all_unr (fun _ => Iff.rfl) e h.line, all_unr (fun _ => Iff.rfl) e2 h.words,
    ?_, ht ▸ h.join, ?_, h.bracket⟩
  · rw [← h.empty]; cases N <;> cases N' <;> first | rfl | simp at e2
  · have : ∀ N : List Token, N.tail.all (·.glued) = (N.map (·.glued)).tail.all id := by
      intro N; rw [← List.map_tail, List.all_map]; rfl
    rw [this, ← hg, ← this]; exact h.glued

end Mixfix
