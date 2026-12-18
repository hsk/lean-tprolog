import Proofs.RuleRead

/-!
# 項目の区切りの仕様と、実装（`markPara`、`markRuled`、`nextItem`）

実装は、語に 2 つの印を付けてから切る。`para` は直前に空行があること、`ruled` は塊の残りに
行の先頭の横線があること。仕様（`Items`、`Proofs/Spec.lean`）は印を使わず、位置と空行だけで書いてある。
-/
namespace Mixfix.Spec
open File

/-! ## 印を付けた列 -/

/-- `p` の次の `t` の前に空行がある（`Blank` を計算する）。 -/
def paraOf (B : List Nat) (p : Option Token) (t : Token) : Bool :=
  p.any fun p => B.any fun L => decide (p.span.stop.line < L) && decide (L < t.span.start.line)

theorem paraOf_iff {B : List Nat} {p t : Token} : paraOf B (some p) t = true ↔ Blank B p t := by
  unfold paraOf Blank
  simp

/-- 空行の印を付ける（仕様どおりの版）。 -/
def setPara (B : List Nat) : Option Token → List Token → List Token
  | _, [] => []
  | p, t :: ws => { t with para := paraOf B p t } :: setPara B (some t) ws

/-- `markRuled` が `t` に付ける印。`acc` は `t` より後ろの、印を付け終えた列。 -/
def ruledFlag (t : Token) (acc : List Token) : Bool :=
  match acc with
  | next :: _ =>
    !(next.text == ";;" || (next.text == "#" && next.span.start.col == 1) || next.para) &&
      ((next.text == "---" && t.span.stop.line < next.span.start.line) || next.ruled)
  | [] => false

theorem ruledFlag_cons (t next : Token) (rest : List Token) :
    ruledFlag t (next :: rest) =
      (!(next.text == ";;" || (next.text == "#" && next.span.start.col == 1) || next.para) &&
        ((next.text == "---" && t.span.stop.line < next.span.start.line) || next.ruled)) := rfl

theorem markRuled_step (t : Token) (T : List Token) :
    markRuled (t :: T) = { t with ruled := ruledFlag t (markRuled T) } :: markRuled T := by
  unfold markRuled
  rw [List.reverse_cons, List.foldl_append]
  rfl

/-- 両方の印を付けた列。 -/
def mark (B : List Nat) (p : Option Token) (ws : List Token) : List Token := markRuled (setPara B p ws)

theorem mark_nil (B : List Nat) (p : Option Token) : mark B p [] = [] := rfl

theorem mark_cons (B : List Nat) (p : Option Token) (t : Token) (ws : List Token) :
    mark B p (t :: ws) =
      { t with para := paraOf B p t, ruled := ruledFlag t (mark B (some t) ws) } :: mark B (some t) ws := by
  show markRuled ({ t with para := paraOf B p t } :: setPara B (some t) ws) = _
  rw [markRuled_step]
  rfl

theorem ruledFlag_iff (B : List Nat) : ∀ (t : Token) (ws : List Token),
    ruledFlag t (mark B (some t) ws) = true ↔ BarAhead B t ws
  | t, [] => by
    rw [mark_nil]
    constructor
    · intro h; cases h
    · intro h; cases h
  | t, n :: N => by
    rw [mark_cons, ruledFlag_cons]
    dsimp only
    have ih := ruledFlag_iff B n N
    have hc : ((n.text == ";;" || (n.text == "#" && n.span.start.col == 1) || paraOf B (some t) n) = true) ↔
        CutAt B t n := by
      unfold CutAt
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, paraOf_iff, or_assoc]
    constructor
    · intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hn : ¬ CutAt B t n := by
        rw [← hc]; simpa [Bool.or_eq_true] using h.1
      rcases h.2 with ⟨h1, h2⟩ | h2
      · exact .here hn h1 h2
      · exact .later hn (ih.1 h2)
    · intro h
      cases h with
      | here hn h1 h2 =>
        have : (n.text == ";;" || (n.text == "#" && n.span.start.col == 1) || paraOf B (some t) n) = false := by
          rw [← Bool.not_eq_true, hc]; exact hn
        rw [this]; simp [h1, h2]
      | later hn h2 =>
        have : (n.text == ";;" || (n.text == "#" && n.span.start.col == 1) || paraOf B (some t) n) = false := by
          rw [← Bool.not_eq_true, hc]; exact hn
        rw [this]; simp [ih.2 h2]

/-! ## 1 つの項目を取る -/

/-- 印を消す。 -/
def clean (t : Token) : Token := { t with para := false, ruled := false }

theorem take_sound (B : List Nat) (R : Prop) (r : Bool) (hr : r = true ↔ R) :
    ∀ (ws : List Token) (d : Nat) (p : Token) (acc : List Token) {I Rest : List Token}, acc ≠ [] →
    splitItem r d acc (mark B (some p) ws) = (I, Rest) →
    ∃ item rest, Take B R d p ws item rest ∧ I.map clean = acc.reverse.map clean ++ item.map clean ∧
      ∃ q, Rest = mark B q rest
  | [], d, p, acc, I, Rest, _, h => by
    rw [mark_nil] at h
    unfold splitItem at h
    cases h
    exact ⟨[], [], .eof, by simp, none, rfl⟩
  | t :: ws, d, p, acc, I, Rest, ha, h => by
    rw [mark_cons] at h
    unfold splitItem at h
    dsimp only at h
    by_cases h1 : t.text = ";;"
    · rw [ite_eq_left (by simp [h1])] at h
      cases h
      exact ⟨[], ws, .semi h1, by simp, some t, rfl⟩
    rw [ite_eq_right (by simp [h1])] at h
    have hae : acc.isEmpty = false := by cases acc <;> simp_all
    by_cases h2 : StartsItem B R d p t
    · obtain ⟨h3, h4, h5⟩ := h2
      have hc : (d == 0 && t.span.start.col == 1 &&
          (!acc.isEmpty && (!r || t.text == "#" || paraOf B (some p) t))) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, hae, Bool.not_false, Bool.true_and, Bool.or_eq_true,
          Bool.not_eq_true', h3, h4, true_and]
        rcases h5 with h5 | h5 | h5
        · left; left; cases e : r <;> simp_all
        · left; right; exact h5
        · right; exact paraOf_iff.2 h5
      rw [ite_eq_left hc] at h
      cases h
      refine ⟨[], t :: ws, .stop h1 ⟨h3, h4, h5⟩, by simp, some p, ?_⟩
      rw [mark_cons]
    · have hc : ¬ (d == 0 && t.span.start.col == 1 &&
          (!acc.isEmpty && (!r || t.text == "#" || paraOf B (some p) t))) = true := by
        intro hc
        apply h2
        simp only [Bool.and_eq_true, beq_iff_eq, hae, Bool.not_false, Bool.true_and, Bool.or_eq_true,
          Bool.not_eq_true'] at hc
        refine ⟨hc.1.1, hc.1.2, ?_⟩
        rcases hc.2 with (h5 | h5) | h5
        · left; intro hR; rw [← hr] at hR; rw [hR] at h5; cases h5
        · right; left; simpa using h5
        · right; right; exact paraOf_iff.1 h5
      rw [ite_eq_right hc] at h
      obtain ⟨item, rest, h3, h4, q, h5⟩ := take_sound B R r hr ws _ t _ (by simp) h
      refine ⟨t :: item, rest, .more h1 h2 h3, ?_, q, h5⟩
      rw [h4]
      simp [clean]

theorem take_unique {B : List Nat} {R : Prop} : ∀ {d : Nat} {p : Token} {ws i₁ r₁ i₂ r₂ : Words},
    Take B R d p ws i₁ r₁ → Take B R d p ws i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂
  | _, _, _, _, _, _, _, .eof, .eof => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .semi _, .semi _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .semi h, .stop h' _ => absurd h h'
  | _, _, _, _, _, _, _, .semi h, .more h' _ _ => absurd h h'
  | _, _, _, _, _, _, _, .stop h' _, .semi h => absurd h h'
  | _, _, _, _, _, _, _, .stop _ _, .stop _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .stop _ h, .more _ h' _ => absurd h h'
  | _, _, _, _, _, _, _, .more h' _ _, .semi h => absurd h h'
  | _, _, _, _, _, _, _, .more _ h' _, .stop _ h => absurd h h'
  | _, _, _, _, _, _, _, .more _ _ h₁, .more _ _ h₂ => by
    obtain ⟨e1, e2⟩ := take_unique h₁ h₂
    exact ⟨by rw [e1], e2⟩

theorem take_sub {B : List Nat} {R : Prop} : ∀ {d : Nat} {p : Token} {ws item rest : Words},
    Take B R d p ws item rest → (∀ x ∈ item, x ∈ ws) ∧ (∀ x ∈ rest, x ∈ ws) ∧ rest.length ≤ ws.length
  | _, _, _, _, _, .eof => ⟨by simp, by simp, by simp⟩
  | _, _, _, _, _, .semi _ => ⟨by simp, fun x hx => by simp [hx], by simp⟩
  | _, _, _, _, _, .stop _ _ => ⟨by simp, fun x hx => hx, by simp⟩
  | _, _, _, _, _, .more _ _ h => by
    obtain ⟨h1, h2, h3⟩ := take_sub h
    refine ⟨?_, fun x hx => List.mem_cons_of_mem _ (h2 x hx), by simp; omega⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem _ (h1 x hx)

/-! ## 項目の列 -/

/-- 実装と同じ順で、印を付けた列を項目に切る。空の項目（`;;` から始まる）があれば失敗。 -/
def cutAll : Nat → List Token → Option (List (List Token))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, t :: ts =>
    let r := nextItem (t :: ts)
    if r.1.isEmpty then none else (cutAll n r.2).map (r.1 :: ·)

theorem nextItem_sound {B : List Nat} {q : Option Token} {f : Token} {ws I Rest : List Token}
    (hf : f.text ≠ ";;") (h : nextItem (mark B q (f :: ws)) = (I, Rest)) :
    ∃ item rest, Take B (RuleBlock B f ws) (depthAfter 0 f.text) f ws item rest ∧
      I.map clean = clean f :: item.map clean ∧ ∃ q', Rest = mark B q' rest := by
  rw [mark_cons] at h
  unfold nextItem at h
  dsimp only at h
  unfold splitItem at h
  rw [ite_eq_right (by simp [hf]), ite_eq_right (by simp)] at h
  have hr : (f.text != "#" && (f.text == "---" || ruledFlag f (mark B (some f) ws))) = true ↔
      RuleBlock B f ws := by
    unfold RuleBlock
    rw [← ruledFlag_iff]
    simp
  obtain ⟨item, rest, h1, h2, h3⟩ := take_sound B _ _ hr ws _ f _ (by simp) h
  exact ⟨item, rest, h1, by rw [h2]; simp [clean], h3⟩

theorem nextItem_semi {B : List Nat} {q : Option Token} {f : Token} {ws : List Token}
    (hf : f.text = ";;") : (nextItem (mark B q (f :: ws))).1 = [] := by
  rw [mark_cons]
  unfold nextItem
  dsimp only
  unfold splitItem
  rw [ite_eq_left (by simp [hf])]
  rfl

theorem map_clean {ws : List Token} (h : ∀ t ∈ ws, clean t = t) : ws.map clean = ws := by
  conv => rhs; rw [← List.map_id ws]
  exact List.map_congr_left h

theorem items_sound (B : List Nat) : ∀ (n : Nat) (q : Option Token) (ws : List Token) (Is : List (List Token)),
    (∀ t ∈ ws, clean t = t) → cutAll n (mark B q ws) = some Is → Items B ws (Is.map (·.map clean))
  | n, q, [], Is, _, h => by
    rw [mark_nil] at h
    cases n <;> (unfold cutAll at h; cases h; exact .nil)
  | 0, q, f :: ws, Is, _, h => by
    rw [mark_cons] at h; unfold cutAll at h; cases h
  | n + 1, q, f :: ws, Is, hp, h => by
    have h0 := h
    rw [mark_cons] at h
    unfold cutAll at h
    rw [← mark_cons] at h
    dsimp only at h
    obtain ⟨⟨I, Rest⟩, e⟩ : ∃ r, nextItem (mark B q (f :: ws)) = r := ⟨_, rfl⟩
    rw [e] at h
    dsimp only at h
    rcases ite_cases h with ⟨_, h⟩ | ⟨hI, h⟩
    · cases h
    have hf : f.text ≠ ";;" := by
      intro hf
      have := nextItem_semi (B := B) (q := q) (ws := ws) hf
      rw [e] at this
      exact hI (by simpa using this)
    obtain ⟨Is', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨item, rest, ht, hc, q', rfl⟩ := nextItem_sound hf e
    obtain ⟨hs1, hs2, _⟩ := take_sub ht
    have ih := items_sound B n q' rest Is' (fun t ht => hp t (List.mem_cons_of_mem _ (hs2 t ht))) h1
    have hi : item.map clean = item := map_clean (fun t ht => hp t (List.mem_cons_of_mem _ (hs1 t ht)))
    have hf' : clean f = f := hp f (by simp)
    rw [List.map_cons, hc, hf', hi]
    exact .cons hf ht ih

theorem items_unique {B : List Nat} : ∀ {ws : Words} {I₁ I₂ : List Words},
    Items B ws I₁ → Items B ws I₂ → I₁ = I₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons _ h₁ r₁, .cons _ h₂ r₂ => by
    obtain ⟨e1, e2⟩ := take_unique h₁ h₂
    subst e1; subst e2
    rw [items_unique r₁ r₂]

theorem items_complete (B : List Nat) : ∀ {ws : Words} {items : List Words}, Items B ws items →
    ∀ (n : Nat) (q : Option Token), ws.length < n → ∃ Is, cutAll n (mark B q ws) = some Is
  | _, _, .nil, n, q, _ => by rw [mark_nil]; cases n <;> exact ⟨[], rfl⟩
  | _, _, .cons (f := f) (ws := ws) (rest := rest) hf ht hi, n, q, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨⟨I, Rest⟩, e⟩ : ∃ r, nextItem (mark B q (f :: ws)) = r := ⟨_, rfl⟩
    obtain ⟨item', rest', ht', hc, q', hR⟩ := nextItem_sound hf e
    obtain ⟨_, rfl⟩ := take_unique ht ht'
    obtain ⟨_, _, hl⟩ := take_sub ht
    obtain ⟨Is', h1⟩ := items_complete B hi m q' (by simp at hn; omega)
    refine ⟨I :: Is', ?_⟩
    have hI : I.isEmpty = false := by
      cases I with
      | nil => simp at hc
      | cons _ _ => rfl
    rw [mark_cons]
    unfold cutAll
    rw [← mark_cons]
    dsimp only
    rw [e]
    dsimp only
    rw [hI, hR, h1]
    rfl

/-- 印を付けて切った結果は、仕様の項目の列と同じ。逆に、仕様で分かれるなら、実装もそう切る。 -/
theorem items_iff (B : List Nat) {ws : Words} {items : List Words} (hp : ∀ t ∈ ws, clean t = t) :
    (∃ Is, cutAll (ws.length + 1) (mark B none ws) = some Is ∧ Is.map (·.map clean) = items) ↔
      Items B ws items := by
  constructor
  · rintro ⟨Is, h1, rfl⟩
    exact items_sound B _ _ _ _ hp h1
  · intro h
    obtain ⟨Is, h1⟩ := items_complete B h (ws.length + 1) none (by omega)
    exact ⟨Is, h1, items_unique (items_sound B _ _ _ _ hp h1) h⟩

/-! ## `markPara` -/

/-- 語が前から順に並んでいる。各語の終わりは始まりより前の行でなく、始まりの行は減らない。 -/
def Ordered : Option Token → List Token → Prop
  | _, [] => True
  | p, t :: ws => t.span.start.line ≤ t.span.stop.line ∧
      (∀ a, p = some a → a.span.start.line ≤ t.span.start.line) ∧ Ordered (some t) ws

theorem ordered_congr {p p' : Token} (h : p.span = p'.span) :
    ∀ T, Ordered (some p) T → Ordered (some p') T
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, fun a e => by cases e; rw [← h]; exact h2 p rfl, h3⟩

theorem mem_takeWhile_lt : ∀ {l : List Nat}, l.Pairwise (· < ·) → ∀ (c x : Nat),
    x ∈ l.takeWhile (fun L => decide (L < c)) ↔ x ∈ l ∧ x < c
  | [], _, _, _ => by simp
  | a :: l, h, c, x => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases ha : a < c
    · rw [List.takeWhile_cons_of_pos (by simpa using ha), List.mem_cons, List.mem_cons,
        mem_takeWhile_lt h2 c x]
      constructor
      · rintro (rfl | ⟨h3, h4⟩)
        · exact ⟨.inl rfl, ha⟩
        · exact ⟨.inr h3, h4⟩
      · rintro ⟨rfl | h3, h4⟩
        · exact .inl rfl
        · exact .inr ⟨h3, h4⟩
    · rw [List.takeWhile_cons_of_neg (by simpa using ha)]
      simp only [List.not_mem_nil, false_iff, not_and, List.mem_cons]
      rintro (rfl | h3) h4
      · exact ha h4
      · have := h1 x h3; omega

theorem mem_dropWhile_lt : ∀ {l : List Nat}, l.Pairwise (· < ·) → ∀ (c x : Nat),
    x ∈ l.dropWhile (fun L => decide (L < c)) ↔ x ∈ l ∧ c ≤ x
  | [], _, _, _ => by simp
  | a :: l, h, c, x => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases ha : a < c
    · rw [List.dropWhile_cons_of_pos (by simpa using ha), mem_dropWhile_lt h2 c x, List.mem_cons]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨.inr h3, h4⟩
      · rintro ⟨rfl | h3, h4⟩
        · omega
        · exact ⟨h3, h4⟩
    · rw [List.dropWhile_cons_of_neg (by simpa using ha)]
      constructor
      · intro h3
        refine ⟨h3, ?_⟩
        rcases List.mem_cons.1 h3 with rfl | h3
        · omega
        · have := h1 x h3; omega
      · exact fun h3 => h3.1

theorem drop_takeWhile {p : Nat → Bool} : ∀ l : List Nat, l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | a :: l => by
    cases h : p a with
    | true => rw [List.takeWhile_cons_of_pos h, List.dropWhile_cons_of_pos h]; exact drop_takeWhile l
    | false => rw [List.takeWhile_cons_of_neg (by simp [h]), List.dropWhile_cons_of_neg (by simp [h])]; rfl

theorem pairwise_dropWhile {p : Nat → Bool} {l : List Nat} (h : l.Pairwise (· < ·)) :
    (l.dropWhile p).Pairwise (· < ·) := by
  have e := List.takeWhile_append_dropWhile (p := p) (l := l)
  rw [← e] at h
  exact (List.pairwise_append.1 h).2.1

theorem setPara_cons (B : List Nat) (p : Option Token) (t : Token) (ws : List Token) :
    setPara B p (t :: ws) = { t with para := paraOf B p t } :: setPara B (some t) ws := rfl

theorem setPara_congr (B : List Nat) {p p' : Token} (h : p.span = p'.span) :
    ∀ T, setPara B (some p) T = setPara B (some p') T
  | [] => rfl
  | u :: T => by
    unfold setPara
    have : paraOf B (some p) u = paraOf B (some p') u := by unfold paraOf; simp [h]
    rw [this]

theorem markPara_eq (B : List Nat) : ∀ (T : List Token) (blank : List Nat) (acc : List Token),
    blank.Pairwise (· < ·) →
    (∀ L, L ∈ blank ↔ L ∈ B ∧ ∀ a, acc.head? = some a → a.span.start.line ≤ L) →
    (∀ a, acc.head? = some a → a.span.start.line ≤ a.span.stop.line) →
    Ordered acc.head? T → markPara blank acc T = acc.reverse ++ setPara B acc.head? T
  | [], _, _, _, _, _, _ => by simp [markPara, setPara]
  | t :: T, blank, acc, hs, hb, ha, ho => by
    obtain ⟨o1, o2, o3⟩ := ho
    unfold markPara
    dsimp only
    have hpara : (acc.head?.any fun prev =>
        (blank.takeWhile (fun L => decide (L < t.span.start.line))).any (prev.span.stop.line < ·)) =
        paraOf B acc.head? t := by
      unfold paraOf
      cases e : acc.head? with
      | none => rfl
      | some a =>
        simp only [Option.any_some]
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        have ha' := ha a e
        constructor
        · rintro ⟨L, h1, h2⟩
          obtain ⟨h3, h4⟩ := (mem_takeWhile_lt hs _ L).1 h1
          refine ⟨L, ((hb L).1 h3).1, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
          exact ⟨h2, h4⟩
        · rintro ⟨L, h1, h2⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          refine ⟨L, (mem_takeWhile_lt hs _ L).2 ⟨(hb L).2 ⟨h1, ?_⟩, h2.2⟩, by simpa using h2.1⟩
          intro a' e'
          rw [e] at e'; cases e'
          omega
    rw [hpara, drop_takeWhile]
    rw [markPara_eq B T _ _ (pairwise_dropWhile hs) ?_ ?_ ?_]
    · rw [setPara_cons, List.head?_cons, setPara_congr B (p := { t with para := paraOf B acc.head? t }) (p' := t) rfl]
      simp
    · intro L
      rw [mem_dropWhile_lt hs, hb]
      simp only [List.head?_cons, Option.some.injEq, forall_eq']
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, fun a e => ?_⟩, h3⟩
        have := o2 a e; omega
    · intro a e; cases e; exact o1
    · exact ordered_congr (p := t) (p' := { t with para := paraOf B acc.head? t }) rfl T o3

/-- `markPara` と `markRuled` は、仕様どおりの印を付ける。 -/
theorem marks_eq (B : List Nat) (hB : B.Pairwise (· < ·)) {T : List Token} (hT : Ordered none T) :
    markRuled (markPara B [] T) = mark B none T := by
  rw [markPara_eq B T B [] hB (by simp) (by simp) hT]
  rfl

/-- 実装の切り方（`markPara`、`markRuled` の後で `nextItem` を繰り返す）は、仕様 `Items` と同じ。
空行の行番号は小さい順で、語は前から順に並んでいて、まだ印がないこと。 -/
theorem split_iff (B : List Nat) (hB : B.Pairwise (· < ·)) {T : Words} {items : List Words}
    (hT : Ordered none T) (hp : ∀ t ∈ T, clean t = t) :
    (∃ Is, cutAll (T.length + 1) (markRuled (markPara B [] T)) = some Is ∧ Is.map (·.map clean) = items) ↔
      Items B T items := by
  rw [marks_eq B hB hT]
  exact items_iff B hp

/-- info: 'Mixfix.Spec.split_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split_iff

end Mixfix.Spec
