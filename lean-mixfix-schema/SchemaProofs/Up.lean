import SchemaProofs.Complete
import MixfixSchema.Up

/-!
# 下から集合を計算する検査器の正しさ

検証 `valid` を通った表 `P` なら、木 `t` について計算したビット列の `i` 番目が立つことと、
`i` 番目の形に `t` が当てはまること（`Matches`）は同値（`up_iff`）。翻訳 `compile` は
信じなくてよい。

名前の展開は、同じノードの中で `round` を繰り返して広げる。`Matches` の導出から名前の
展開の列を取り出し（`Chain`）、循環を切り取ると、長さは定義の数以下になる
（`Complete.lean` の `Chain.nodup`、`Chain.length_le`）。だから定義の数の回数で足りる。
-/
namespace Mixfix.Schema

/-! ## 形の比較 -/

theorem label_beq_eq (a b : Label) (h : (a == b) = true) : a = b := by
  simp only [BEq.beq] at h
  cases a <;> cases b <;> (unfold instBEqLabel.beq at h; simp at h; try rw [h])

instance : LawfulBEq Label where
  eq_of_beq h := label_beq_eq _ _ h
  rfl {a} := by cases a <;> (simp only [BEq.beq]; unfold instBEqLabel.beq; simp)

mutual
theorem hedge_beq_eq : ∀ a b : Pat, Hedge.beq a b = true → a = b
  | .node () l cs, .node () l' cs', h => by
    unfold Hedge.beq at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, hedge_beqList_eq cs cs' h.2]
theorem hedge_beqList_eq : ∀ as bs : List Pat, Hedge.beq.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold Hedge.beq.beqList at h
    rw [Bool.and_eq_true] at h
    rw [hedge_beq_eq a b h.1, hedge_beqList_eq as bs h.2]
  | [], _ :: _, h => by unfold Hedge.beq.beqList at h; cases h
  | _ :: _, [], h => by unfold Hedge.beq.beqList at h; cases h
end

mutual
theorem hedge_beq_refl : ∀ a : Pat, Hedge.beq a a = true
  | .node () l cs => by
    unfold Hedge.beq
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨rfl, hedge_beqList_refl cs⟩
theorem hedge_beqList_refl : ∀ as : List Pat, Hedge.beq.beqList as as = true
  | [] => by unfold Hedge.beq.beqList; rfl
  | a :: as => by
    unfold Hedge.beq.beqList
    rw [Bool.and_eq_true]
    exact ⟨hedge_beq_refl a, hedge_beqList_refl as⟩
end

instance : LawfulBEq Pat where
  eq_of_beq h := hedge_beq_eq _ _ h
  rfl := hedge_beq_refl _

/-! ## ビット列 -/

theorem bits_get (n : Nat) (f : Nat → Bool) (i : Nat) :
    (bits n f).getD i false = (decide (i < n) && f i) := by
  unfold bits
  by_cases h : i < n <;> simp [Array.getD, h]

/-! ## 検証から分かること -/

section
variable {g : Grammar} {start : String} {P : Prog}

theorem valid_at (hv : valid g start P = true) {i : Nat} (hi : i < P.size) : validAt g P i = true := by
  unfold valid at hv
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  exact hv.2 i hi

theorem valid_start (hv : valid g start P = true) :
    P.start < P.size ∧ P.pat P.start = .node () (.sym start) [] := by
  unfold valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.2, hv.1.2⟩

theorem at_name {i n alts} (h : validAt g P i = true) (hs : P.shape i = .name n alts) :
    ∃ as, P.pat i = .node () (.sym n) [] ∧ g.lookup n = some as ∧ alts.map P.pat = as ∧
      ∀ j ∈ alts, j < P.size := by
  unfold validAt at h
  rw [hs] at h
  generalize P.pat i = p at h ⊢
  obtain ⟨⟨⟩, l, ps⟩ := p
  cases l with
  | sym m =>
    cases ps with
    | nil =>
      dsimp only at h
      cases e : g.lookup n with
      | none => rw [e] at h; simp at h
      | some as =>
        rw [e] at h
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
        exact ⟨as, by rw [h.1.1], rfl, h.2, h.1.2⟩
    | cons => simp at h
  | mix => simp at h
  | rule => simp at h

theorem at_int {i} (h : validAt g P i = true) (hs : P.shape i = .int) :
    P.pat i = .node () (.sym "int") [] ∧ g.lookup "int" = none := by
  unfold validAt at h
  rw [hs] at h
  generalize P.pat i = p at h ⊢
  obtain ⟨⟨⟩, l, ps⟩ := p
  cases l with
  | sym m =>
    cases ps with
    | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      exact ⟨by rw [h.1], h.2⟩
    | cons => simp at h
  | mix => simp at h
  | rule => simp at h

theorem at_ident {i} (h : validAt g P i = true) (hs : P.shape i = .ident) :
    P.pat i = .node () (.sym "ident") [] ∧ g.lookup "ident" = none := by
  unfold validAt at h
  rw [hs] at h
  generalize P.pat i = p at h ⊢
  obtain ⟨⟨⟩, l, ps⟩ := p
  cases l with
  | sym m =>
    cases ps with
    | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      exact ⟨by rw [h.1], h.2⟩
    | cons => simp at h
  | mix => simp at h
  | rule => simp at h

/-- 子の形の列。`rest` があれば、最後に `many[..]` が付く。 -/
def kidPats (P : Prog) (kids : List Nat) : Option Nat → List Pat
  | none => kids.map P.pat
  | some q => kids.map P.pat ++ [.node () (.sym "many") [P.pat q]]

theorem at_node {i l kids rest} (h : validAt g P i = true) (hs : P.shape i = .node l kids rest) :
    P.pat i = .node () l (kidPats P kids rest) ∧ Plain g l (kidPats P kids rest) ∧
      (∀ k ∈ kids, k < P.size) ∧ (∀ q, rest = some q → q < P.size) ∧
      (rest = none → lastPlain P kids = true) := by
  unfold validAt at h
  rw [hs] at h
  generalize P.pat i = p at h ⊢
  obtain ⟨⟨⟩, l', ps⟩ := p
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hk⟩, hr⟩, hp⟩, hm⟩ := h
  subst hl
  have hps : kidPats P kids rest = ps := by
    cases rest with
    | none => simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1
    | some q => simp only [beq_iff_eq] at hm; exact hm
  subst hps
  refine ⟨rfl, ?_, hk, fun q e => by subst e; simpa using hr, fun e => ?_⟩
  · intro he n hn
    unfold plainB at hp
    rw [he, hn] at hp
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Option.isNone_iff_eq_none, bne_iff_ne] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · subst e; simp only [Bool.and_eq_true] at hm; exact hm.2

theorem kidPats_cons (k : Nat) (ks : List Nat) (rest : Option Nat) :
    kidPats P (k :: ks) rest = P.pat k :: kidPats P ks rest := by
  cases rest <;> rfl

theorem lastPlain_tail {k : Nat} {ks : List Nat} (h : lastPlain P (k :: ks) = true) :
    lastPlain P ks = true := by
  cases ks with
  | nil => rfl
  | cons k' ks => unfold lastPlain at h ⊢; rwa [List.getLast?_cons_cons] at h

/-- 子の列。子のビット列が正しければ、`kidsOk` は `MatchesList` と同じ。 -/
theorem kids_iff (f : Pat → Array Bool) :
    ∀ (kids : List Nat) (rest : Option Nat) (ts : List Pat),
    (∀ c ∈ ts, ∀ j < P.size, (f c).getD j false = true ↔ Matches g (P.pat j) c) →
    (∀ k ∈ kids, k < P.size) → (∀ q, rest = some q → q < P.size) →
    (rest = none → lastPlain P kids = true) →
    (kidsOk kids rest (ts.map f) = true ↔ MatchesList g (kidPats P kids rest) ts)
  | [], none, ts, _, _, _, _ => by
    simp only [kidsOk, List.isEmpty_iff, List.map_eq_nil_iff, kidPats, List.map_nil]
    constructor
    · intro e; subst e; exact .nil
    · intro h; cases h; rfl
  | [], some q, ts, ih, _, hr, _ => by
    simp only [kidsOk, kidPats, List.map_nil, List.nil_append, List.all_map, List.all_eq_true,
      Function.comp_apply]
    have hq := hr q rfl
    constructor
    · intro h; exact .many fun t ht => (ih t ht q hq).1 (h t ht)
    · intro h
      cases h with
      | many h => exact fun t ht => (ih t ht q hq).2 (h t ht)
      | cons hm _ _ => exact absurd (hm rfl) (by simp [asMany])
  | k :: ks, rest, ts, ih, hk, hr, hl => by
    rw [kidPats_cons]
    have hlast : rest = none → lastPlain P ks = true := fun e => lastPlain_tail (hl e)
    -- 最後の子は `many[..]` の形ではない
    have hmany : kidPats P ks rest = [] → asMany (P.pat k) = none := by
      intro e
      cases rest with
      | some q => simp [kidPats] at e
      | none =>
        simp only [kidPats, List.map_eq_nil_iff] at e
        subst e
        have := hl rfl
        unfold lastPlain at this
        simpa using this
    cases ts with
    | nil =>
      simp only [List.map_nil, kidsOk, Bool.false_eq_true, false_iff]
      intro h
      generalize hx : P.pat k = x at h hmany
      generalize hL : kidPats P ks rest = L at h hmany
      cases h with
      | many _ => exact absurd (hmany rfl) (by simp [asMany])
    | cons t ts =>
      simp only [List.map_cons, kidsOk, Bool.and_eq_true]
      have e1 := ih t List.mem_cons_self k (hk k List.mem_cons_self)
      have e2 := kids_iff f ks rest ts (fun c hc => ih c (List.mem_cons_of_mem _ hc))
        (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) hr hlast
      rw [e1, e2]
      constructor
      · rintro ⟨h1, h2⟩; exact .cons hmany h1 h2
      · intro h
        generalize hx : P.pat k = x at h hmany
        generalize hL : kidPats P ks rest = L at h hmany
        cases h with
        | many _ => exact absurd (hmany rfl) (by simp [asMany])
        | cons _ h1 h2 => exact ⟨h1, h2⟩

/-- 名前でない番号は、子のビット列だけで決まる。 -/
theorem direct_iff (f : Pat → Array Bool) {i : Nat} (hv : validAt g P i = true)
    (hs : ∀ n alts, P.shape i ≠ .name n alts) {l : Label} {ts : List Pat}
    (ih : ∀ c ∈ ts, ∀ j < P.size, (f c).getD j false = true ↔ Matches g (P.pat j) c) :
    direct P l (ts.map f) i = true ↔ Matches g (P.pat i) (.node () l ts) := by
  unfold direct
  cases e : P.shape i with
  | name n alts => exact absurd e (hs n alts)
  | int =>
    obtain ⟨hp, hn⟩ := at_int hv e
    rw [hp]
    constructor
    · intro h
      cases l with
      | sym s =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff] at h
        rw [h.1]; exact .int hn h.2
      | _ => simp at h
    · intro h
      generalize hq : (Hedge.node () (.sym "int") [] : Pat) = q at h
      cases h with
      | defined hn' => cases hq; rw [hn] at hn'; cases hn'
      | int _ hs' => cases hq; simpa using hs'
      | ident => simp at hq
      | same hp' _ => cases hq; exact absurd rfl (hp' rfl "int" rfl).2.1
  | ident =>
    obtain ⟨hp, hn⟩ := at_ident hv e
    rw [hp]
    constructor
    · intro h
      cases l with
      | sym s =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff] at h
        rw [h.1]; exact .ident hn h.2
      | _ => simp at h
    · intro h
      generalize hq : (Hedge.node () (.sym "ident") [] : Pat) = q at h
      cases h with
      | defined hn' => cases hq; rw [hn] at hn'; cases hn'
      | ident _ hs' => cases hq; simpa using hs'
      | int => simp at hq
      | same hp' _ => cases hq; exact absurd rfl (hp' rfl "ident" rfl).2.2
  | node l' kids rest =>
    obtain ⟨hp, hplain, hk, hr, hl⟩ := at_node hv e
    rw [hp, Bool.and_eq_true, beq_iff_eq, kids_iff f kids rest ts ih hk hr hl]
    constructor
    · rintro ⟨rfl, h⟩; exact .same hplain h
    · intro h
      generalize hK : kidPats P kids rest = K at h hplain
      cases h with
      | defined hn' => exact absurd hn' (by rw [(hplain rfl _ rfl).1]; simp)
      | int => exact absurd rfl (hplain rfl _ rfl).2.1
      | ident => exact absurd rfl (hplain rfl _ rfl).2.2
      | same _ h => exact ⟨rfl, h⟩

end

/-! ## 名前を広げる繰り返し -/

/-- `round` を `k` 回。 -/
def stage (P : Prog) (D : Array Bool) : Nat → Array Bool
  | 0 => D
  | k + 1 => round P D (stage P D k)

theorem stage_const {P : Prog} {D : Array Bool} {m : Nat} (h : stage P D (m + 1) = stage P D m) :
    ∀ j, stage P D (m + j) = stage P D m
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, stage, stage_const h j]
    exact h

/-- 途中で止めても、`k` 回繰り返したのと同じ。 -/
theorem spread_stage (P : Prog) (D : Array Bool) :
    ∀ k m, spread P D k (stage P D m) = stage P D (m + k)
  | 0, m => rfl
  | k + 1, m => by
    unfold spread
    dsimp only
    split
    · rename_i h
      have h : stage P D (m + 1) = stage P D m := by rw [stage]; simpa using h
      rw [stage_const h]
    · rw [show round P D (stage P D m) = stage P D (m + 1) from rfl, spread_stage P D k (m + 1)]
      congr 1; omega

theorem round_name {P : Prog} {D S : Array Bool} {i n alts} (h : P.shape i = .name n alts) :
    (round P D S).getD i false = (decide (i < P.size) && alts.any (S.getD · false)) := by
  unfold round
  rw [bits_get, h]

theorem round_other {P : Prog} {D S : Array Bool} {i} (h : ∀ n alts, P.shape i ≠ .name n alts) :
    (round P D S).getD i false = (decide (i < P.size) && D.getD i false) := by
  unfold round
  rw [bits_get]
  cases e : P.shape i with
  | name n alts => exact absurd e (h n alts)
  | _ => rfl

theorem up_node (g : Grammar) (P : Prog) (a : Unit) (l : Label) (ts : List Pat) :
    up g P (.node a l ts) =
      stage P (bits P.size (direct P l (ts.map (up g P)))) g.length := by
  rw [up]
  have : (ts.attach.map fun ⟨c, _⟩ => up g P c) = ts.map (up g P) := by
    simp
  simp only [this]
  exact spread_stage _ _ g.length 0 ▸ by simp

/-! ## 1 つのノード -/

theorem name_direct {P : Prog} {i n alts} (h : P.shape i = .name n alts) (l : Label)
    (cs : List (Array Bool)) : direct P l cs i = false := by
  unfold direct; rw [h]

section
variable {g : Grammar} {start : String} {P : Prog} (hv : valid g start P = true)
  {l : Label} {ts : List Pat} (f : Pat → Array Bool)
  (ih : ∀ c ∈ ts, ∀ j < P.size, (f c).getD j false = true ↔ Matches g (P.pat j) c)
include hv ih

theorem bits_sound {i : Nat} (h : (bits P.size (direct P l (ts.map f))).getD i false = true) :
    Matches g (P.pat i) (.node () l ts) := by
  rw [bits_get, Bool.and_eq_true, decide_eq_true_eq] at h
  cases e : P.shape i with
  | name n alts => rw [name_direct e] at h; cases h.2
  | _ =>
    exact (direct_iff f (valid_at hv h.1) (fun n alts e' => by rw [e] at e'; cases e') ih).1 h.2

theorem stage_sound : ∀ (k i : Nat),
    (stage P (bits P.size (direct P l (ts.map f))) k).getD i false = true →
      Matches g (P.pat i) (.node () l ts)
  | 0, i, h => bits_sound hv f ih h
  | k + 1, i, h => by
    unfold stage at h
    cases e : P.shape i with
    | name n alts =>
      rw [round_name e, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨hi, j, hj, hs⟩ := h
      obtain ⟨as, hp, hl, hm, hlt⟩ := at_name (valid_at hv hi) e
      rw [hp]
      exact .defined hl (hm ▸ List.mem_map_of_mem hj) (stage_sound k j hs)
    | _ =>
      rw [round_other (fun n alts e' => by rw [e] at e'; cases e'), Bool.and_eq_true] at h
      exact bits_sound hv f ih h.2

theorem stage_complete {p : Pat} {path : List String} (hc : Chain g (.node () l ts) p path) :
    ∀ i < P.size, P.pat i = p → ∀ k, path.length ≤ k →
      (stage P (bits P.size (direct P l (ts.map f))) k).getD i false = true := by
  induction hc with
  | base hm hnot =>
    intro i hi hp k _
    have hs : ∀ n alts, P.shape i ≠ .name n alts := by
      intro n alts e
      obtain ⟨as, hp', hl, _⟩ := at_name (valid_at hv hi) e
      rw [hnot n (hp ▸ hp')] at hl; cases hl
    have hd : (bits P.size (direct P l (ts.map f))).getD i false = true := by
      rw [bits_get, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hi, (direct_iff f (valid_at hv hi) hs ih).2 (hp ▸ hm)⟩
    cases k with
    | zero => exact hd
    | succ k => unfold stage; rw [round_other hs, hd]; simpa using hi
  | @step n as a path hn ha _ ih2 =>
    intro i hi hp k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hval := valid_at hv hi
    cases e : P.shape i with
    | name n' alts =>
      obtain ⟨as', hp', hl, hm, hlt⟩ := at_name hval e
      rw [hp] at hp'
      cases hp'
      rw [hn] at hl; cases hl
      obtain ⟨j, hj, hpj⟩ := List.mem_map.1 (hm ▸ ha)
      unfold stage
      rw [round_name e, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      exact ⟨hi, j, hj, ih2 j (hlt j hj) hpj k (by simp at hk; omega)⟩
    | int =>
      obtain ⟨hp', hl⟩ := at_int hval e
      rw [hp] at hp'; cases hp'; rw [hn] at hl; cases hl
    | ident =>
      obtain ⟨hp', hl⟩ := at_ident hval e
      rw [hp] at hp'; cases hp'; rw [hn] at hl; cases hl
    | node l' kids rest =>
      obtain ⟨hp', hplain, _⟩ := at_node hval e
      rw [hp] at hp'
      have h1 : Label.sym n = l' := by injection hp'
      have h2 : ([] : List Pat) = kidPats P kids rest := by injection hp'
      subst h1
      exact absurd hn (by rw [(hplain h2.symm n rfl).1]; simp)

end

/-! ## 主張 -/

theorem up_iff {g : Grammar} {start : String} {P : Prog} (hv : valid g start P = true) :
    ∀ (t : Pat) (i : Nat), i < P.size →
      ((up g P t).getD i false = true ↔ Matches g (P.pat i) t)
  | .node () l ts, i, hi => by
    have ih : ∀ c ∈ ts, ∀ j < P.size, (up g P c).getD j false = true ↔ Matches g (P.pat j) c :=
      fun c hc j hj => up_iff hv c j hj
    rw [up_node]
    constructor
    · exact stage_sound hv (up g P) ih g.length i
    · intro hm
      obtain ⟨_, hc⟩ := chain_of hm
      obtain ⟨path, hd, hc⟩ := hc.nodup
      exact stage_complete hv (up g P) ih hc i hi rfl g.length (hc.length_le hd)
termination_by t => t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

/-! ## 見出しで引く計算は、同じ値を作る -/

theorem foldl_set_size (f : Nat → Bool) :
    ∀ (l : List Nat) (A : Array Bool), (l.foldl (fun A i => A.set! i (f i)) A).size = A.size
  | [], _ => rfl
  | i :: l, A => by rw [List.foldl_cons, foldl_set_size f l]; simp

theorem foldl_set_get (f : Nat → Bool) (j : Nat) :
    ∀ (l : List Nat) (A : Array Bool), (l.foldl (fun A i => A.set! i (f i)) A).getD j false =
      if j ∈ l ∧ j < A.size then f j else A.getD j false
  | [], A => by simp
  | i :: l, A => by
    rw [List.foldl_cons, foldl_set_get f j l]
    by_cases hj : j < A.size
    · by_cases hi : i = j
      · subst hi; simp [Array.getD, hj]
      · simp [Array.getD, hj, hi, Ne.symm hi]
    · simp [Array.getD, hj]

theorem array_ext_getD {A B : Array Bool} (hs : A.size = B.size)
    (h : ∀ j, A.getD j false = B.getD j false) : A = B := by
  apply Array.ext hs
  intro j h1 h2
  have := h j
  simp only [Array.getD, h1, h2, dite_true] at this
  exact this

theorem bits_size (n : Nat) (f : Nat → Bool) : (bits n f).size = n := by simp [bits]

section
variable {P : Prog} (hi : validIndex P = true)
include hi

theorem index_mem {j : Nat} (hj : j < P.size) : match P.shape j with
    | .name _ _ => j ∈ P.names
    | .int | .ident => j ∈ P.atoms
    | .node l _ _ => j ∈ (P.byLabel.lookup l).getD [] := by
  unfold validIndex at hi
  rw [List.all_eq_true] at hi
  have := hi j (List.mem_range.2 hj)
  split <;> simp_all

theorem directFast_eq (l : Label) (cs : List (Array Bool)) :
    directFast P l cs = bits P.size (direct P l cs) := by
  apply array_ext_getD (by rw [directFast, foldl_set_size, bits_size]; simp)
  intro j
  rw [directFast, foldl_set_get, bits_get]
  by_cases hj : j < P.size
  · simp only [Array.size_replicate, hj, and_true, decide_true, Bool.true_and]
    split
    · rfl
    · rename_i hn
      have hm := index_mem hi hj
      have h0 : (Array.replicate P.size false).getD j false = false := by simp [Array.getD]
      rw [h0]
      unfold direct
      unfold candidates at hn
      cases e : P.shape j with
      | name => rfl
      | int | ident =>
        rw [e] at hm
        cases l with
        | sym s =>
          cases hc : cs.isEmpty
          · simp
          · simp [hc] at hn; exact absurd hm (hn.2)
        | _ => rfl
      | node l' _ _ =>
        rw [e] at hm
        dsimp only at hm ⊢
        symm
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        left; rintro rfl
        exact hn (List.mem_append_left _ hm)
  · simp [hj, Array.getD]

/-- 名前でない番号の値は `D` のまま、という不変条件。 -/
def Keeps (P : Prog) (D S : Array Bool) : Prop :=
  S.size = P.size ∧ ∀ j, (∀ n alts, P.shape j ≠ .name n alts) → S.getD j false = D.getD j false

theorem roundFast_eq {D S : Array Bool} (hk : Keeps P D S) : roundFast P S = round P D S := by
  obtain ⟨hs, hd⟩ := hk
  apply array_ext_getD (by rw [roundFast, foldl_set_size, round, bits_size, hs])
  intro j
  rw [roundFast, foldl_set_get]
  by_cases hj : j < P.size
  · cases e : P.shape j with
    | name n alts =>
      have hm := index_mem hi hj
      rw [e] at hm
      rw [round_name e]
      simp [stepName, e, hj, hm, hs]
    | _ =>
      have hn : ∀ n alts, P.shape j ≠ .name n alts := by intro n alts e'; rw [e] at e'; cases e'
      rw [round_other hn, decide_eq_true hj, Bool.true_and, ← hd j hn]
      split
      · simp [stepName, e]
      · rfl
  · have h1 : S.getD j false = false := by simp [Array.getD, hs, hj]
    rw [round, bits_get, decide_eq_false hj, Bool.false_and]
    split
    · rename_i h; exact absurd (hs ▸ h.2) hj
    · exact h1

omit hi in
theorem keeps_round {D S : Array Bool} (hD : D.size = P.size) :
    Keeps P D (round P D S) := by
  refine ⟨bits_size _ _, fun j hn => ?_⟩
  rw [round_other hn]
  by_cases hj : j < P.size
  · simp [hj]
  · simp [hj, Array.getD, hD]

theorem spreadFast_eq {D : Array Bool} (hD : D.size = P.size) :
    ∀ k S, Keeps P D S → spreadFast P k S = spread P D k S
  | 0, _, _ => rfl
  | k + 1, S, hk => by
    unfold spreadFast spread
    rw [roundFast_eq hi hk]
    dsimp only
    split
    · rfl
    · exact spreadFast_eq hD k _ (keeps_round hD)

end

theorem upFast_eq {g : Grammar} {P : Prog} (hi : validIndex P = true) :
    ∀ t, upFast g P t = up g P t
  | .node a l ts => by
    have ih : ∀ c ∈ ts, upFast g P c = up g P c := fun c _ => upFast_eq hi c
    have hcs : (ts.attach.map fun ⟨c, _⟩ => upFast g P c) = ts.map (up g P) := by
      rw [← List.map_congr_left ih]; simp
    rw [upFast, up, hcs, directFast_eq hi]
    have hcs' : (ts.attach.map fun ⟨c, _⟩ => up g P c) = ts.map (up g P) := by simp
    simp only [hcs']
    have hD := bits_size P.size (direct P l (ts.map (up g P)))
    have hk : Keeps P (bits P.size (direct P l (ts.map (up g P))))
        (bits P.size (direct P l (ts.map (up g P)))) := ⟨hD, fun _ _ => rfl⟩
    split
    · rename_i hn
      -- 名前がなければ、広げても変わらない
      rw [← spreadFast_eq hi hD g.length _ hk]
      cases g.length with
      | zero => rfl
      | succ k =>
        unfold spreadFast
        have : roundFast P (bits P.size (direct P l (ts.map (up g P)))) =
            bits P.size (direct P l (ts.map (up g P))) := by
          unfold roundFast; rw [List.isEmpty_iff.1 hn]; rfl
        simp [this]
    · exact spreadFast_eq hi hD g.length _ hk
termination_by t => t
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

/-- 下から計算する検査器は、仕様と同じ。翻訳が検証を通らなければ `accepts` を使う。 -/
theorem acceptsUp_iff (g : Grammar) (start : String) (t : Pat) :
    acceptsUp g start t = true ↔ Matches g (.node () (.sym start) []) t := by
  unfold acceptsUp
  dsimp only
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨hv, hi⟩ := h
    obtain ⟨hs, hp⟩ := valid_start hv
    rw [← hp, upFast_eq hi]
    exact up_iff hv t _ hs
  · exact accepts_iff g start t

/-- 高速化しても意味は変わらない。下から計算する検査器は、後戻りする検査器と同じ関数。 -/
theorem acceptsUp_eq : acceptsUp = accepts := by
  funext g start t
  exact Bool.eq_iff_iff.2 ((acceptsUp_iff g start t).trans (accepts_iff g start t).symm)

/-- info: 'Mixfix.Schema.acceptsUp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acceptsUp_eq

/-- info: 'Mixfix.Schema.acceptsUp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acceptsUp_iff

end Mixfix.Schema
