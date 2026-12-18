import SchemaProofs.Up

/-!
# 翻訳は、いつも検証を通る

`acceptsUp` は、翻訳 `compile` が検証 `valid` と `validIndex` を通らなければ、黙って
後戻りする `accepts` に任せる。答えは正しいままだが、速さは失われる。ここでは、翻訳が
いつも検証を通ること（`compile_valid`）を示す。だから `acceptsUp` は、いつも下から
計算する（`acceptsUp_fast`）。

翻訳の途中の状態 `Emit` について、次の不変条件 `Inv` を保つ。

- `seen` に覚えた番号は、その形を指す
- 番号ごとの形の種類は、元の形に合う（`Fits`）。子の番号は、親の番号より小さい
-/
namespace Mixfix.Schema

namespace Emit

def size (e : Emit) : Nat := e.shapes.size
def pat (e : Emit) (i : Nat) : Pat := e.pats.getD i default
def shape (e : Emit) (i : Nat) : Shape := e.shapes.getD i .int

end Emit

/-- 子の形の列。`kidPats` の `Emit` 版。 -/
def kidPatsE (e : Emit) (ks : List Nat) : Option Nat → List Pat
  | none => ks.map e.pat
  | some q => ks.map e.pat ++ [.node () (.sym "many") [e.pat q]]

def lastPlainE (e : Emit) (ks : List Nat) : Prop :=
  ∀ k, ks.getLast? = some k → asMany (e.pat k) = none

/-- 番号 `i` の形の種類が、元の形に合う。名前の選択肢は、まだ見ない。 -/
def Fits (g : Grammar) (e : Emit) (i : Nat) : Prop :=
  match e.shape i with
  | .name n _ => e.pat i = .node () (.sym n) [] ∧ (g.lookup n).isSome
  | .int => e.pat i = .node () (.sym "int") [] ∧ g.lookup "int" = none
  | .ident => e.pat i = .node () (.sym "ident") [] ∧ g.lookup "ident" = none
  | .node l ks r =>
    (∀ k ∈ ks, k < i) ∧ (∀ q, r = some q → q < i) ∧ e.pat i = .node () l (kidPatsE e ks r) ∧
      plainB g l (kidPatsE e ks r) = true ∧ (r = none → lastPlainE e ks)

structure Inv (g : Grammar) (e : Emit) : Prop where
  size : e.pats.size = e.shapes.size
  seen : ∀ p i, (p, i) ∈ e.seen → i < e.size ∧ e.pat i = p
  fits : ∀ i < e.size, Fits g e i

/-- 前の状態の番号は、意味を変えない。 -/
structure Ext (e e' : Emit) : Prop where
  le : e.size ≤ e'.size
  shape : ∀ i < e.size, e'.shape i = e.shape i
  pat : ∀ i < e.size, e'.pat i = e.pat i

theorem Ext.refl (e : Emit) : Ext e e := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Ext.trans {a b c : Emit} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h1.le h2.le, fun i hi => (h2.shape i (Nat.lt_of_lt_of_le hi h1.le)).trans (h1.shape i hi),
    fun i hi => (h2.pat i (Nat.lt_of_lt_of_le hi h1.le)).trans (h1.pat i hi)⟩

theorem kidPatsE_ext {e e' : Emit} (h : Ext e e') {ks : List Nat} {r : Option Nat} {i : Nat}
    (hi : i ≤ e.size) (hk : ∀ k ∈ ks, k < i) (hr : ∀ q, r = some q → q < i) :
    kidPatsE e' ks r = kidPatsE e ks r := by
  have hm : ks.map e'.pat = ks.map e.pat :=
    List.map_congr_left fun k hk' => h.pat k (Nat.lt_of_lt_of_le (hk k hk') hi)
  cases r with
  | none => simp only [kidPatsE, hm]
  | some q => simp only [kidPatsE, hm, h.pat q (Nat.lt_of_lt_of_le (hr q rfl) hi)]

theorem Fits.ext {g : Grammar} {e e' : Emit} (h : Ext e e') {i : Nat} (hi : i < e.size)
    (hf : Fits g e i) : Fits g e' i := by
  unfold Fits at hf ⊢
  rw [h.shape i hi, h.pat i hi]
  split at hf
  · exact hf
  · exact hf
  · exact hf
  · obtain ⟨hk, hr, hp, hpl, hl⟩ := hf
    rw [kidPatsE_ext h (Nat.le_of_lt hi) hk hr]
    refine ⟨hk, hr, hp, hpl, fun e0 k hk' => ?_⟩
    have := hl e0 k hk'
    rw [h.pat k (Nat.lt_trans (hk k (List.mem_of_getLast? hk')) hi)]
    exact this

/-! ## 番号を足す -/

theorem getD_push {α} (a : Array α) (x d : α) (i : Nat) :
    (a.push x).getD i d = if i < a.size then a.getD i d else if i = a.size then x else d := by
  by_cases h1 : i < a.size
  · simp [Array.getD, h1, Array.getElem_push, Nat.lt_succ_of_lt h1]
  · by_cases h2 : i = a.size
    · subst h2; simp [Array.getD]
    · have : ¬ i < a.size + 1 := by omega
      simp [Array.getD, h1, h2, this]

theorem add_ext (e : Emit) (sh : Shape) (p : Pat) (hs : e.pats.size = e.shapes.size) :
    Ext e (e.add sh p).2 := by
  refine ⟨by simp [Emit.add, Emit.size], fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i < e.shapes.size := hi
    simp only [Emit.add, Emit.shape, getD_push, hi', ite_true]
  · have hi' : i < e.pats.size := hs ▸ hi
    simp only [Emit.add, Emit.pat, getD_push, hi', ite_true]

theorem add_shape (e : Emit) (sh : Shape) (p : Pat) : (e.add sh p).2.shape e.size = sh := by
  simp [Emit.add, Emit.shape, Emit.size]

theorem add_pat (e : Emit) (sh : Shape) (p : Pat) (hs : e.pats.size = e.shapes.size) :
    (e.add sh p).2.pat e.size = p := by
  simp only [Emit.add, Emit.pat, Emit.size, getD_push, ← hs, Nat.lt_irrefl, ite_false, ite_true]

theorem add_inv {g : Grammar} {e : Emit} (hv : Inv g e) (sh : Shape) (p : Pat)
    (hf : Fits g (e.add sh p).2 e.size) : Inv g (e.add sh p).2 := by
  have hx := add_ext e sh p hv.size
  refine ⟨by simp [Emit.add, hv.size], fun q i hq => ?_, fun i hi => ?_⟩
  · simp only [Emit.add, List.mem_cons, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩ | hq
    · exact ⟨by simp [Emit.add, Emit.size], add_pat e sh q hv.size⟩
    · obtain ⟨h1, h2⟩ := hv.seen q i hq
      exact ⟨Nat.lt_of_lt_of_le h1 hx.le, (hx.pat i h1).trans h2⟩
  · have : i < e.size + 1 := by simpa [Emit.add, Emit.size] using hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | rfl
    · exact (hv.fits i h).ext hx h
    · exact hf

/-! ## `emit` は不変条件を保つ -/

theorem lookup_mem {p : Pat} : ∀ {l : List (Pat × Nat)} {i : Nat}, l.lookup p = some i → (p, i) ∈ l
  | [], _, h => by simp at h
  | (q, j) :: l, i, h => by
    cases hk : p == q
    · simp only [List.lookup, hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)
    · simp only [List.lookup, hk, Option.some.injEq] at h
      rw [beq_iff_eq] at hk
      subst hk h
      exact List.mem_cons_self

theorem leaf_fits {g : Grammar} {e : Emit} (hv : Inv g e) (n : String) :
    Fits g (e.add (leafShape g n) (.node () (.sym n) [])).2 e.size := by
  unfold Fits
  rw [add_shape, add_pat e _ _ hv.size]
  by_cases h1 : (g.lookup n).isSome = true
  · simp only [leafShape, h1, ite_true]; constructor <;> simp_all
  · have h1' : g.lookup n = none := by cases hx : g.lookup n <;> simp_all
    by_cases h2 : n = "int"
    · subst h2
      simp only [leafShape, h1, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
      exact ⟨by trivial, h1'⟩
    · have h2' : (n == "int") = false := by simpa using h2
      by_cases h3 : n = "ident"
      · subst h3
        simp only [leafShape, h1, h2', beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
        exact ⟨by trivial, h1'⟩
      · have h3' : (n == "ident") = false := by simpa using h3
        simp only [leafShape, h1, h2', h3', Bool.false_eq_true, ite_false]
        refine ⟨by simp, by simp, by trivial, ?_, fun _ k hk => by simp at hk⟩
        simp [plainB, kidPatsE, h1', h2, h3]

mutual
theorem emit_ok {g : Grammar} : ∀ (p : Pat) (e : Emit), Inv g e → ∀ i e', emit g p e = (i, e') →
    Inv g e' ∧ Ext e e' ∧ i < e'.size ∧ e'.pat i = p
  | .node () l ps, e, hv, i, e', h => by
    unfold emit at h
    split at h
    · rename_i j hj
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := hv.seen _ _ (lookup_mem hj)
      exact ⟨hv, Ext.refl e, h1, h2⟩
    · split at h
      · rename_i n _
        have h1 : i = (e.add (leafShape g n) (.node () (.sym n) [])).1 := by rw [h]
        have h2 : e' = (e.add (leafShape g n) (.node () (.sym n) [])).2 := by rw [h]
        subst h1 h2
        exact ⟨add_inv hv _ _ (leaf_fits hv n), add_ext _ _ _ hv.size,
          by simp [Emit.add, Emit.size], add_pat _ _ _ hv.size⟩
      · rename_i hnot
        generalize hk : emitKids g ps e = res at h
        obtain ⟨⟨ks, r⟩, e1⟩ := res
        obtain ⟨v1, x1, k1, r1, p1, l1⟩ := emitKids_ok ps e hv ks r e1 hk
        dsimp only at h
        have h1 : i = (e1.add (.node l ks r) (.node () l ps)).1 := by rw [h]
        have h2 : e' = (e1.add (.node l ks r) (.node () l ps)).2 := by rw [h]
        subst h1 h2
        have xa := add_ext e1 (.node l ks r) (.node () l ps) v1.size
        have hkp : kidPatsE (e1.add (.node l ks r) (.node () l ps)).2 ks r = ps := by
          rw [kidPatsE_ext xa (Nat.le_refl _) k1 r1, p1]
        have hf : Fits g (e1.add (.node l ks r) (.node () l ps)).2 e1.size := by
          unfold Fits
          rw [add_shape, add_pat _ _ _ v1.size]
          refine ⟨k1, r1, by rw [hkp], ?_, fun e0 k hk' => ?_⟩
          · rw [hkp]
            unfold plainB
            cases ps with
            | cons => rfl
            | nil =>
              cases l with
              | sym n => exact (hnot n rfl rfl).elim
              | _ => rfl
          · rw [xa.pat k (k1 k (List.mem_of_getLast? hk'))]
            exact l1 e0 k hk'
        exact ⟨add_inv v1 _ _ hf, x1.trans xa, by simp [Emit.add, Emit.size], add_pat _ _ _ v1.size⟩
termination_by p => sizeOf p

theorem emitKids_ok {g : Grammar} : ∀ (ps : List Pat) (e : Emit), Inv g e →
    ∀ ks r e', emitKids g ps e = ((ks, r), e') →
    Inv g e' ∧ Ext e e' ∧ (∀ k ∈ ks, k < e'.size) ∧ (∀ q, r = some q → q < e'.size) ∧
      kidPatsE e' ks r = ps ∧ (r = none → lastPlainE e' ks)
  | ps, e, hv, ks, r, e', h => by
    unfold emitKids at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨hv, Ext.refl e, by simp, by simp, rfl, fun _ k hk => by simp at hk⟩
    · rename_i q
      generalize hq : emit g q e = res at h
      obtain ⟨j, e1⟩ := res
      obtain ⟨v1, x1, j1, p1⟩ := emit_ok q e hv j e1 hq
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨v1, x1, by simp, by simpa using j1, by simp [kidPatsE, p1], by simp⟩
    · rename_i p ps' hnot
      generalize hp : emit g p e = res at h
      obtain ⟨k, e1⟩ := res
      obtain ⟨v1, x1, k1, p1⟩ := emit_ok p e hv k e1 hp
      dsimp only at h
      generalize hr : emitKids g ps' e1 = res at h
      obtain ⟨⟨ks', r'⟩, e2⟩ := res
      obtain ⟨v2, x2, k2, r2, p2, l2⟩ := emitKids_ok ps' e1 v1 ks' r' e2 hr
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hk : e2.pat k = p := (x2.pat k k1).trans p1
      refine ⟨v2, x1.trans x2, ?_, r2, ?_, fun e0 k' hk' => ?_⟩
      · intro k' hk'
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact Nat.lt_of_lt_of_le k1 x2.le
        · exact k2 k' hk'
      · cases r' <;> simp [kidPatsE, hk] <;> simpa [kidPatsE] using p2
      · cases ks' with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hk'
          subst hk'
          rw [hk]
          -- 子が 1 つで `many` がないなら、それは `many[..]` の形ではない
          subst e0
          simp only [kidPatsE, List.map_nil] at p2
          subst p2
          unfold asMany
          split
          · rename_i q
            exact (hnot _ q rfl rfl).elim
          · rfl
        | cons k2' ks'' =>
          rw [List.getLast?_cons_cons] at hk'
          exact l2 e0 k' hk'
termination_by ps => sizeOf ps
end

/-! ## 文法全体 -/

theorem emitAll_ok {g : Grammar} : ∀ (as : List Pat) (e : Emit), Inv g e → ∀ is e',
    emitAll g as e = (is, e') → Inv g e' ∧ Ext e e' ∧ (∀ i ∈ is, i < e'.size) ∧ is.map e'.pat = as
  | [], e, hv, is, e', h => by
    simp only [emitAll, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hv, Ext.refl e, by simp, rfl⟩
  | p :: as, e, hv, is, e', h => by
    unfold emitAll at h
    generalize hp : emit g p e = res at h
    obtain ⟨i, e1⟩ := res
    obtain ⟨v1, x1, i1, p1⟩ := emit_ok p e hv i e1 hp
    dsimp only at h
    generalize hr : emitAll g as e1 = res at h
    obtain ⟨is', e2⟩ := res
    obtain ⟨v2, x2, i2, p2⟩ := emitAll_ok as e1 v1 is' e2 hr
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨v2, x1.trans x2, fun j hj => ?_, ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact Nat.lt_of_lt_of_le i1 x2.le
      · exact i2 j hj
    · simp only [List.map_cons, p2, (x2.pat i i1).trans p1]

/-- 番号の列が、文法の定義と同じ名前で、同じ選択肢を指す。 -/
def Aligned (e : Emit) : List (String × List Nat) → Grammar → Prop
  | [], [] => True
  | (n, is) :: es, (m, as) :: g => n = m ∧ (∀ i ∈ is, i < e.size) ∧ is.map e.pat = as ∧ Aligned e es g
  | _, _ => False

theorem Aligned.ext {e e' : Emit} (x : Ext e e') :
    ∀ {es : List (String × List Nat)} {g : Grammar}, Aligned e es g → Aligned e' es g
  | [], [], _ => trivial
  | (n, is) :: es, (m, as) :: g, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨h1, fun i hi => Nat.lt_of_lt_of_le (h2 i hi) x.le, ?_, Aligned.ext x h4⟩
    rw [← h3]; exact List.map_congr_left fun i hi => x.pat i (h2 i hi)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Aligned.lookup {e : Emit} :
    ∀ {es : List (String × List Nat)} {g : Grammar}, Aligned e es g → ∀ {n as}, g.lookup n = some as →
      ∃ is, es.lookup n = some is ∧ (∀ i ∈ is, i < e.size) ∧ is.map e.pat = as
  | [], [], _, _, _, h => by simp at h
  | (n', is) :: es, (m, as') :: g, ⟨h1, h2, h3, h4⟩, n, as, h => by
    subst h1
    cases hk : n == n'
    · simp only [List.lookup, hk] at h ⊢
      exact Aligned.lookup h4 h
    · simp only [List.lookup, hk, Option.some.injEq] at h ⊢
      subst h
      exact ⟨is, rfl, h2, h3⟩
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

theorem emitEntries_ok {g : Grammar} : ∀ (gs : Grammar) (e : Emit), Inv g e → ∀ es e',
    emitEntries g gs e = (es, e') → Inv g e' ∧ Ext e e' ∧ Aligned e' es gs
  | [], e, hv, es, e', h => by
    simp only [emitEntries, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hv, Ext.refl e, trivial⟩
  | (n, as) :: gs, e, hv, es, e', h => by
    unfold emitEntries at h
    generalize hp : emitAll g as e = res at h
    obtain ⟨is, e1⟩ := res
    obtain ⟨v1, x1, i1, p1⟩ := emitAll_ok as e hv is e1 hp
    dsimp only at h
    generalize hr : emitEntries g gs e1 = res at h
    obtain ⟨es', e2⟩ := res
    obtain ⟨v2, x2, a2⟩ := emitEntries_ok gs e1 v1 es' e2 hr
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨v2, x1.trans x2, rfl, fun i hi => Nat.lt_of_lt_of_le (i1 i hi) x2.le, ?_, a2⟩
    rw [← p1]; exact List.map_congr_left fun i hi => x2.pat i (i1 i hi)

/-! ## 索引 -/

section
variable (P : Prog)

/-- `withIndex` の見出しを集める 1 歩。 -/
def labelStep (acc : List Label) (i : Nat) : List Label :=
  match P.shape i with
  | .node l _ _ => addLabel acc l
  | _ => acc

theorem addLabel_mem {acc : List Label} {x : Label} (l : Label) (h : x ∈ acc) : x ∈ addLabel acc l := by
  unfold addLabel; split
  · exact h
  · exact List.mem_append_left _ h

theorem labels_keep : ∀ (ids : List Nat) (acc : List Label) {x : Label}, x ∈ acc →
    x ∈ ids.foldl (labelStep P) acc
  | [], _, _, h => h
  | i :: ids, acc, x, h => by
    rw [List.foldl_cons]
    apply labels_keep ids
    unfold labelStep; split
    · exact addLabel_mem _ h
    · exact h

theorem labels_mem : ∀ (ids : List Nat) (acc : List Label) {i l ks r}, i ∈ ids →
    P.shape i = .node l ks r → l ∈ ids.foldl (labelStep P) acc
  | [], _, _, _, _, _, h, _ => by simp at h
  | j :: ids, acc, i, l, ks, r, h, hs => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · apply labels_keep
      have : labelStep P acc i = addLabel acc l := by unfold labelStep; rw [hs]
      rw [this]
      unfold addLabel; split
      · rename_i hc; simpa using hc
      · exact List.mem_append_right _ (List.mem_singleton_self l)
    · exact labels_mem ids _ h hs

theorem lookup_map_self {β} (F : Label → β) : ∀ (ls : List Label) {l : Label}, l ∈ ls →
    (ls.map fun l => (l, F l)).lookup l = some (F l)
  | [], _, h => by simp at h
  | l0 :: ls, l, h => by
    simp only [List.map_cons, List.lookup]
    cases hk : l == l0
    · rcases List.mem_cons.1 h with rfl | h
      · simp at hk
      · exact lookup_map_self F ls h
    · rw [beq_iff_eq] at hk; subst hk; rfl

/-- 索引は、表がどうであれ漏れがない。 -/
theorem withIndex_valid : validIndex (withIndex P) = true := by
  unfold validIndex
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.1 hi
  have hs : (withIndex P).shape i = P.shape i := rfl
  have hz : (withIndex P).size = P.size := rfl
  rw [hs]
  split
  · rename_i e
    simp only [withIndex, List.contains_iff_mem, List.mem_filter, List.mem_range, e]
    exact ⟨hi', by trivial⟩
  · rename_i e
    simp only [withIndex, List.contains_iff_mem, List.mem_filter, List.mem_range, e]
    exact ⟨hi', by trivial⟩
  · rename_i e
    simp only [withIndex, List.contains_iff_mem, List.mem_filter, List.mem_range, e]
    exact ⟨hi', by trivial⟩
  · rename_i l ks r e
    simp only [withIndex]
    rw [lookup_map_self]
    · simp only [e, List.contains_iff_mem, List.mem_filter, List.mem_range, Option.getD_some,
        beq_self_eq_true, and_true]
      exact hi'
    · exact labels_mem P _ [] (List.mem_range.2 hi') e

end

/-! ## 翻訳は検証を通る -/

theorem getD_map_patch (entries : List (String × List Nat)) (a : Array Shape) (i : Nat) :
    (a.map (patch entries)).getD i .int = patch entries (a.getD i .int) := by
  by_cases h : i < a.size
  · simp [Array.getD, h]
  · simp [Array.getD, h, patch]

theorem valid_of_emit {g : Grammar} {start : String} {e : Emit} {entries : List (String × List Nat)}
    {s : Nat} (hv : Inv g e) (ha : Aligned e entries g) (hs : s < e.size)
    (hp : e.pat s = .node () (.sym start) []) :
    valid g start { shapes := e.shapes.map (patch entries), pats := e.pats, start := s } = true := by
  let P : Prog := { shapes := e.shapes.map (patch entries), pats := e.pats, start := s }
  have hz : P.size = e.size := by simp [P, Prog.size, Emit.size]
  have hpat : ∀ i, P.pat i = e.pat i := fun _ => rfl
  have hsh : ∀ i, P.shape i = patch entries (e.shape i) := fun i => getD_map_patch entries e.shapes i
  show valid g start P = true
  unfold valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨by simp [P, Prog.size, hv.size], hz ▸ hs⟩, hp⟩, fun i hi => ?_⟩
  have hf := hv.fits i (hz ▸ hi)
  unfold validAt
  rw [hsh, hpat]
  unfold Fits at hf
  split at hf
  · rename_i n alts e1
    obtain ⟨h1, h2⟩ := hf
    obtain ⟨as, has⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨is, hl, hlt, hm⟩ := ha.lookup has
    rw [e1, h1]
    simp only [patch, hl, Option.getD_some, has, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun i hi => hz ▸ hlt i hi, hm⟩
  · rename_i e1
    rw [e1, hf.1]; simp [patch, hf.2]
  · rename_i e1
    rw [e1, hf.1]; simp [patch, hf.2]
  · rename_i l ks r e1
    obtain ⟨hk, hr, h1, hpl, hl⟩ := hf
    rw [e1, h1]
    simp only [patch, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨⟨fun k hk' => hz ▸ Nat.lt_trans (hk k hk') (hz ▸ hi), ?_⟩, hpl⟩, ?_⟩
    · cases r with
      | none => rfl
      | some q =>
        have := Nat.lt_trans (hr q rfl) (hz ▸ hi)
        simpa [hz] using this
    · have hm : ks.map P.pat = ks.map e.pat := rfl
      cases r with
      | none =>
        simp only [kidPatsE, hm, beq_self_eq_true, Bool.true_and]
        unfold lastPlain
        split
        · rename_i k hk'
          have := hl rfl k hk'
          simpa [hpat] using this
        · rfl
      | some q => simp [kidPatsE, hm, hpat]

theorem inv_empty (g : Grammar) : Inv g {} :=
  ⟨rfl, fun _ _ h => by simp at h, fun i hi => by simp [Emit.size] at hi⟩

/-- 翻訳は、いつも検証を通る。 -/
theorem compile_valid (g : Grammar) (start : String) :
    valid g start (compile g start) = true ∧ validIndex (compile g start) = true := by
  unfold compile
  generalize hE : emitEntries g g {} = r1
  obtain ⟨entries, e1⟩ := r1
  obtain ⟨v1, _, a1⟩ := emitEntries_ok g {} (inv_empty g) entries e1 hE
  dsimp only
  generalize hS : emit g (.node () (.sym start) []) e1 = r2
  obtain ⟨s, e2⟩ := r2
  obtain ⟨v2, x2, s2, p2⟩ := emit_ok _ e1 v1 s e2 hS
  exact ⟨valid_of_emit v2 (a1.ext x2) s2 p2, withIndex_valid _⟩

/-- だから `acceptsUp` は、いつも下から計算する。 -/
theorem acceptsUp_fast (g : Grammar) (start : String) (t : Pat) :
    acceptsUp g start t = (upFast g (compile g start) t).getD (compile g start).start false := by
  have := compile_valid g start
  unfold acceptsUp
  simp [this.1, this.2]

/-- info: 'Mixfix.Schema.acceptsUp_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acceptsUp_fast

end Mixfix.Schema
