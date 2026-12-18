import Poly
import PrologProofs.Sound

/-!
# 型の健全性

型検査を通ったプログラムから導けるゴールは、型変数をどう解釈しても、入力が型に合えば出力も型に合う
（`call_sound`）。問い合わせの変数の値は、検査で分かった型に入る（`query_sound`）。
-/
namespace Poly
open Mixfix (Label Span Hedge)
open Prolog (Term Clause Derives isBuiltin isExtra toInt? isAtom classify)
open Prolog.Term (strip sub)

variable {g : Grammar} {ρ : String → Term → Prop}

theorem zip_map_snd {α β γ} (f : β → γ) {Ts : List α} {ts : List β} {p : α × γ}
    (h : p ∈ Ts.zip (ts.map f)) : ∃ t, (p.1, t) ∈ Ts.zip ts ∧ p.2 = f t := by
  rw [List.zip_map_right, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.2, hq, rfl⟩

theorem zip_map_fst {α β γ} (f : α → γ) {Ts : List α} {ts : List β} {p : γ × β}
    (h : p ∈ (Ts.map f).zip ts) : ∃ T, (T, p.2) ∈ Ts.zip ts ∧ p.1 = f T := by
  rw [List.zip_map_left, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.1, hq, rfl⟩

theorem mem_map_snd {α β γ} (f : β → γ) {Ts : List α} {ts : List β} {p : α × β}
    (h : p ∈ Ts.zip ts) : (p.1, f p.2) ∈ Ts.zip (ts.map f) := by
  rw [List.zip_map_right]
  exact List.mem_map.mpr ⟨p, h, rfl⟩

/-- 型の木の構造に沿った帰納法。 -/
theorem Pat.induct {P : Pat → Prop} (node : ∀ l cs, (∀ c ∈ cs, P c) → P (.node () l cs)) :
    ∀ T, P T :=
  fun T => Hedge.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c)
    (fun _ l cs ih => node l cs ih) (by simp) (fun _ _ h hs => by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hs a ha) T

/-! ## 型は位置を見ない -/

theorem strip_strip (t : Term) : t.strip.strip = t.strip := by
  induction t using Prolog.Term.induct' with
  | var => simp [Prolog.Term.strip]
  | node _ _ _ ih =>
    simp only [Prolog.Term.strip, List.map_map, Prolog.Term.node.injEq, true_and]
    exact List.map_congr_left fun a ha => ih a ha

theorem HasType.strip {T t} (h : HasType g ρ T t) : HasType g ρ T t.strip := by
  induction h with
  | int a b => simp only [Prolog.Term.strip, List.map_nil]; exact .int a b
  | num n a => simp only [Prolog.Term.strip, List.map_nil]; exact .num n a
  | atom a b => simp only [Prolog.Term.strip, List.map_nil]; exact .atom a b
  | node a b _ ih =>
    simp only [Prolog.Term.strip]
    refine .node a (by simpa using b) fun p hp => ?_
    obtain ⟨t, ht, e⟩ := zip_map_snd _ hp
    rw [e]; exact ih _ ht
  | tvar a => exact .tvar (by rwa [strip_strip])
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | unfold a b c _ ih => exact .unfold a b c ih

theorem HasType.unstrip {T u} (h : HasType g ρ T u) : ∀ t : Term, u = t.strip → HasType g ρ T t := by
  induction h with
  | int a b =>
    intro t e
    cases t with
    | var => simp [Prolog.Term.strip] at e
    | node sp l as =>
      simp only [Prolog.Term.strip, Prolog.Term.node.injEq] at e
      obtain ⟨_, e1, e2⟩ := e
      rw [← e1, List.map_eq_nil_iff.mp e2.symm]
      exact .int a b
  | num n a =>
    intro t e
    cases t with
    | var => simp [Prolog.Term.strip] at e
    | node sp l as =>
      simp only [Prolog.Term.strip, Prolog.Term.node.injEq] at e
      obtain ⟨_, e1, e2⟩ := e
      rw [← e1, List.map_eq_nil_iff.mp e2.symm]
      exact .num n a
  | atom a b =>
    intro t e
    cases t with
    | var => simp [Prolog.Term.strip] at e
    | node sp l as =>
      simp only [Prolog.Term.strip, Prolog.Term.node.injEq] at e
      obtain ⟨_, e1, e2⟩ := e
      rw [← e1, List.map_eq_nil_iff.mp e2.symm]
      exact .atom a b
  | node a b _ ih =>
    intro t e
    cases t with
    | var => simp [Prolog.Term.strip] at e
    | node sp l as =>
      simp only [Prolog.Term.strip, Prolog.Term.node.injEq] at e
      obtain ⟨_, rfl, rfl⟩ := e
      refine .node a (by simpa using b) fun p hp => ?_
      exact ih (p.1, p.2.strip) (mem_map_snd _ hp) p.2 rfl
  | tvar a => intro t e; subst e; exact .tvar (by rwa [strip_strip] at a)
  | inl _ ih => intro t e; exact .inl (ih t e)
  | inr _ ih => intro t e; exact .inr (ih t e)
  | unfold a b c _ ih => intro t e; exact .unfold a b c (ih t e)

theorem hasType_strip (T t) : HasType g ρ T t.strip ↔ HasType g ρ T t :=
  ⟨fun h => h.unstrip t rfl, HasType.strip⟩

/-! ## 形に開く -/

/-- 項 `t` は形 `s` の値。 -/
def Fits (g : Grammar) (ρ : String → Term → Prop) : Shape → Term → Prop
  | .int, t => g.get "int" = none ∧ ∃ sp x, t = .node sp (.sym x) [] ∧
      (x.toInt?.isSome = true ∨ ∃ n : Int, x = toString n)
  | .atom, t => g.get "atom" = none ∧ ∃ sp x, t = .node sp (.sym x) [] ∧ x.toInt?.isNone = true
  | .tvar a, t => ρ a t.strip
  | .node l Ts, t => isCtor g l Ts.length = true ∧ ∃ sp ts, t = .node sp l ts ∧
      Ts.length = ts.length ∧ ∀ p ∈ Ts.zip ts, HasType g ρ p.1 p.2

theorem isCtor_not_rule {l n} (h : isCtor g l n = true) : ∀ a, l ≠ .rule a := by
  intro a e; subst e; simp [isCtor] at h

theorem shapes_ctor (fuel) {l Ts} (h : isCtor g l Ts.length = true) :
    shapes g fuel (.node () l Ts) = some [.node l Ts] := by
  unfold shapes
  split
  · rename_i e; injection e with _ e1 e2; subst e1 e2; simp [isCtor] at h
  · rename_i e; injection e with _ e1 e2; subst e1 e2; simp [isCtor] at h
  · rename_i e; injection e with _ e1 e2; subst e1; simp [isCtor] at h
  · rename_i e
    injection e with _ e1 e2
    subst e1 e2
    simp only [isCtor, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hg, hn⟩ := h
    rw [hg]
    simp only
    split
    · rename_i c; simp_all
    · split
      · rename_i c; simp_all
      · rfl
  · rename_i e
    injection e with _ e1 e2
    subst e1 e2
    simp [h]

theorem mapM_some {α β} {f : α → Option β} : ∀ {L : List α} {R : List β}, L.mapM f = some R →
    R.length = L.length ∧ ∀ p ∈ R.zip L, f p.2 = some p.1 := by
  intro L
  induction L with
  | nil => intro R h; simp at h; subst h; simp
  | cons x L ih =>
    intro R h
    rw [List.mapM_cons] at h
    cases hy : f x with
    | none => rw [hy] at h; simp at h
    | some y =>
    cases hys : L.mapM f with
    | none => rw [hy, hys] at h; simp at h
    | some ys =>
    rw [hy, hys] at h
    simp at h
    subst h
    obtain ⟨hl, hp⟩ := ih hys
    refine ⟨by simp [hl], fun p hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hy
    · exact hp p hm

theorem mapM_mem {α β} {f : α → Option β} {L : List α} {R : List β} (h : L.mapM f = some R) :
    (∀ a ∈ L, ∃ r ∈ R, f a = some r) ∧ ∀ r ∈ R, ∃ a ∈ L, f a = some r := by
  obtain ⟨hl, hp⟩ := mapM_some h
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi' : i < R.length := by omega
    refine ⟨R[i], List.getElem_mem hi', hp (R[i], L[i]) ?_⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < L.length := by omega
    refine ⟨L[i], List.getElem_mem hi', hp (R[i], L[i]) ?_⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

theorem shapes_or {fuel a b S} (h : shapes g fuel (orType a b) = some S) :
    ∃ x y, shapes g fuel a = some x ∧ shapes g fuel b = some y ∧ S = x ++ y := by
  simp only [orType, shapes] at h
  cases hx : shapes g fuel a with
  | none => rw [hx] at h; cases h
  | some x =>
    cases hy : shapes g fuel b with
    | none => rw [hx, hy] at h; cases h
    | some y =>
      rw [hx, hy] at h
      exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩

theorem shapes_sym (fuel : Nat) (n : String) (args : List Pat) :
    shapes g fuel (.node () (.sym n) args) =
      match g.get n with
      | some d =>
        if args.length = d.params.length then
          match fuel with
          | 0 => none
          | f + 1 => (d.alts.mapM fun alt => shapes g f (inst d.params args alt)).map List.flatten
        else some []
      | none =>
        if args.isEmpty && n == "int" then some [.int]
        else if args.isEmpty && n == "atom" then some [.atom]
        else some [.node (.sym n) args] := by
  rw [shapes.eq_def]
  rfl

/-- 型の値は、どれかの形の値。 -/
theorem shapes_complete {T t} (h : HasType g ρ T t) : ∀ fuel S, shapes g fuel T = some S →
    ∃ s ∈ S, Fits g ρ s t := by
  induction h with
  | int a b =>
    intro fuel S hS
    simp [shapes, leaf, a] at hS
    subst hS
    exact ⟨.int, by simp, a, _, _, rfl, .inl b⟩
  | num n a =>
    intro fuel S hS
    simp [shapes, leaf, a] at hS
    subst hS
    exact ⟨.int, by simp, a, _, _, rfl, .inr ⟨n, rfl⟩⟩
  | atom a b =>
    intro fuel S hS
    simp [shapes, leaf, a] at hS
    subst hS
    exact ⟨.atom, by simp, a, _, _, rfl, b⟩
  | node a b c _ =>
    intro fuel S hS
    rw [shapes_ctor fuel a] at hS
    cases hS
    exact ⟨_, List.mem_singleton.mpr rfl, a, _, _, rfl, b, c⟩
  | tvar a =>
    intro fuel S hS
    simp [shapes, Poly.tvar] at hS
    subst hS
    exact ⟨_, List.mem_singleton.mpr rfl, a⟩
  | inl _ ih =>
    intro fuel S hS
    obtain ⟨x, y, hx, _, rfl⟩ := shapes_or hS
    obtain ⟨s, hs, f⟩ := ih fuel x hx
    exact ⟨s, List.mem_append_left _ hs, f⟩
  | inr _ ih =>
    intro fuel S hS
    obtain ⟨x, y, _, hy, rfl⟩ := shapes_or hS
    obtain ⟨s, hs, f⟩ := ih fuel y hy
    exact ⟨s, List.mem_append_right _ hs, f⟩
  | @unfold n args d alt t hd hl ha _ ih =>
    intro fuel S hS
    rw [shapes_sym, hd] at hS
    simp only [hl, if_true] at hS
    cases fuel with
    | zero => cases hS
    | succ f =>
      simp only [Option.map_eq_some_iff] at hS
      obtain ⟨L, hL, rfl⟩ := hS
      obtain ⟨Sa, hSa, e⟩ := (mapM_mem hL).1 alt ha
      obtain ⟨s, hs, fit⟩ := ih f Sa e
      exact ⟨s, List.mem_flatten.mpr ⟨Sa, hSa, hs⟩, fit⟩

/-- 形の値は、型の値。 -/
theorem shapes_sound (fuel : Nat) (T : Pat) (S : List Shape) (h : shapes g fuel T = some S)
    (t : Term) (s : Shape) (hs : s ∈ S) (f : Fits g ρ s t) : HasType g ρ T t := by
  unfold shapes at h
  split at h
  · rename_i a b
    obtain ⟨x, y, hx, hy, rfl⟩ := shapes_or (a := a) (b := b) (by rw [orType, shapes]; exact h)
    rcases List.mem_append.mp hs with hs | hs
    · exact .inl (shapes_sound fuel a x hx t s hs f)
    · exact .inr (shapes_sound fuel b y hy t s hs f)
  · cases h; simp at hs
  · cases h
    simp only [List.mem_singleton] at hs
    subst hs
    exact .tvar f
  · rename_i n args _
    split at h
    · rename_i d hd
      split at h
      · rename_i hl
        split at h
        · cases h
        · rename_i k
          rw [Option.map_eq_some_iff] at h
          obtain ⟨L, hL, rfl⟩ := h
          obtain ⟨Sa, hSa, hsa⟩ := List.mem_flatten.mp hs
          obtain ⟨alt, ha, e⟩ := (mapM_mem hL).2 Sa hSa
          exact .unfold hd hl ha (shapes_sound k _ Sa e t s hsa f)
      · cases h; simp at hs
    · rename_i hg
      split at h
      · rename_i c
        cases h
        simp only [List.mem_singleton] at hs
        subst hs
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at c
        obtain ⟨rfl, rfl⟩ := c
        obtain ⟨hi, sp, x, rfl, hx | ⟨m, rfl⟩⟩ := f
        · exact .int hi hx
        · exact .num m hi
      · rename_i c1
        split at h
        · rename_i c
          cases h
          simp only [List.mem_singleton] at hs
          subst hs
          simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at c
          obtain ⟨rfl, rfl⟩ := c
          obtain ⟨ha, sp, x, rfl, hx⟩ := f
          exact .atom ha hx
        · cases h
          simp only [List.mem_singleton] at hs
          subst hs
          obtain ⟨hc, sp, ts, rfl, hl, hp⟩ := f
          exact .node hc hl hp
  · rename_i l args _ _ _ _
    cases h
    split at hs
    · simp only [List.mem_singleton] at hs
      subst hs
      obtain ⟨hc, sp, ts, rfl, hl, hp⟩ := f
      exact .node hc hl hp
    · simp at hs
termination_by (fuel, sizeOf T)

/-! ## 型変数の置き換え -/

theorem tsub_ctor (σ : String → Pat) (l : Label) (cs : List Pat) (h : ∀ a, l = .rule a → cs ≠ []) :
    tsub σ (.node () l cs) = .node () l (cs.map (tsub σ)) := by
  unfold tsub
  split
  · rename_i e
    injection e with _ e1 e2
    exact absurd e2 (h _ e1)
  · rename_i e
    injection e with _ e1 e2
    subst e1 e2
    conv => lhs; unfold tsub

theorem lookup_zip_map (f : Pat → Pat) (n : String) : ∀ (ps : List String) (args : List Pat),
    (ps.zip (args.map f)).lookup n = ((ps.zip args).lookup n).map f := by
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro args
    cases args with
    | nil => simp
    | cons a args =>
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
      split
      · rfl
      · exact ih args

theorem tsub_inst (σ : String → Pat) (ps : List String) (args : List Pat) (alt : Pat)
    (h : noTvar alt = true) :
    tsub σ (inst ps args alt) = inst ps (args.map (tsub σ)) alt := by
  induction alt using Pat.induct with
  | node l cs ih =>
    have hr : ∀ a, l ≠ .rule a := by
      intro a e; subst e; simp [noTvar] at h
    have hcs : ∀ c ∈ cs, noTvar c = true := by
      intro c hc
      unfold noTvar at h
      split at h
      · simp at h
      · rename_i e
        injection e with _ _ e
        subst e
        rw [List.all_eq_true] at h
        exact h ⟨c, hc⟩ (List.mem_attach _ _)
    by_cases hv : (∃ n, l = .sym n) ∧ cs = []
    · obtain ⟨⟨n, rfl⟩, rfl⟩ := hv
      simp only [inst]
      rw [lookup_zip_map]
      cases (ps.zip args).lookup n with
      | none => simp [leaf, tsub]
      | some a => simp
    · have e : ∀ as, inst ps as (.node () l cs) = .node () l (cs.map (inst ps as)) := by
        intro as
        unfold inst
        split
        · rename_i e
          injection e with _ e1 e2
          exact absurd ⟨⟨_, e1⟩, e2⟩ hv
        · rename_i e
          injection e with _ e1 e2
          subst e1 e2
          conv => rhs; arg 2; unfold inst
      rw [e, e, tsub_ctor σ l _ (fun a ea => absurd ea (hr a)), List.map_map]
      congr 1
      exact List.map_congr_left fun c hc => ih c hc (hcs c hc)

/-- 型変数の置き換えは、解釈の置き換えと同じ（値が入る向き）。 -/
theorem HasType.subst (σ : String → Pat) {ρ' : String → Term → Prop}
    (hg : g.all (fun d => d.alts.all noTvar) = true)
    (hρ : ∀ a u, ρ' a u → HasType g ρ (σ a) u) {T t} (h : HasType g ρ' T t) :
    HasType g ρ (tsub σ T) t := by
  have leafe : ∀ n, tsub σ (leaf n) = leaf n := fun n => by simp [leaf, tsub]
  induction h with
  | int a b => rw [leafe]; exact .int a b
  | num n a => rw [leafe]; exact .num n a
  | atom a b => rw [leafe]; exact .atom a b
  | @node sp l Ts ts a b _ ih =>
    rw [tsub_ctor σ l Ts (fun x e => absurd e (isCtor_not_rule a x))]
    refine .node (by simpa using a) (by simpa using b) fun p hp => ?_
    obtain ⟨T, hT, e⟩ := zip_map_fst _ hp
    rw [e]; exact ih _ hT
  | @tvar a t h =>
    simp only [Poly.tvar, tsub]
    exact (hρ _ _ h).unstrip t rfl
  | inl _ ih =>
    simp only [orType]
    rw [tsub_ctor σ _ _ (by simp)]
    exact .inl ih
  | inr _ ih =>
    simp only [orType]
    rw [tsub_ctor σ _ _ (by simp)]
    exact .inr ih
  | @unfold n args d alt t hd hl ha _ ih =>
    rw [tsub_ctor σ _ _ (by simp)]
    refine .unfold hd (by simpa using hl) ha ?_
    rw [← tsub_inst]
    · exact ih
    · have := List.mem_of_find?_eq_some hd
      rw [List.all_eq_true] at hg
      exact List.all_eq_true.mp (hg d this) alt ha

/-- 型変数の置き換えは、解釈の置き換えと同じ（値を取り出す向き）。 -/
theorem HasType.unsubst (σ : String → Pat) (hg : g.all (fun d => d.alts.all noTvar) = true)
    {U t} (h : HasType g ρ U t) : ∀ T, tsub σ T = U →
    HasType g (fun a u => HasType g ρ (σ a) u) T t := by
  have split : ∀ T : Pat, (∃ a, T = Poly.tvar a) ∨ ∃ l cs, T = .node () l cs ∧
      (∀ a, l = .rule a → cs ≠ []) ∧ tsub σ T = .node () l (cs.map (tsub σ)) := by
    intro T
    obtain ⟨_, l, cs⟩ := T
    by_cases h : (∃ a, l = .rule a) ∧ cs = []
    · obtain ⟨⟨a, rfl⟩, rfl⟩ := h
      exact .inl ⟨a, rfl⟩
    · have h' : ∀ a, l = .rule a → cs ≠ [] := fun a e c => h ⟨⟨a, e⟩, c⟩
      exact .inr ⟨l, cs, rfl, h', tsub_ctor σ l cs h'⟩
  have tv : ∀ a u t, tsub σ (Poly.tvar a) = u → HasType g ρ u t →
      HasType g (fun a u => HasType g ρ (σ a) u) (Poly.tvar a) t := by
    intro a u t e d
    simp only [Poly.tvar, tsub] at e
    subst e
    exact .tvar d.strip
  induction h with
  | @int sp x a b =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l, cs, rfl, _, e'⟩
    · exact tv v _ _ e (.int a b)
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1
      rw [List.map_eq_nil_iff.mp e2]
      exact .int a b
  | @num sp n a =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l, cs, rfl, _, e'⟩
    · exact tv v _ _ e (.num n a)
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1
      rw [List.map_eq_nil_iff.mp e2]
      exact .num n a
  | @atom sp x a b =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l, cs, rfl, _, e'⟩
    · exact tv v _ _ e (.atom a b)
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1
      rw [List.map_eq_nil_iff.mp e2]
      exact .atom a b
  | @node sp l Ts ts a b c ih =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l', cs, rfl, _, e'⟩
    · exact tv v _ _ e (.node a b c)
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1 e2
      refine .node (by simpa using a) (by simpa using b) fun p hp => ?_
      refine ih (tsub σ p.1, p.2) ?_ p.1 rfl
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  | @tvar v t d =>
    intro T e
    rcases split T with ⟨v', rfl⟩ | ⟨l, cs, rfl, hr, e'⟩
    · exact tv v' _ _ e (.tvar d)
    · rw [e'] at e
      injection e with _ e1 e2
      exact absurd (List.map_eq_nil_iff.mp e2) (hr _ e1)
  | @inl x y t d ih =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l, cs, rfl, _, e'⟩
    · exact tv v _ _ e (.inl d)
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1
      match cs, e2 with
      | [p, q], e2 =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
        exact .inl (ih p e2.1)
  | @inr x y t d ih =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l, cs, rfl, _, e'⟩
    · exact tv v _ _ e (.inr d)
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1
      match cs, e2 with
      | [p, q], e2 =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
        exact .inr (ih q e2.2)
  | @unfold n args d alt t hd hl ha d' ih =>
    intro T e
    rcases split T with ⟨v, rfl⟩ | ⟨l, cs, rfl, _, e'⟩
    · exact tv v _ _ e (.unfold hd hl ha d')
    · rw [e'] at e
      injection e with _ e1 e2
      subst e1 e2
      refine .unfold hd (by simpa using hl) ha (ih _ (tsub_inst σ _ _ _ ?_))
      have := List.mem_of_find?_eq_some hd
      rw [List.all_eq_true] at hg
      exact List.all_eq_true.mp (hg d this) alt ha

theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {c : β} (h : x >>= f = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-! ## 部分型 -/

mutual
theorem peq_eq : ∀ a b : Pat, peq a b = true → a = b
  | .node () l as, .node () l' bs => by
    simp only [peq, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨rfl, h⟩
    rw [peqList_eq as bs h]
theorem peqList_eq : ∀ a b : List Pat, peqList a b = true → a = b
  | [], [] => fun _ => rfl
  | a :: as, b :: bs => by
    simp only [peqList, Bool.and_eq_true]
    rintro ⟨h, hs⟩
    rw [peq_eq a b h, peqList_eq as bs hs]
  | [], _ :: _ => by simp [peqList]
  | _ :: _, [] => by simp [peqList]
end

theorem inR_cases {R A B} (h : inR R A B = true) : A = B ∨ (A, B) ∈ R := by
  simp only [inR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨p, hp, h1, h2⟩
  · exact .inl (peq_eq _ _ h)
  · rw [← peq_eq _ _ h1, ← peq_eq _ _ h2]; exact .inr hp

theorem closed_sound (R) (hc : closed g R = true) (t : Term) :
    ∀ A B, inR R A B = true → HasType g ρ A t → HasType g ρ B t := by
  induction t using Prolog.Term.induct' with
  | var n =>
    intro A B hB h
    rcases inR_cases hB with rfl | hm
    · exact h
    simp only [closed, List.all_eq_true] at hc
    have := hc (A, B) hm
    simp only at this
    split at this
    · rename_i as bs ha hb
      obtain ⟨s, hs, f⟩ := shapes_complete h _ _ ha
      rw [List.all_eq_true] at this
      have cv := this s hs
      cases s with
      | int => obtain ⟨_, _, _, e, _⟩ := f; cases e
      | atom => obtain ⟨_, _, _, e, _⟩ := f; cases e
      | node => obtain ⟨_, _, _, e, _⟩ := f; cases e
      | tvar a =>
        simp only [covered, List.any_eq_true] at cv
        obtain ⟨s', hs', e⟩ := cv
        cases s' <;> simp at e
        subst e
        exact shapes_sound _ _ _ hb _ _ hs' f
    · simp at this
  | node sp l ts ih =>
    intro A B hB h
    rcases inR_cases hB with rfl | hm
    · exact h
    simp only [closed, List.all_eq_true] at hc
    have := hc (A, B) hm
    simp only at this
    split at this
    · rename_i as bs ha hb
      obtain ⟨s, hs, f⟩ := shapes_complete h _ _ ha
      rw [List.all_eq_true] at this
      have cv := this s hs
      have fin : ∀ s' ∈ bs, Fits g ρ s' (.node sp l ts) → HasType g ρ B (.node sp l ts) :=
        fun s' hs' f' => shapes_sound _ _ _ hb _ _ hs' f'
      cases s with
      | int =>
        simp only [covered, List.any_eq_true] at cv
        obtain ⟨s', hs', e⟩ := cv
        cases s' <;> simp at e
        exact fin _ hs' f
      | atom =>
        simp only [covered, List.any_eq_true] at cv
        obtain ⟨s', hs', e⟩ := cv
        cases s' <;> simp at e
        exact fin _ hs' f
      | tvar a =>
        simp only [covered, List.any_eq_true] at cv
        obtain ⟨s', hs', e⟩ := cv
        cases s' <;> simp at e
        subst e
        exact fin _ hs' f
      | node l1 As =>
        obtain ⟨hcA, _, us, e, hl, hp⟩ := f
        injection e with _ e1 e2
        subst e1 e2
        simp only [covered, List.any_eq_true] at cv
        obtain ⟨s', hs', e⟩ := cv
        cases s' with
        | tvar => simp at e
        | int =>
          simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at e
          obtain ⟨⟨hi, rfl⟩, e⟩ := e
          cases ts with
          | cons => simp at hl
          | nil =>
            cases l <;> simp at e
            exact fin _ hs' ⟨hi, _, _, rfl, .inl e⟩
        | atom =>
          simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at e
          obtain ⟨⟨ha, rfl⟩, e⟩ := e
          cases ts with
          | cons => simp at hl
          | nil =>
            cases l <;> simp at e
            exact fin _ hs' ⟨ha, _, _, rfl, by simpa using e⟩
        | node l' Us =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at e
          obtain ⟨⟨rfl, hlen⟩, hall⟩ := e
          have hc' : isCtor g l Us.length = true := hlen ▸ hcA
          refine fin _ hs' ⟨hc', _, _, rfl, by omega, fun p hp' => ?_⟩
          obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp'
          simp only [List.length_zip, Nat.lt_min] at hi
          rw [List.getElem_zip] at e
          subst e
          have hA : i < As.length := by omega
          have m1 : (As[i], ts[i]'hi.2) ∈ As.zip ts :=
            List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
          have m2 : (As[i], Us[i]'hi.1) ∈ As.zip Us :=
            List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
          exact ih _ (List.getElem_mem hi.2) _ _ (hall _ m2) (hp _ m1)
    · simp at this

theorem subtype_sound {A B t} (h : subtype g A B = true) (ht : HasType g ρ A t) :
    HasType g ρ B t := by
  simp only [subtype, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [← peq_eq _ _ h]; exact ht
  · split at h
    · rename_i R _
      simp only [Bool.and_eq_true] at h
      exact closed_sound R h.2 t A B h.1 ht
    · simp at h

/-! ## 変数の型 -/

def EnvOk (g : Grammar) (ρ : String → Term → Prop) (θ : Nat → Term) (Γ : Env) : Prop :=
  ∀ p ∈ Γ, HasType g ρ p.2 (θ p.1)

/-- 型と項の組が、どれも合っている。 -/
def All (g : Grammar) (ρ : String → Term → Prop) (es : List (Pat × Term)) : Prop :=
  ∀ p ∈ es, HasType g ρ p.1 p.2

theorem EnvOk.cons {θ Γ x T} (h : HasType g ρ T (θ x)) (e : EnvOk g ρ θ Γ) :
    EnvOk g ρ θ ((x, T) :: Γ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact e p hp

theorem zip_attach_mem {α β} : ∀ {Ts : List α} {as : List β} {q : α × β}, q ∈ Ts.zip as →
    ∃ h : q.2 ∈ as, (q.1, (⟨q.2, h⟩ : {x // x ∈ as})) ∈ Ts.zip as.attach := by
  intro Ts as q hq
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, Nat.lt_min] at hi
  rw [List.getElem_zip] at e
  subst e
  refine ⟨List.getElem_mem hi.2, List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩

theorem has_sound (Γ : Env) (θ : Nat → Term) (hΓ : EnvOk g ρ θ Γ) (e : Term) :
    ∀ T, has g Γ T e = true → HasType g ρ T (e.sub θ) := by
  induction e using Prolog.Term.induct' with
  | var x =>
    intro T h
    simp only [has, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, rfl, hs⟩ := h
    exact subtype_sound hs (by simpa only [sub] using hΓ p hp)
  | node sp l as ih =>
    intro T h
    unfold has at h
    rw [List.any_eq_true] at h
    obtain ⟨s, hs, h⟩ := h
    cases hS : shapesOf g T with
    | none => rw [hS] at hs; simp at hs
    | some S =>
    rw [hS] at hs
    simp only [Option.getD_some] at hs
    simp only [sub]
    refine shapes_sound _ _ _ hS _ s hs ?_
    cases s with
    | int =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hi, rfl⟩, h⟩ := h
      cases l <;> simp at h
      exact ⟨hi, _, _, rfl, .inl h⟩
    | atom =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨ha, rfl⟩, h⟩ := h
      cases l <;> simp at h
      exact ⟨ha, _, _, rfl, by simpa using h⟩
    | tvar => simp at h
    | node l' Ts =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨rfl, hc⟩, hl⟩, hall⟩ := h
      refine ⟨hc, _, _, rfl, by simpa using hl, fun p hp => ?_⟩
      obtain ⟨a, ha, e⟩ := zip_map_snd _ hp
      rw [e]
      obtain ⟨hm, hz⟩ := zip_attach_mem ha
      exact ih a hm _ (hall _ hz)

theorem foldlM_inv {α β ε} {P : β → Prop} {f : β → α → Except ε β} :
    ∀ (L : List α) (b b' : β), (∀ x ∈ L, ∀ a a', f a x = .ok a' → P a → P a') →
      L.foldlM f b = .ok b' → P b → P b' := by
  intro L
  induction L with
  | nil => intro b b' _ h hb; simp [pure, Except.pure] at h; exact h ▸ hb
  | cons x L ih =>
    intro b b' hf h hb
    rw [List.foldlM_cons] at h
    cases e : f b x with
    | error => rw [e] at h; cases h
    | ok c =>
      rw [e] at h
      exact ih c b' (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h
        (hf x List.mem_cons_self b c e hb)

theorem join_sound {θ x y} (h : EnvOk g ρ θ x ∨ EnvOk g ρ θ y) : EnvOk g ρ θ (join g x y) := by
  intro r hr
  simp only [join, List.mem_filterMap] at hr
  obtain ⟨p, hp, hf⟩ := hr
  obtain ⟨q, hq, e⟩ := List.exists_of_findSome?_eq_some hf
  split at e
  · rename_i hv
    have hy : EnvOk g ρ θ y → HasType g ρ q.2 (θ p.1) := fun h => by rw [← hv]; exact h q hq
    split at e
    · rename_i hs
      simp only [Option.some.injEq] at e
      subst e
      rcases h with h | h
      · exact subtype_sound hs (h p hp)
      · exact hy h
    · split at e
      · rename_i hs
        simp only [Option.some.injEq] at e
        subst e
        rcases h with h | h
        · exact h p hp
        · exact subtype_sound hs (hy h)
      · simp only [Option.some.injEq] at e
        subst e
        rcases h with h | h
        · exact .inl (h p hp)
        · exact .inr (hy h)
  · simp at e

theorem bind_sound (θ : Nat → Term) (pat : Term) : ∀ Γ T Γ',
    Poly.bind g Γ T pat = .ok Γ' → HasType g ρ T (pat.sub θ) → EnvOk g ρ θ Γ →
      EnvOk g ρ θ Γ' := by
  induction pat using Prolog.Term.induct' with
  | var x =>
    intro Γ T Γ' h ht hΓ
    simp only [Poly.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    split
    · exact hΓ
    · exact hΓ.cons (by simpa [sub] using ht)
  | node sp l as ih =>
    intro Γ T Γ' h ht hΓ
    unfold Poly.bind at h
    split at h
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hΓ
      · cases h
    · rename_i hne
      have hne' : as ≠ [] := by simpa using hne
      split at h
      · cases h
      rename_i S hS
      split at h
      · cases h
      rename_i hnv
      simp only at h
      split at h
      · cases h
      rename_i Ts rest hf
      simp only [sub] at ht
      obtain ⟨s, hs, fit⟩ := shapes_complete ht _ _ hS
      have mne : as.map (sub θ) ≠ [] := by simpa using hne'
      have key : ∃ Us, Us ∈ Ts :: rest ∧ Us.length = as.length ∧
          ∀ p ∈ Us.zip (as.map (sub θ)), HasType g ρ p.1 p.2 := by
        cases s with
        | int => obtain ⟨_, _, _, e, _⟩ := fit; injection e with _ _ e; exact absurd e mne
        | atom => obtain ⟨_, _, _, e, _⟩ := fit; injection e with _ _ e; exact absurd e mne
        | tvar a => exact absurd (List.any_eq_true.mpr ⟨_, hs, rfl⟩) hnv
        | node l' Us =>
          obtain ⟨_, _, ts, e, hl, hp⟩ := fit
          injection e with _ e1 e2
          subst e1 e2
          have hl' : Us.length = as.length := by simpa using hl
          refine ⟨Us, ?_, hl', hp⟩
          rw [← hf]
          exact List.mem_filterMap.mpr ⟨_, hs, by simp [hl']⟩
      obtain ⟨Us, mem, hl, hp⟩ := key
      -- 合う形で受けた型は正しい
      have good : ∀ Γ1, (Us.zip as.attach).foldlM (fun (Γ : Env) (p : Pat × {x // x ∈ as}) => Poly.bind g Γ p.1 p.2.1) Γ = .ok Γ1 →
          EnvOk g ρ θ Γ1 := by
        intro Γ1 h1
        refine foldlM_inv (P := EnvOk g ρ θ) _ _ _ (fun q hq a a' hb ha => ?_) h1 hΓ
        refine ih q.2.1 q.2.2 a q.1 a' hb (hp (q.1, q.2.1.sub θ) ?_) ha
        rw [List.zip_map_right, List.mem_map]
        refine ⟨(q.1, q.2.1), ?_, rfl⟩
        have := List.mem_map_of_mem (f := Prod.map id Subtype.val) hq
        rw [← List.zip_map, List.map_id, List.attach_map_subtype_val] at this
        exact this
      obtain ⟨Γ0, h0, h⟩ := bind_ok h
      have fold : ∀ (L : List (List Pat)) (acc res : Env),
          L.foldlM (fun acc Vs => do
            return join g acc (← (Vs.zip as.attach).foldlM (fun (Γ : Env) (p : Pat × {x // x ∈ as}) => Poly.bind g Γ p.1 p.2.1) Γ))
            acc = .ok res →
          EnvOk g ρ θ acc ∨ Us ∈ L → EnvOk g ρ θ res := by
        intro L
        induction L with
        | nil =>
          intro acc res h ok
          cases h
          exact ok.resolve_right (by simp)
        | cons V L ihL =>
          intro acc res h ok
          rw [List.foldlM_cons] at h
          obtain ⟨next, h1, h2⟩ := bind_ok h
          obtain ⟨v, hv, h3⟩ := bind_ok h1
          cases h3
          refine ihL _ _ h2 ?_
          rcases ok with ok | ok
          · exact .inl (join_sound (.inl ok))
          · rcases List.mem_cons.mp ok with rfl | ok
            · exact .inl (join_sound (.inr (good _ hv)))
            · exact .inr ok
      refine fold rest Γ0 Γ' h ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (good _ h0)
      · exact .inr mem

theorem bindAll_sound {θ : Nat → Term} {Γ Γ' : Env} {es : List (Pat × Term)}
    (h : bindAll g Γ es = .ok Γ') (ht : All g ρ (es.map fun p => (p.1, p.2.sub θ)))
    (hΓ : EnvOk g ρ θ Γ) : EnvOk g ρ θ Γ' := by
  refine foldlM_inv (P := EnvOk g ρ θ) _ _ _ (fun q hq a a' hb ha => ?_) h hΓ
  exact bind_sound θ q.2 a q.1 a' hb (ht _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) ha

theorem synth_sound (Γ : Env) (θ : Nat → Term) (hΓ : EnvOk g ρ θ Γ) (e : Term) :
    ∀ T, synth g Γ e = some T → HasType g ρ T (e.sub θ) := by
  induction e using Prolog.Term.induct' with
  | var x =>
    intro T h
    simp only [synth] at h
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp h
    simp only [sub]
    exact hΓ (x, T) (by simp)
  | node sp l as ih =>
    intro T h
    unfold synth at h
    split at h
    · rename_i hc
      cases hm : as.attach.mapM fun a => synth g Γ a.1 with
      | none => rw [hm] at h; cases h
      | some Ts =>
      rw [hm] at h
      simp at h
      subst h
      obtain ⟨hl, hp⟩ := mapM_some hm
      rw [List.length_attach] at hl
      simp only [sub]
      refine .node (by rw [hl]; exact hc) (by simpa using hl) fun p hp' => ?_
      obtain ⟨a, ha, e⟩ := zip_map_snd _ hp'
      rw [e]
      obtain ⟨hm', hz⟩ := zip_attach_mem ha
      exact ih a hm' _ (hp _ hz)
    · cases h
/-! ## ゴールの意味 -/

/-- ゴールが導けたときに、成り立つこと。 -/
def Post (g : Grammar) (sigs : List Sig) : Term → Prop
  | .var _ => True
  | .node _ (.mix "_,_") [a, b] => Post g sigs a ∧ Post g sigs b
  | .node _ (.mix "_|_") [a, b] => Post g sigs a ∨ Post g sigs b
  | .node _ (.mix "_=_") [a, b] => a.strip = b.strip
  | .node _ (.mix "_is_") [a, _] => ∃ n, a.strip = (Prolog.int n).strip
  | .node _ (.mix "when_then_else_") [c, t, e] =>
    (Post g sigs c ∧ Post g sigs t) ∨ Post g sigs e
  | .node _ (.sym "integer") [a] => (toInt? a).isSome = true
  | .node _ (.sym "atom") [a] => isAtom a = true
  | .node _ l args => ∀ (ρ : String → Term → Prop) s, findSig sigs l args.length = some s →
      All g ρ (pick s.args true args) → All g ρ (pick s.args false args)

/-- 述語の呼び出しに成り立つこと。 -/
def Call (g : Grammar) (sigs : List Sig) (l : Label) (args : List Term) : Prop :=
  ∀ (ρ : String → Term → Prop) s, findSig sigs l args.length = some s →
    All g ρ (pick s.args true args) → All g ρ (pick s.args false args)

theorem post_pred {sigs sp l as} (h : isBuiltin (.node sp l as) = false) (sp' : Option Span)
    (args : List Term) (hl : args.length = as.length) :
    Post g sigs (.node sp' l args) = Call g sigs l args := by
  unfold Post
  split
  all_goals first
    | rfl
    | skip
  all_goals
    injections
    try subst_vars
    try exact rfl
    try rcases as with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, r⟩⟩⟩⟩ <;> simp_all [isBuiltin, classify]

/-- 組み込みには型が付かない。 -/
theorem findSig_builtin {sigs l n s} (hd : declOk g sigs = true)
    (h : findSig sigs l n = some s) :
    isBuiltin (.node none l (List.replicate n (.var 0))) = false := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  simp only [declOk, Bool.and_eq_true] at hd
  have := List.all_eq_true.mp hd.2 s hm
  rw [hp.1, hp.2] at this
  simpa using this

theorem declOk_int {sigs} (hd : declOk g sigs = true) : g.get "int" = none := by
  simp only [declOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
  exact hd.1.1.1

theorem declOk_atom {sigs} (hd : declOk g sigs = true) : g.get "atom" = none := by
  simp only [declOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
  exact hd.1.1.2

theorem declOk_alts {sigs} (hd : declOk g sigs = true) :
    g.all (fun d => d.alts.all noTvar) = true := by
  simp only [declOk, Bool.and_eq_true] at hd
  exact hd.1.2

/-! ## ゴール -/

theorem forM_ok {α ε} {f : α → Except ε Unit} : ∀ {L : List α}, L.forM f = .ok () →
    ∀ x ∈ L, f x = .ok () := by
  intro L
  induction L with
  | nil => simp
  | cons y L ih =>
    intro h x hx
    change (f y >>= fun _ => L.forM f) = .ok () at h
    obtain ⟨u, hy, hr⟩ := bind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact ih hr x hx

theorem requireHas_ok {g Γ T e msg} (h : requireHas g Γ T e msg = .ok ()) : has g Γ T e = true := by
  unfold requireHas at h
  split at h
  · assumption
  · cases h

theorem pick_map {α β} (f : α → β) (modes : List (Bool × Pat)) (input : Bool) (args : List α) :
    pick modes input (args.map f) = (pick modes input args).map fun p => (p.1, f p.2) := by
  unfold pick
  rw [List.zip_map_right, List.filterMap_map, List.map_filterMap]
  congr 1
  funext p
  simp only [Function.comp, Prod.map, id]
  split <;> simp

theorem all_strip (θ : Nat → Term) (es : List (Pat × Term)) :
    All g ρ (es.map fun p => (p.1, (p.2.sub θ).strip)) ↔ All g ρ (es.map fun p => (p.1, p.2.sub θ)) := by
  constructor <;> intro h q hq <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  · exact (hasType_strip _ _).mp (h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · exact (hasType_strip _ _).mpr (h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem call_ok {sigs} (hd : declOk g sigs = true) (θ : Nat → Term) (Γ Γ' : Env) (sp l as)
    (h : flow.call g sigs Γ (.node sp l as) = .ok Γ')
    (hp : Post g sigs ((Term.node sp l as).sub θ).strip) (hΓ : EnvOk g ρ θ Γ) :
    EnvOk g ρ θ Γ' := by
  simp only [flow.call] at h
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i s hs
  obtain ⟨_, hin, hout⟩ := bind_ok h
  generalize (List.foldl (fun σ p => infer g Γ σ p.1 p.2) ([] : Inst) (pick s.args true as)).fn = σ
    at hin hout
  have e : ((Term.node sp l as).sub θ).strip = .node none l (as.map fun a => (a.sub θ).strip) := by
    simp [sub, strip, Function.comp_def]
  rw [e, post_pred (Bool.not_eq_true _ ▸ hb) none _ (by simp)] at hp
  -- 呼ばれる側の型変数は、当てはめた型で解釈する
  have ins : All g (fun a u => HasType g ρ (σ a) u)
      (pick s.args true (as.map fun a => (a.sub θ).strip)) := by
    rw [pick_map, all_strip]
    intro q hq
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
    have := has_sound Γ θ hΓ p.2 _ (requireHas_ok (forM_ok hin p hp'))
    exact this.unsubst σ (declOk_alts hd) p.1 rfl
  have outs := hp _ s (by simpa using hs) ins
  rw [pick_map, all_strip] at outs
  refine bindAll_sound hout (fun q hq => ?_) hΓ
  simp only [List.map_map, List.mem_map, Function.comp] at hq
  obtain ⟨p, hp', rfl⟩ := hq
  exact (outs _ (List.mem_map.mpr ⟨p, hp', rfl⟩)).subst σ (declOk_alts hd) fun _ _ h => h

theorem flow_sound {sigs} (hd : declOk g sigs = true) (θ : Nat → Term) (b : Term) : ∀ Γ Γ',
    flow g sigs Γ b = .ok Γ' → Post g sigs (b.sub θ).strip → EnvOk g ρ θ Γ → EnvOk g ρ θ Γ' := by
  induction b using Prolog.Term.induct' with
  | var n => intro Γ Γ' h; simp [flow] at h
  | node sp l as ih =>
    intro Γ Γ' h hp hΓ
    unfold flow at h
    split at h
    · cases h
    · -- かつ
      rename_i sp' a b e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨Γ1, h1, h2⟩ := bind_ok h
      exact ih b (by simp) _ _ h2 hp.2 (ih a (by simp) _ _ h1 hp.1 hΓ)
    · -- または
      rename_i a b e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨x, h1, h2⟩ := bind_ok h
      obtain ⟨y, h3, h4⟩ := bind_ok h2
      cases h4
      exact join_sound (hp.imp (fun p => ih a (by simp) _ _ h1 p hΓ)
        (fun p => ih b (by simp) _ _ h3 p hΓ))
    · -- 単一化
      rename_i a b e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      have eqv : ∀ T, HasType g ρ T (a.sub θ) ↔ HasType g ρ T (b.sub θ) := by
        intro T
        have s : (a.sub θ).strip = (b.sub θ).strip := by
          rwa [strip_strip, strip_strip] at hp
        rw [← hasType_strip T (a.sub θ), s, hasType_strip]
      cases ha : synth g Γ a with
      | some T =>
        rw [ha] at h
        exact bind_sound θ b _ _ _ h ((eqv T).mp (synth_sound Γ θ hΓ a T ha)) hΓ
      | none =>
        rw [ha] at h
        cases hb : synth g Γ b with
        | some T =>
          rw [hb] at h
          exact bind_sound θ a _ _ _ h ((eqv T).mpr (synth_sound Γ θ hΓ b T hb)) hΓ
        | none => rw [hb] at h; cases h
    · -- is
      rename_i a ex e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨_, _, h⟩ := bind_ok h
      cases a with
      | var x =>
        obtain ⟨n, hn⟩ := hp
        refine bind_sound θ _ _ _ _ h ?_ hΓ
        have hg := declOk_int hd
        rw [← hasType_strip]
        have e : ((Term.var x).sub θ).strip = Prolog.int n := by
          rw [strip_strip] at hn
          simpa [Prolog.int, strip] using hn
        rw [e]
        exact .num n hg
      | node =>
        obtain ⟨_, _, h⟩ := bind_ok h
        cases h
        exact hΓ
    · -- 条件分岐
      rename_i c t el e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨Γc, h1, h2⟩ := bind_ok h
      obtain ⟨x, h3, h4⟩ := bind_ok h2
      obtain ⟨y, h5, h6⟩ := bind_ok h4
      cases h6
      refine join_sound (hp.imp (fun p => ?_) (fun p => ih el (by simp) _ _ h5 p hΓ))
      exact ih t (by simp) _ _ h3 p.2 (ih c (by simp) _ _ h1 p.1 hΓ)
    · -- integer
      rename_i a e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨_, _, h⟩ := bind_ok h
      cases a with
      | var x =>
        cases h
        have hg := declOk_int hd
        refine hΓ.cons ((hasType_strip _ _).mp ?_)
        simp only [sub] at hp
        unfold toInt? at hp
        split at hp
        · rename_i sp2 n e2
          rw [e2]
          exact .int hg hp
        · simp at hp
      | node =>
        cases h
        exact hΓ
    · -- atom
      rename_i a e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨_, _, h⟩ := bind_ok h
      cases a with
      | var x =>
        cases h
        have hg := declOk_atom hd
        refine hΓ.cons ((hasType_strip _ _).mp ?_)
        simp only [sub] at hp
        unfold isAtom at hp
        split at hp
        · rename_i sp2 n e2
          rw [e2]
          exact .atom hg hp
        · simp at hp
      | node =>
        cases h
        exact hΓ
    · -- その他
      rename_i sp' l' as' _ _ _ _ _ _ _ e
      injection e with e0 e1 e2
      subst e0 e1 e2
      simp only at h
      split at h
      · cases h; exact hΓ
      · cases h; exact hΓ
      · cases h; exact hΓ
      · cases h; exact hΓ
      · obtain ⟨_, _, h⟩ := bind_ok h
        cases h; exact hΓ
      · obtain ⟨_, _, h⟩ := bind_ok h
        cases h; exact hΓ
      · split at h
        · exact call_ok hd θ _ _ _ _ _ h hp hΓ
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
        · split at h
          · split at h
            · obtain ⟨_, _, h⟩ := bind_ok h
              cases h; exact hΓ
            · exact call_ok hd θ _ _ _ _ _ h hp hΓ
          · exact call_ok hd θ _ _ _ _ _ h hp hΓ

/-- 組み込みの形のゴールは、型の宣言の対象にならない。 -/
theorem post_builtin {sigs l} {args : List Term} (hd : declOk g sigs = true)
    (hb : isBuiltin (.node none l (List.replicate args.length (.var 0))) = true) :
    Call g sigs l args := by
  intro _ s hs
  rw [findSig_builtin hd hs] at hb
  cases hb

theorem derives_post {sigs P} (hd : declOk g sigs = true)
    (hP : ∀ c ∈ P, checkClause g sigs c = .ok ()) {h : Term} (d : Derives P h) :
    Post g sigs h.strip := by
  induction d with
  | @clause c ρv hc _ ih =>
    have ck := hP c hc
    unfold checkClause at ck
    cases hh : c.head with
    | var => rw [hh] at ck; cases ck
    | node sp l as =>
    rw [hh] at ck
    simp only at ck
    split at ck
    · cases ck
    rename_i hb
    cases hs : findSig sigs l as.length with
    | none => rw [hs] at ck; cases ck
    | some s =>
    rw [hs] at ck
    obtain ⟨Γ1, h1, ck⟩ := bind_ok ck
    obtain ⟨Γ2, h2, h3⟩ := bind_ok ck
    have hb' : isBuiltin (.node sp l as) = false := by simpa using hb
    have e : ((Term.node sp l as).sub ρv).strip = .node none l (as.map fun a => (a.sub ρv).strip) := by
      simp [sub, strip, Function.comp_def]
    rw [e, post_pred hb' none _ (by simp)]
    intro ρ s' hs' hin
    have : s' = s := by
      rw [List.length_map, hs] at hs'
      exact (Option.some.inj hs').symm
    subst this
    rw [pick_map, all_strip] at hin
    have e1 : EnvOk g ρ ρv Γ1 := bindAll_sound h1 hin (by intro p hp; cases hp)
    have e2 : EnvOk g ρ ρv Γ2 :=
      foldlM_inv (P := EnvOk g ρ ρv) _ _ _
        (fun b hb a a' hf ha => flow_sound hd ρv b a a' hf (ih b hb) ha) h2 e1
    rw [pick_map, all_strip]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact has_sound Γ2 ρv e2 p.2 _ (requireHas_ok (forM_ok h3 p hp))
  | truth =>
    simp only [strip, List.map_nil, Post]
    exact post_builtin hd (by simp [isBuiltin, classify])
  | conj _ _ iha ihb =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact ⟨iha, ihb⟩
  | inl _ ih =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inl ih
  | inr _ ih =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inr ih
  | eq h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    rw [h]
  | neq =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact post_builtin (args := [_, _]) hd (by simp [isBuiltin, classify])
  | is _ h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact ⟨_, by rw [strip_strip]; exact h⟩
  | @cmp sp m f a b x y hm =>
    have : m = "_<_" ∨ m = "_>_" ∨ m = "_<=_" ∨ m = "_>=_" ∨ m = "_=:=_" ∨ m = "_=\\=_" := by
      unfold Prolog.compare? at hm
      split at hm <;> simp_all
    simp only [strip, List.map_cons, List.map_nil]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold Post
      exact post_builtin (args := [a.strip, b.strip]) hd
        (by simp [isBuiltin, classify, Prolog.compare?])
  | @isInt sp a n h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    unfold toInt? at h
    split at h
    · simpa [strip, toInt?] using Option.isSome_of_eq_some h
    · simp at h
  | @isAtom sp a h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    unfold isAtom at h
    split at h
    · simpa [strip, isAtom] using h
    · simp at h
  | cut =>
    simp only [strip, List.map_nil, Post]
    exact post_builtin hd (by simp [isBuiltin, classify])
  | naf =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact post_builtin (args := [_]) hd (by simp [isBuiltin, classify])
  | same =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact post_builtin (args := [_, _]) hd (by simp [isBuiltin, classify])
  | iteThen _ _ ihc iht =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inl ⟨ihc, iht⟩
  | iteElse _ ih =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inr ih
  | @extra t h =>
    cases t with
    | var => simp [strip, Post]
    | node sp l as =>
      cases l with
      | sym n =>
        simp only [isExtra, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq,
          List.not_mem_nil, or_false, Bool.and_eq_true, beq_iff_eq] at h
        have hb : isBuiltin (.node none (.sym n)
            (List.replicate (as.map strip).length (.var 0))) = true := by
          rcases h with (⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ |
            ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩) | ⟨rfl, hl⟩
          all_goals
            rcases as with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, r⟩⟩⟩⟩ <;>
              first
                | (simp at hl; done)
                | (simp [isBuiltin, classify, List.replicate_succ]; done)
                | (simp [isBuiltin, classify, List.replicate_succ] at hl ⊢; omega)
        have hi : n ≠ "integer" ∧ n ≠ "atom" := by
          constructor <;> intro e <;> subst e <;> simp at h
        simp only [strip]
        unfold Post
        split
        all_goals first
          | (intro s hs; injections; subst_vars; exact post_builtin hd hb s hs)
          | (exfalso; injections; try simp_all)
      | mix n =>
        match as, h with
        | [a, b], h =>
          simp only [isExtra, beq_iff_eq] at h
          subst h
          simp only [strip, List.map_cons, List.map_nil, Post]
          exact post_builtin (args := [_, _]) hd (by simp [isBuiltin, classify])
      | rule => simp [isExtra] at h
  | congr h _ ih => rw [← h]; exact ih

/-! ## まとめ -/

/-- すべての節が型検査を通っている。 -/
structure WellTyped (g : Grammar) (sigs : List Sig) (P : Prolog.Program) : Prop where
  decl : declOk g sigs = true
  clauses : ∀ c ∈ P, checkClause g sigs c = .ok ()

/-- 型の付いたプログラムで導けた述語は、型変数をどう解釈しても、
入力が型に合えば出力も型に合う。 -/
theorem call_sound {sigs P sp l args s} (w : WellTyped g sigs P)
    (d : Derives P (.node sp l args)) (hb : isBuiltin (.node sp l args) = false)
    (hs : findSig sigs l args.length = some s)
    (ρ : String → Term → Prop) (hin : All g ρ (pick s.args true args)) :
    All g ρ (pick s.args false args) := by
  have p := derives_post w.decl w.clauses d
  have e : (Term.node sp l args).strip = .node none l (args.map strip) := by simp [strip]
  rw [e, post_pred hb none _ (by simp)] at p
  have st : ∀ es : List (Pat × Term),
      All g ρ (es.map fun p => (p.1, p.2.strip)) ↔ All g ρ es := by
    intro es
    have := all_strip (g := g) (ρ := ρ) .var es
    simpa only [Prolog.sub_var, List.map_id'] using this
  have := p ρ s (by simpa using hs) (by rw [pick_map, st]; exact hin)
  rwa [pick_map, st] at this

/-- 型の付いた問い合わせが導ければ、検査で分かった型を、変数の値が持つ。 -/
theorem query_sound {sigs P goal Γ} (w : WellTyped g sigs P)
    (ck : flow g sigs [] goal = .ok Γ) (θ : Nat → Term) (d : Derives P (goal.sub θ))
    (ρ : String → Term → Prop) : EnvOk g ρ θ Γ :=
  flow_sound w.decl θ goal [] Γ ck (derives_post w.decl w.clauses d)
    (by intro p hp; cases hp)

/-- 実行系が返した答えにも、`call_sound` が当てはまる。 -/
theorem answer_sound {sigs P sp l args s} (w : WellTyped g sigs P)
    (nvars : Nat) (goal : Term) (limit fuel : Nat) (tracing : Bool) (vals : List Term)
    (h : Prolog.Event.answer (.node sp l args) vals false ∈
      (Prolog.solve P nvars goal limit fuel tracing).events)
    (hb : isBuiltin (.node sp l args) = false) (hs : findSig sigs l args.length = some s)
    (ρ : String → Term → Prop) (hin : All g ρ (pick s.args true args)) :
    All g ρ (pick s.args false args) :=
  call_sound w (Prolog.solve_sound P nvars goal limit fuel tracing _ vals h) hb hs ρ hin

end Poly
