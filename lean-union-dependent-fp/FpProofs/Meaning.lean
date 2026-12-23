import Fp.Meaning

/-! # 等式の意味の性質

燃料を増やしても値は変わらないので、値は 1 つに決まる（`Ev.det`）。 -/
namespace Fp.Core
open Prolog (Term)

theorem evals_mono {g g' : CExp → Option Term} (h : ∀ e v, g e = some v → g' e = some v) :
    ∀ (es : Exps) ts, es.evals g = some ts → es.evals g' = some ts
  | .nil, ts, H => by simpa [Exps.evals] using H
  | .cons e es, ts, H => by
    simp only [Exps.evals] at H ⊢
    cases h1 : g e with
    | none => simp [h1] at H
    | some t =>
      cases h2 : es.evals g with
      | none => simp [h1, h2] at H
      | some us =>
        simp only [h1, h2] at H
        simp only [h e t h1, evals_mono h es us h2]
        exact H

theorem evalF_succ (E : Eqs) : ∀ n e v, evalF E n e = some v → evalF E (n + 1) e = some v := by
  intro n
  induction n with
  | zero => intro e v h; simp [evalF] at h
  | succ n ih =>
    intro e v h
    cases e with
    | var x => simp [evalF] at h
    | val t => simpa [evalF] using h
    | con l es =>
      rw [evalF] at h ⊢
      cases h1 : es.evals (evalF E n) with
      | none => simp [h1] at h
      | some ts => rw [evals_mono ih es ts h1]; rw [h1] at h; exact h
    | call f es =>
      rw [evalF] at h ⊢
      cases h1 : es.evals (evalF E n) with
      | none => simp [h1] at h
      | some ts =>
        rw [evals_mono ih es ts h1]; rw [h1] at h
        cases h2 : E.fn? f with
        | none => simp [h2] at h
        | some d =>
          simp only [h2] at h ⊢
          cases h3 : d.eqs.first (inT ts) with
          | none => simp [h3] at h
          | some b => simp only [h3, Option.bind_some] at h ⊢; exact ih b v h
    | case e as =>
      rw [evalF] at h ⊢
      cases h1 : evalF E n e with
      | none => simp [h1] at h
      | some t =>
        rw [ih e t h1]; rw [h1] at h
        simp only at h ⊢
        cases h3 : as.first t with
        | none => simp [h3] at h
        | some b => simp only [h3, Option.bind_some] at h ⊢; exact ih b v h

theorem evalF_mono {E : Eqs} {n m : Nat} (hnm : n ≤ m) {e v} (h : evalF E n e = some v) : evalF E m e = some v := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact evalF_succ E _ e v ih

/-- 式の値は 1 つに決まる。 -/
theorem Ev.det {E : Eqs} {e : CExp} {v w : Term} (h : Ev E e v) (h' : Ev E e w) : v = w := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  have a := evalF_mono (Nat.le_max_left n m) h
  have b := evalF_mono (Nat.le_max_right n m) h'
  exact Option.some.inj (a.symm.trans b)

/-! ## 式の形ごとの、値の決まり方 -/

def Evs (E : Eqs) (es : Exps) (ts : List Term) : Prop := ∃ n, es.evals (evalF E n) = some ts

theorem Evs.mono {E : Eqs} {n m : Nat} (hnm : n ≤ m) {es : Exps} {ts : List Term} (h : es.evals (evalF E n) = some ts) :
    es.evals (evalF E m) = some ts := evals_mono (fun _ _ => evalF_mono hnm) es ts h

theorem ev_val {E : Eqs} {t v : Term} : Ev E (.val t) v ↔ v = t := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => simp [evalF] at h
    | succ n => simpa [evalF, eq_comm] using h
  · rintro rfl; exact ⟨1, rfl⟩

theorem evs_nil {E : Eqs} {ts} : Evs E .nil ts ↔ ts = [] := by
  simp [Evs, Exps.evals, eq_comm]

theorem evs_cons {E : Eqs} {e es ts} : Evs E (.cons e es) ts ↔ ∃ t us, ts = t :: us ∧ Ev E e t ∧ Evs E es us := by
  constructor
  · rintro ⟨n, h⟩
    simp only [Exps.evals] at h
    cases h1 : evalF E n e with
    | none => simp [h1] at h
    | some t =>
      cases h2 : es.evals (evalF E n) with
      | none => simp [h1, h2] at h
      | some us =>
        simp only [h1, h2, Option.some.injEq] at h
        exact ⟨t, us, h.symm, ⟨n, h1⟩, ⟨n, h2⟩⟩
  · rintro ⟨t, us, rfl, ⟨n, h1⟩, ⟨m, h2⟩⟩
    refine ⟨max n m, ?_⟩
    simp only [Exps.evals, evalF_mono (Nat.le_max_left n m) h1, Evs.mono (Nat.le_max_right n m) h2]

theorem ev_con {E : Eqs} {l es v} : Ev E (.con l es) v ↔ ∃ ts, Evs E es ts ∧ v = .node none (.sym l) ts := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => simp [evalF] at h
    | succ n =>
      rw [evalF, Option.map_eq_some_iff] at h
      obtain ⟨ts, h, rfl⟩ := h
      exact ⟨ts, ⟨n, h⟩, rfl⟩
  · rintro ⟨ts, ⟨n, h⟩, rfl⟩
    exact ⟨n + 1, by rw [evalF, h]; rfl⟩

theorem ev_call {E : Eqs} {f es v} :
    Ev E (.call f es) v ↔ ∃ ts d b, Evs E es ts ∧ E.fn? f = some d ∧ d.eqs.first (inT ts) = some b ∧ Ev E b v := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => simp [evalF] at h
    | succ n =>
      rw [evalF] at h
      cases h1 : es.evals (evalF E n) with
      | none => simp [h1] at h
      | some ts =>
        cases h2 : E.fn? f with
        | none => simp [h1, h2] at h
        | some d =>
          simp only [h1, h2, Option.bind_eq_some_iff] at h
          obtain ⟨b, hb, h⟩ := h
          exact ⟨ts, d, b, ⟨n, h1⟩, rfl, hb, ⟨n, h⟩⟩
  · rintro ⟨ts, d, b, ⟨n, h1⟩, h2, h3, ⟨m, h4⟩⟩
    refine ⟨max n m + 1, ?_⟩
    rw [evalF, Evs.mono (Nat.le_max_left n m) h1, h2]
    simp only [h3, Option.bind_some, evalF_mono (Nat.le_max_right n m) h4]

theorem ev_case {E : Eqs} {e as v} :
    Ev E (.case e as) v ↔ ∃ t b, Ev E e t ∧ as.first t = some b ∧ Ev E b v := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => simp [evalF] at h
    | succ n =>
      rw [evalF] at h
      cases h1 : evalF E n e with
      | none => simp [h1] at h
      | some t =>
        simp only [h1, Option.bind_eq_some_iff] at h
        obtain ⟨b, hb, h⟩ := h
        exact ⟨t, b, ⟨n, h1⟩, hb, ⟨n, h⟩⟩
  · rintro ⟨t, b, ⟨n, h1⟩, h3, ⟨m, h4⟩⟩
    refine ⟨max n m + 1, ?_⟩
    rw [evalF, evalF_mono (Nat.le_max_left n m) h1]
    simp only [h3, Option.bind_some, evalF_mono (Nat.le_max_right n m) h4]

theorem evs_vals {E : Eqs} : ∀ (ts us : List Term), Evs E (vals ts) us ↔ us = ts
  | [], us => by simp [vals, evs_nil]
  | t :: ts, us => by
    simp only [vals, evs_cons, ev_val, evs_vals ts]
    constructor
    · rintro ⟨a, b, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨t, ts, rfl, rfl, rfl⟩

/-- 関数の値は、初めに合う等式の右辺の値。 -/
theorem app_iff {E : Eqs} {f ts v} :
    App E f ts v ↔ ∃ d b, E.fn? f = some d ∧ d.eqs.first (inT ts) = some b ∧ Ev E b v := by
  simp only [App, ev_call, evs_vals]
  constructor
  · rintro ⟨_, d, b, rfl, h⟩; exact ⟨d, b, h⟩
  · rintro ⟨d, b, h⟩; exact ⟨ts, d, b, rfl, h⟩

end Fp.Core
