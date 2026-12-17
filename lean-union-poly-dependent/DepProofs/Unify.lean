import Dep
import PrologProofs.Sound

/-!
# 単一化の完全性

方程式に解 `θ` があれば、`unifyList` は失敗せず、返す置き換えは `θ` より一般的。
「この場合は起こらない」と判断して飛ばすのが正しいことに使う。
-/
namespace Dep
open Prolog (Term UResult unifyList Subst)
open Prolog.Term (strip sub single)

def tsize : Term → Nat
  | .var _ => 1
  | .node _ _ as => 1 + (as.map tsize).sum

theorem vars_node (sp l) (as : List Term) : (Term.node sp l as).vars = as.flatMap Term.vars := by
  simp [Term.vars, List.flatMap_subtype]

theorem tsize_strip (t : Term) : tsize t.strip = tsize t := by
  induction t using Prolog.Term.induct' with
  | var => simp [strip]
  | node sp l as ih =>
    simp only [strip, tsize, List.map_map]
    congr 2
    exact List.map_congr_left fun a ha => ih a ha

theorem le_sum_of_mem' {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | y :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_of_mem' h; simp; omega

theorem tsize_var_le (θ : Nat → Term) (t : Term) (x : Nat) (h : x ∈ t.vars) :
    tsize (θ x) ≤ tsize (t.sub θ) := by
  induction t using Prolog.Term.induct' with
  | var n => simp [Term.vars] at h; subst h; simp [sub]
  | node sp l as ih =>
    rw [vars_node] at h
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
    have h1 := ih a ha hx
    have h2 : tsize (a.sub θ) ≤ ((as.map (sub θ)).map tsize).sum :=
      le_sum_of_mem' (List.mem_map_of_mem (List.mem_map_of_mem ha))
    simp only [sub, tsize]
    omega

theorem occurs_mem (x : Nat) (t : Term) : t.occurs x = true → x ∈ t.vars := by
  induction t using Prolog.Term.induct' with
  | var n => intro h; simp [Term.occurs] at h; simp [Term.vars, h]
  | node sp l as ih =>
    intro h
    simp only [Term.occurs, List.any_eq_true] at h
    obtain ⟨⟨a, ha⟩, _, h⟩ := h
    rw [vars_node]
    exact List.mem_flatMap.mpr ⟨a, ha, ih a ha h⟩

/-- `θ` が方程式をすべて解く（位置は無視）。 -/
def Unifies (θ : Nat → Term) (eqs : List (Term × Term)) : Prop :=
  ∀ e ∈ eqs, (e.1.sub θ).strip = (e.2.sub θ).strip

/-- `σ` は `θ` より一般的。 -/
def MoreGeneral (θ : Nat → Term) (σ : Subst) : Prop :=
  ∀ x, (θ x).strip = ((σ.apply (.var x)).sub θ).strip

theorem absorb {θ σ} (h : MoreGeneral θ σ) (u : Term) :
    ((σ.apply u).sub θ).strip = (u.sub θ).strip := by
  rw [Prolog.apply_eq_sub, Prolog.sub_sub]
  simp only [Prolog.strip_sub]
  congr 1
  funext n
  rw [h n, Prolog.strip_sub]

theorem sub_single {θ : Nat → Term} {x : Nat} {u : Term} (h : (θ x).strip = (u.sub θ).strip)
    (t : Term) : ((single x u t).sub θ).strip = (t.sub θ).strip := by
  rw [Prolog.single_eq_sub, Prolog.sub_sub]
  simp only [Prolog.strip_sub]
  congr 1
  funext n
  by_cases e : n = x
  · subst e; simp only [↓reduceIte]; rw [← Prolog.strip_sub]; exact h.symm
  · simp [e, sub, strip]

/-- 変数 `x` を `u` にする手順。 -/
private theorem bind_complete {fuel x u eqs θ} (hx : (θ x).strip = (u.sub θ).strip)
    (hne : u.occurs x = false) (he : Unifies θ eqs)
    (ih : ∀ eqs', Unifies θ eqs' → unifyList fuel eqs' ≠ .fail ∧
      ∀ σ, unifyList fuel eqs' = .ok σ → MoreGeneral θ σ) :
    let r := if u.occurs x = true then UResult.fail else
      match unifyList fuel (eqs.map fun (a, b) => (single x u a, single x u b)) with
      | .ok σ => .ok ((x, u) :: σ)
      | r => r
    r ≠ .fail ∧ ∀ σ, r = .ok σ → MoreGeneral θ σ := by
  have he' : Unifies θ (eqs.map fun (a, b) => (single x u a, single x u b)) := by
    intro e hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
    simp only [sub_single hx]
    exact he _ hab
  obtain ⟨h1, h2⟩ := ih _ he'
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases hr : unifyList fuel (eqs.map fun (a, b) => (single x u a, single x u b)) with
  | fail => exact absurd hr h1
  | outOfFuel => simp
  | ok σ =>
    refine ⟨by simp, fun σ' e => ?_⟩
    injection e with e
    subst e
    intro y
    have mg := h2 σ hr
    show (θ y).strip = ((σ.apply (single x u (.var y))).sub θ).strip
    rw [absorb mg, sub_single hx]
    simp only [sub]

private theorem occurs_false {θ : Nat → Term} {x : Nat} {u : Term}
    (hx : (θ x).strip = (u.sub θ).strip) (hu : u ≠ .var x) : u.occurs x = false := by
  cases hc : u.occurs x with
  | false => rfl
  | true =>
    exfalso
    cases u with
    | var n =>
      simp [Term.occurs] at hc
      exact hu (by rw [hc])
    | node sp l as =>
      have hm := occurs_mem _ _ hc
      rw [vars_node] at hm
      obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
      have h1 := tsize_var_le θ a x hm
      have h2 : tsize (a.sub θ) ≤ ((as.map (sub θ)).map tsize).sum :=
        le_sum_of_mem' (List.mem_map_of_mem (List.mem_map_of_mem ha))
      have h3 := congrArg tsize hx
      rw [tsize_strip, tsize_strip] at h3
      simp only [sub, tsize] at h3
      omega

theorem unify_complete (θ : Nat → Term) : ∀ fuel eqs, Unifies θ eqs →
    unifyList fuel eqs ≠ .fail ∧ ∀ σ, unifyList fuel eqs = .ok σ → MoreGeneral θ σ := by
  intro fuel
  induction fuel with
  | zero => intro eqs _; simp [unifyList]
  | succ fuel ih =>
    intro eqs h
    cases eqs with
    | nil =>
      refine ⟨by simp [unifyList], fun σ e => ?_⟩
      simp only [unifyList, UResult.ok.injEq] at e
      subst e
      intro x
      simp [Subst.apply, sub]
    | cons e eqs =>
      obtain ⟨s, t⟩ := e
      have h0 : (s.sub θ).strip = (t.sub θ).strip := h (s, t) (by simp)
      have ht : Unifies θ eqs := fun e he => h e (List.mem_cons_of_mem _ he)
      cases s with
      | var x =>
        cases t with
        | var y =>
          by_cases e : x = y
          · subst e
            simpa only [unifyList, ↓reduceIte] using ih eqs ht
          · simp only [unifyList, e, ↓reduceIte]
            have hu : (Term.var y).occurs x = false := by
              simp [Term.occurs, Ne.symm e]
            exact bind_complete (by simpa [sub] using h0) hu ht ih
        | node sp l bs =>
          simp only [unifyList]
          have hx : (θ x).strip = ((Term.node sp l bs).sub θ).strip := by simpa [sub] using h0
          exact bind_complete hx (occurs_false hx (by simp)) ht ih
      | node sp l as =>
        cases t with
        | var y =>
          simp only [unifyList]
          have hx : (θ y).strip = ((Term.node sp l as).sub θ).strip := by
            simpa [sub] using h0.symm
          exact bind_complete hx (occurs_false hx (by simp)) ht ih
        | node sp' l' bs =>
          simp only [sub, strip, Term.node.injEq, true_and, List.map_map] at h0
          obtain ⟨hl, ha⟩ := h0
          have hlen : as.length = bs.length := by simpa using congrArg List.length ha
          simp only [unifyList, hl, hlen, and_self, ↓reduceIte]
          refine ih _ fun e he => ?_
          rcases List.mem_append.mp he with he | he
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
            simp only [List.length_zip, Nat.lt_min] at hi
            have := congrArg (·[i]?) ha
            simp only [List.getElem?_map, List.getElem?_eq_getElem hi.1,
              List.getElem?_eq_getElem hi.2, Option.map_some, Option.some.injEq,
              Function.comp_apply] at this
            simpa only [List.getElem_zip] using this
          · exact ht e he

end Dep
