import PolyProofs.Sound
import Poly.Cover

/-!
# 網羅性の検査の健全性

`total_sound`: 検査を通った述語は、型に合うどんな入力にも、頭が合う節がある。
-/
namespace Poly
open Mixfix (Label)
open Prolog (Term Clause Program)
open Prolog.Term (strip sub)

variable {g : Grammar} {ρ : String → Term → Prop}

/-- 形 `p` に、値 `v` が合う（変数の繰り返しは見ない）。 -/
inductive Matches : Term → Term → Prop where
  | var {x v} : Matches (.var x) v
  | node {sp sp' l ps vs} : ps.length = vs.length → (∀ q ∈ ps.zip vs, Matches q.1 q.2) →
      Matches (.node sp l ps) (.node sp' l vs)

inductive AllMatch : List Term → List Term → Prop where
  | nil : AllMatch [] []
  | cons {p v ps vs} : Matches p v → AllMatch ps vs → AllMatch (p :: ps) (v :: vs)

/-- 値の組が、型の組に入る。 -/
inductive TypedList (g : Grammar) (ρ : String → Term → Prop) : List Pat → List Term → Prop where
  | nil : TypedList g ρ [] []
  | cons {T v Ts vs} : HasType g ρ T v → TypedList g ρ Ts vs → TypedList g ρ (T :: Ts) (v :: vs)

theorem AllMatch.of_zip : ∀ {ps vs : List Term}, ps.length = vs.length →
    (∀ q ∈ ps.zip vs, Matches q.1 q.2) → AllMatch ps vs
  | [], [], _, _ => .nil
  | p :: ps, v :: vs, h, m =>
    .cons (m (p, v) (by simp)) (of_zip (by simpa using h) fun q hq => m q (by simp [hq]))

theorem AllMatch.zip {ps vs} (h : AllMatch ps vs) :
    ps.length = vs.length ∧ ∀ q ∈ ps.zip vs, Matches q.1 q.2 := by
  induction h with
  | nil => simp
  | cons m _ ih =>
    refine ⟨by simp [ih.1], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact m
    · exact ih.2 q hq

theorem AllMatch.split : ∀ {a c b d : List Term}, AllMatch (a ++ b) (c ++ d) → a.length = c.length →
    AllMatch a c ∧ AllMatch b d
  | [], [], _, _, h, _ => ⟨.nil, h⟩
  | _ :: a, _ :: c, _, _, .cons m h, e =>
    have r := split (a := a) (c := c) h (by simpa using e)
    ⟨.cons m r.1, r.2⟩

theorem TypedList.of_zip : ∀ {Ts : List Pat} {vs : List Term} {Us : List Pat} {ws : List Term},
    Ts.length = vs.length → (∀ p ∈ Ts.zip vs, HasType g ρ p.1 p.2) → TypedList g ρ Us ws →
    TypedList g ρ (Ts ++ Us) (vs ++ ws)
  | [], [], _, _, _, _, r => r
  | T :: Ts, v :: vs, _, _, h, m, r =>
    .cons (m (T, v) (by simp)) (of_zip (by simpa using h) (fun p hp => m p (by simp [hp])) r)

theorem tails_mem {rows r} (h : r ∈ tails rows) : ∃ x, (.var x :: r) ∈ rows := by
  unfold tails at h
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp h
  split at e
  · cases e; exact ⟨_, ha⟩
  · cases e

theorem tails_case {rows : List (List Term)} {v vs}
    (h : ∃ r ∈ tails rows, AllMatch r vs) : ∃ r ∈ rows, AllMatch r (v :: vs) := by
  obtain ⟨r, hr, m⟩ := h
  obtain ⟨x, hx⟩ := tails_mem hr
  exact ⟨_, hx, .cons .var m⟩

theorem cover_sound : ∀ (fuel : Nat) (Ts : List Pat) (rows : List (List Term)),
    cover g fuel Ts rows = none → ∀ vs, TypedList g ρ Ts vs → ∃ r ∈ rows, AllMatch r vs := by
  intro fuel Ts rows
  induction fuel, Ts, rows using cover.induct g with
  | case1 fuel rows h =>
    intro _ vs ht
    cases ht
    obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h
    rw [List.isEmpty_iff] at e
    subst e
    exact ⟨_, hr, .nil⟩
  | case2 fuel rows h =>
    intro e
    rw [cover, if_neg h] at e
    cases e
  | case3 _ T Ts =>
    intro e
    simp [cover] at e
  | case4 rows fuel T Ts allVar ih =>
    intro e vs ht
    cases ht with
    | cons _ ht =>
      rw [cover, if_pos allVar, Option.map_eq_none_iff] at e
      exact tails_case (ih e _ ht)
  | case5 rows fuel T Ts allVar hS =>
    intro e
    rw [cover, if_neg allVar, hS] at e
    cases e
  | case6 rows fuel T Ts allVar S hS ihNode ihOther =>
    intro e vs ht
    cases ht with
    | @cons _ v _ vs hv ht =>
      rw [cover, if_neg allVar, hS] at e
      simp only [List.findSome?_eq_none_iff] at e
      obtain ⟨s, hs, fit⟩ := shapes_complete hv _ _ hS
      have es := e s hs
      cases s with
      | node l As =>
        obtain ⟨_, sp, us, rfl, hlen, typed⟩ := fit
        simp only [Option.map_eq_none_iff] at es
        obtain ⟨r, hr, m⟩ := ihNode l As es _ (.of_zip hlen typed ht)
        unfold spec at hr
        obtain ⟨a, ha, ea⟩ := List.mem_filterMap.mp hr
        split at ea
        · cases ea
          have := m.split (by simp [hlen])
          exact ⟨_, ha, .cons .var this.2⟩
        · split at ea
          case isFalse => cases ea
          rename_i c
          cases ea
          obtain ⟨rfl, n⟩ := c
          have := m.split (n.trans hlen)
          exact ⟨_, ha, .cons (.node this.1.zip.1 this.1.zip.2) this.2⟩
        · cases ea
      | int =>
        simp only [Option.map_eq_none_iff] at es
        exact tails_case (ihOther es _ ht)
      | atom =>
        simp only [Option.map_eq_none_iff] at es
        exact tails_case (ihOther es _ ht)
      | tvar a =>
        simp only [Option.map_eq_none_iff] at es
        exact tails_case (ihOther es _ ht)

/-! ## 変数が 1 回ずつなら、置き換えがある -/

theorem sub_ext_on {θ θ' : Nat → Term} (t : Term) (h : ∀ x ∈ t.vars, θ x = θ' x) :
    t.sub θ = t.sub θ' := by
  induction t using Prolog.Term.induct' with
  | var x => simpa [sub] using h x (by simp [Term.vars])
  | node sp l as ih =>
    simp only [sub, Term.node.injEq, true_and]
    refine List.map_congr_left fun a m => ih a m fun x hx => h x ?_
    rw [Term.vars]
    simpa using ⟨a, m, hx⟩

/-- 変数が重ならない形の列は、置き換えをまとめられる。 -/
theorem combine : ∀ (ps vs : List Term), ps.length = vs.length →
    (∀ q ∈ ps.zip vs, q.1.vars.Nodup → ∃ θ, (q.1.sub θ).strip = q.2.strip) →
    (ps.flatMap Term.vars).Nodup →
    ∃ θ, ps.map (fun p => (p.sub θ).strip) = vs.map strip
  | [], [], _, _, _ => ⟨fun x => .var x, rfl⟩
  | p :: ps, v :: vs, len, each, nd => by
    rw [List.flatMap_cons, List.nodup_append] at nd
    obtain ⟨np, nps, disj⟩ := nd
    obtain ⟨θ1, h1⟩ := each (p, v) (by simp) np
    obtain ⟨θ2, h2⟩ := combine ps vs (by simpa using len) (fun q hq => each q (by simp [hq])) nps
    refine ⟨fun x => if x ∈ p.vars then θ1 x else θ2 x, ?_⟩
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · rw [sub_ext_on (θ' := θ1) p fun x hx => by simp [hx]]
      exact h1
    · rw [← h2]
      refine List.map_congr_left fun q hq => congrArg strip (sub_ext_on q fun x hx => ?_)
      have : x ∉ p.vars := fun hp =>
        disj x hp x (List.mem_flatMap.mpr ⟨q, hq, hx⟩) rfl
      simp [this]

theorem Matches.subst (p : Term) : ∀ v, Matches p v → p.vars.Nodup →
    ∃ θ, (p.sub θ).strip = v.strip := by
  induction p using Prolog.Term.induct' with
  | var x => exact fun v _ _ => ⟨fun _ => v, by simp [sub]⟩
  | node sp l as ih =>
    intro v m nd
    cases m with
    | @node _ sp' _ _ vs len each =>
      rw [Term.vars] at nd
      have nd' : (as.flatMap Term.vars).Nodup := by
        simpa [List.flatMap_subtype, List.unattach_attach] using nd
      obtain ⟨θ, h⟩ := combine as vs len
        (fun q hq nq => ih q.1 (List.of_mem_zip hq).1 q.2 (each q hq) nq) nd'
      refine ⟨θ, ?_⟩
      simp only [sub, strip, List.map_map, Term.node.injEq, true_and]
      exact h

/-- 網羅性の検査を通った述語は、型に合うどんな入力にも、頭が合う節がある。 -/
theorem total_sound (s : Sig) (P : Program) (h : missing g s P = none)
    (vs : List Term) (ht : TypedList g ρ (inputTypes s) vs) :
    ∃ c ∈ P, ∃ sp as, c.head = .node sp s.label as ∧ as.length = s.args.length ∧
      ∃ θ, (pick s.args true as).map (fun p => (p.2.sub θ).strip) = vs.map strip := by
  obtain ⟨r, hr, m⟩ := cover_sound 1000 _ _ h vs ht
  unfold rowsOf at hr
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp hr
  split at e
  case h_2 => cases e
  rename_i sp l as hhead
  split at e
  case isFalse => cases e
  rename_i hl
  obtain ⟨rfl, hlen⟩ := hl
  simp only at e
  split at e
  case isFalse => cases e
  rename_i nd
  cases e
  refine ⟨c, hc, sp, as, hhead, hlen, ?_⟩
  obtain ⟨θ, hθ⟩ := combine _ vs m.zip.1
    (fun q hq nq => Matches.subst q.1 q.2 (m.zip.2 q hq) nq) (of_decide_eq_true nd)
  exact ⟨θ, by simpa [List.map_map, Function.comp_def] using hθ⟩

end Poly
