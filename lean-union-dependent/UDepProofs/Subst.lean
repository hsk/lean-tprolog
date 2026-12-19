import UDepProofs.Sub

/-! # 置き換えの補題

開いた項（節の変数を含む項）に、閉じた値を置き換えた時の性質。 -/
namespace UDep.Sem
open Prolog (Term)

theorem sub_sub (σ θ : Nat → Term) : (t : Term) → (t.sub σ).sub θ = t.sub (fun v => (σ v).sub θ)
  | .var _ => by simp [Term.sub]
  | .node sp l as => by
    simp only [Term.sub, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact sub_sub σ θ a

/-- 位置を捨てる前に置き換えても、後に置き換えても、位置を捨てれば同じ。 -/
theorem strip_sub (θ : Nat → Term) : (t : Term) → (t.sub θ).strip = (t.strip.sub θ).strip
  | .var _ => by simp [Term.sub, Term.strip]
  | .node sp l as => by
    simp only [Term.sub, Term.strip, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact strip_sub θ a

theorem strip_eq_sub {a b : Term} (θ : Nat → Term) (h : a.strip = b.strip) :
    (a.sub θ).strip = (b.sub θ).strip := by
  rw [strip_sub θ a, strip_sub θ b, h]

theorem sub_congr {σ θ : Nat → Term} : (t : Term) → (∀ v ∈ t.vars, σ v = θ v) → t.sub σ = t.sub θ
  | .var x, h => by simpa [Term.sub, Term.vars] using h
  | .node sp l as, h => by
    simp only [Term.sub]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact sub_congr a fun v hv => h v (by simp only [Term.vars, List.mem_flatMap]; exact ⟨⟨a, ha⟩, by simp, hv⟩)

/-- 型の形の、中の項を置き換える。 -/
def _root_.UDep.Shape.subst (θ : Nat → Term) : Shape → Shape
  | .union a b => .union (a.sub θ) (b.sub θ)
  | .inter a b => .inter (a.sub θ) (b.sub θ)
  | .top => .top
  | .bot => .bot
  | .data d as => .data d (as.map (·.sub θ))
  | .fam f as => .fam f (as.map (·.sub θ))
  | .con l as => .con l (as.map (·.sub θ))
  | .var x => .var x

/-- 変数でない型は、置き換えても形が変わらない。 -/
theorem shape_sub (env : Env) (θ : Nat → Term) (sp : Option Mixfix.Span) (l : Mixfix.Label)
    (as : List Term) :
    shape env ((Term.node sp l as).sub θ) = (shape env (.node sp l as)).subst θ := by
  simp only [Term.sub]
  rcases l with n | s | s
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [shape, Shape.subst, List.map, List.length_map] <;>
    split <;> split <;> simp_all <;> (repeat' split) <;> (try simp_all)
  · by_cases h1 : s = "_|_"
    · subst h1
      rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, Shape.subst]
    · by_cases h2 : s = "_&_"
      · subst h2
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, Shape.subst]
      · have key : ∀ xs, shape env (.node sp (.mix s) xs) = .con (.mix s) xs := by
          intro xs
          rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, h1, h2]
        rw [key, key]; rfl
  · simp [shape, Shape.subst]

theorem shape_subst_of {env : Env} {θ : Nat → Term} {T : Term} {s : Shape}
    (h : shape env T = s) (hv : ∀ x, s ≠ .var x) : shape env (T.sub θ) = s.subst θ := by
  cases T with
  | var x => simp [shape] at h; exact absurd h.symm (hv x)
  | node sp l as => rw [shape_sub, h]

theorem shape_data {env : Env} {T : Term} {d : DataDef} {us : List Term}
    (h : shape env T = .data d us) : d ∈ env.datas ∧ d.params = us.length := by
  cases T with
  | var x => simp [shape] at h
  | node sp l as =>
    unfold shape at h
    split at h <;> try simp_all
    rename_i n _ _
    split at h
    · rename_i d' hd
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨List.mem_of_find?_eq_some hd, by simp_all⟩
      · simp at h
    · split at h <;> simp at h

theorem closed_sub {θ : Nat → Term} (hθ : ∀ v, closed (θ v)) : (t : Term) → closed (t.sub θ)
  | .var x => by simpa [Term.sub] using hθ x
  | .node sp l as => by
    simp only [closed, Term.sub, Term.ground, List.all_eq_true]
    intro ⟨a, ha⟩ _
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact closed_sub hθ b

/-- 値の型の定義が、引数の番号の外の変数を使わない。 -/
def WF (env : Env) : Prop :=
  ∀ d ∈ env.datas, ∀ v ∈ (mkUnion d.alts).vars, v < d.params

theorem unfold_sub {d : DataDef} {us : List Term} (θ : Nat → Term) (hlen : d.params = us.length)
    (hwf : ∀ v ∈ (mkUnion d.alts).vars, v < d.params) :
    unfold d (us.map (·.sub θ)) = (unfold d us).sub θ := by
  simp only [unfold]
  rw [sub_sub]
  apply sub_congr
  intro v hv
  have h := hwf v hv
  have h1 : v < us.length := by omega
  have h2 : v < (us.map (·.sub θ)).length := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]

/-- 部分型は、置き換えで保たれる（値の型の定義が `WF` なら）。 -/
theorem subD_subst {env : Env} (hwf : WF env) (θ : Nat → Term) {H A B} (d : SubD env H A B) :
    SubD env (H.map fun p => (p.1.sub θ, p.2.sub θ)) (A.sub θ) (B.sub θ) := by
  induction d with
  | hyp hm ha hb =>
    exact .hyp (List.mem_map_of_mem (f := fun p => (p.1.sub θ, p.2.sub θ)) hm)
      (strip_eq_sub θ ha) (strip_eq_sub θ hb)
  | refl e => exact .refl (strip_eq_sub θ e)
  | bot hs => exact .bot (by rw [shape_subst_of hs (by simp)]; rfl)
  | top hs => exact .top (by rw [shape_subst_of hs (by simp)]; rfl)
  | unionL hs _ _ ih1 ih2 => exact .unionL (shape_subst_of hs (by simp)) ih1 ih2
  | unionR1 hs _ ih => exact .unionR1 (shape_subst_of hs (by simp)) ih
  | unionR2 hs _ ih => exact .unionR2 (shape_subst_of hs (by simp)) ih
  | interL1 hs _ ih => exact .interL1 (shape_subst_of hs (by simp)) ih
  | interL2 hs _ ih => exact .interL2 (shape_subst_of hs (by simp)) ih
  | interR hs _ _ ih1 ih2 => exact .interR (shape_subst_of hs (by simp)) ih1 ih2
  | dataL hs _ ih =>
    obtain ⟨hd, hlen⟩ := shape_data hs
    refine .dataL (shape_subst_of hs (by simp)) ?_
    rw [unfold_sub θ hlen (hwf _ hd)]
    exact ih
  | dataR hs1 hs2 _ ih =>
    obtain ⟨hd, hlen⟩ := shape_data hs2
    refine .dataR (shape_subst_of hs1 (by simp)) (shape_subst_of hs2 (by simp)) ?_
    rw [unfold_sub θ hlen (hwf _ hd)]
    exact ih
  | con hs1 hs2 hlen _ ih =>
    refine .con (shape_subst_of hs1 (by simp)) (shape_subst_of hs2 (by simp)) (by simp [hlen]) ?_
    intro i h h'
    simp only [List.getElem_map]
    exact ih i (by simpa using h) (by simpa using h')
  | fam hs1 hs2 hst =>
    exact .fam (shape_subst_of hs1 (by simp)) (shape_subst_of hs2 (by simp)) (strip_eq_sub θ hst)

end UDep.Sem
