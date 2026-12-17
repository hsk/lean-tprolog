import Dep
import PolyProofs.Sound

/-!
# 定理の健全性

検査を通った定理は、引数の型のどんな値についても、規則だけを使って導ける（`errors_sound`）。

証明の流れ:
1. 証明の項の型が合えば、判断の導出が作れる（`collect_ok`）
2. 網羅性の検査を通れば、どんな値もどれかの場合に合う（`missing_sound`）
3. 停止性の検査を通れば、値の大きさの帰納法が回る（`thm_holds`）
-/
namespace Dep
open Mixfix (Label Span)
open Poly (Pat Grammar Shape shapesOf HasType EnvOk All Fits)
open Prolog (Term Clause Program)
open Prolog.Term (strip sub)

/-! ## 仕様: 規則だけでの導出 -/

/-- 節（規則）だけを使って導ける。組み込み、カット、否定は使わない。 -/
inductive Proves (P : Program) : Term → Prop where
  | clause {c} (ρ : Nat → Term) : c ∈ P → (∀ b ∈ c.body, Proves P (b.sub ρ)) →
      Proves P (c.head.sub ρ)
  /-- 位置だけが違う判断は同じ。 -/
  | congr {a b} : a.strip = b.strip → Proves P a → Proves P b

/-- Prolog の意味（`Derives`）でも導ける。 -/
theorem Proves.derives {P t} (h : Proves P t) : Prolog.Derives P t := by
  induction h with
  | clause ρ hc _ ih => exact .clause ρ hc ih
  | congr e _ ih => exact .congr e ih

/-- 定理の中身: 型の合うどんな値についても、判断が導ける。 -/
def Holds (g : Grammar) (P : Program) (t : Thm) : Prop :=
  ∀ vals : List Term, vals.length = t.types.length →
    All g (fun _ _ => False) (t.types.zip vals) → Proves P (instGoal t vals)

/-- 定理の判断の形の条件。 -/
def Wf (t : Thm) : Prop := noRigid t.goal = true ∧ ∀ x ∈ t.goal.vars, x < t.types.length

/-! ## 置き換えの道具 -/

theorem vars_node (sp l) (as : List Term) : (Term.node sp l as).vars = as.flatMap Term.vars := by
  simp [Term.vars, List.flatMap_subtype]

theorem sub_congr {θ θ' : Nat → Term} (t : Term) (h : ∀ x ∈ t.vars, θ x = θ' x) :
    t.sub θ = t.sub θ' := by
  induction t using Prolog.Term.induct' with
  | var n => simpa [sub] using h n (by simp [Term.vars])
  | node sp l as ih =>
    simp only [sub, Term.node.injEq, true_and]
    refine List.map_congr_left fun a ha => ih a ha fun x hx => h x ?_
    rw [vars_node]; exact List.mem_flatMap.mpr ⟨a, ha, hx⟩

theorem noRigid_node {sp l as} (h : noRigid (.node sp l as) = true) :
    (∀ s, l ≠ .rule s) ∧ ∀ a ∈ as, noRigid a = true := by
  unfold noRigid at h
  split at h
  · rename_i e; cases e
  · simp at h
  · rename_i hr e
    injection e with _ e1 e2
    subst e1 e2
    refine ⟨fun s hs => hr s (by rw [hs]), fun a ha => ?_⟩
    rw [List.all_eq_true] at h
    exact h ⟨a, ha⟩ (List.mem_attach _ _)

/-- 固定した変数を、値に戻す。 -/
def unrig (θ : Nat → Term) : Term → Term
  | .var n => .var n
  | .node _ (.rule s) [] => θ s.length
  | .node sp l as => .node sp l (as.map (unrig θ))

theorem unrig_node {θ sp l as} (h : ∀ s, l = .rule s → as ≠ []) :
    unrig θ (.node sp l as) = .node sp l (as.map (unrig θ)) := by
  cases l with
  | rule s =>
    cases as with
    | nil => exact absurd rfl (h s rfl)
    | cons => simp [unrig]
  | sym => simp [unrig]
  | mix => simp [unrig]

theorem unrig_rig (θ n) : unrig θ (rig n) = θ n := by simp [rig, unrig]

theorem unrig_strip (θ : Nat → Term) (a : Term) :
    (unrig θ a).strip = (unrig (fun n => (θ n).strip) a.strip).strip := by
  induction a using Prolog.Term.induct' with
  | var n => simp [unrig, strip]
  | node sp l as ih =>
    by_cases h : (∃ s, l = .rule s) ∧ as = []
    · obtain ⟨⟨s, rfl⟩, rfl⟩ := h
      simp [unrig, strip, Poly.strip_strip]
    · have h' : ∀ s, l = .rule s → as ≠ [] := fun s e c => h ⟨⟨s, e⟩, c⟩
      have h'' : ∀ s, l = .rule s → as.map strip ≠ [] :=
        fun s e c => h' s e (List.map_eq_nil_iff.mp c)
      rw [unrig_node h']
      simp only [strip]
      rw [unrig_node h'']
      simp only [strip, List.map_map, Term.node.injEq, true_and]
      exact List.map_congr_left fun a ha => ih a ha

theorem unrig_congr (θ : Nat → Term) {a b : Term} (h : a.strip = b.strip) :
    (unrig θ a).strip = (unrig θ b).strip := by
  rw [unrig_strip θ a, unrig_strip θ b, h]

theorem unrig_sub (θ ρ : Nat → Term) (t : Term) (h : noRigid t = true) :
    unrig θ (t.sub ρ) = t.sub (fun n => unrig θ (ρ n)) := by
  induction t using Prolog.Term.induct' with
  | var n => simp [sub]
  | node sp l as ih =>
    obtain ⟨hl, ha⟩ := noRigid_node h
    simp only [sub]
    rw [unrig_node (fun s e => absurd e (hl s))]
    simp only [List.map_map, Term.node.injEq, true_and]
    exact List.map_congr_left fun a m => ih a m (ha a m)

theorem unrig_rigid (θ : Nat → Term) (t : Term) (h : noRigid t = true) :
    unrig θ (rigid t) = t.sub θ := by
  rw [rigid, unrig_sub θ rig t h]
  simp only [unrig_rig]

theorem apply_rigid (σ : Prolog.Subst) (t : Term) : σ.apply (rigid t) = rigid t := by
  rw [Prolog.apply_eq_sub, rigid, Prolog.sub_sub]
  congr 1
  funext n
  simp [rig, sub]

theorem noRigid_sub {ρ : Nat → Term} (t : Term) (h : noRigid t = true)
    (hρ : ∀ x ∈ t.vars, noRigid (ρ x) = true) : noRigid (t.sub ρ) = true := by
  induction t using Prolog.Term.induct' with
  | var n => simpa [sub] using hρ n (by simp [Term.vars])
  | node sp l as ih =>
    obtain ⟨hl, ha⟩ := noRigid_node h
    simp only [sub]
    unfold noRigid
    split
    · rfl
    · rename_i e; injection e with _ e1 _; exact absurd e1 (hl _)
    · rename_i e
      injection e with _ _ e2
      subst e2
      rw [List.all_eq_true]
      intro ⟨b, hb⟩ _
      obtain ⟨a, m, rfl⟩ := List.mem_map.mp hb
      refine ih a m (ha a m) fun x hx => hρ x ?_
      rw [vars_node]; exact List.mem_flatMap.mpr ⟨a, m, hx⟩

/-! ## 1. 証明の項 -/

/-- 項の中の定理の呼び出しが正しいという仮定。 -/
def CallsOk (g : Grammar) (P : Program) (thms : List Thm) (θ : Nat → Term)
    (cs : List (String × List Term)) : Prop :=
  ∀ q ∈ cs, ∀ t, thms.find? (·.name == q.1) = some t → q.2.length = t.types.length →
    All g (fun _ _ => False) (t.types.zip (q.2.map (sub θ))) →
    Proves P (instGoal t (q.2.map (sub θ)))

def Solves (σ : Prolog.Subst) (eqs : Eqs) : Prop :=
  ∀ e ∈ eqs, (σ.apply e.1).strip = (σ.apply e.2).strip

mutual
theorem collect_ok {g P thms Γ σ θ} (hw : ∀ t ∈ thms, Wf t)
    (hΓ : EnvOk g (fun _ _ => False) θ Γ) :
    ∀ (pf : Pf) (goal : Term) (n : Nat) (eqs : Eqs) (m : Nat),
      collect g P thms Γ pf goal n = .ok (eqs, m) → Solves σ eqs →
      CallsOk g P thms θ (calls pf) → Proves P (unrig θ (σ.apply goal))
  | .rule i subs, goal, n, eqs, m => by
    intro h hs hc
    simp only [collect] at h
    cases hi : P[i]? with
    | none => rw [hi] at h; cases h
    | some c =>
    rw [hi] at h
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hnr
    split at h
    case isFalse => cases h
    rename_i hlen
    obtain ⟨⟨es, m'⟩, hcl, h⟩ := Poly.bind_ok h
    cases h
    rw [Bool.and_eq_true, List.all_eq_true] at hnr
    have hsubs : Solves σ es := fun e he => hs e (List.mem_cons_of_mem _ he)
    have ih := collectList_ok hw hΓ subs _ _ es _ hcl (by simpa using hlen) hsubs
      (by simpa only [calls] using hc)
    -- 規則の変数の値
    let ρc : Nat → Term := fun k => unrig θ (σ.apply (.var (n + k)))
    have inst : ∀ u : Term, noRigid u = true →
        (unrig θ (σ.apply (Prolog.rename n none u))).strip = (u.sub ρc).strip := by
      intro u hu
      have e1 := unrig_congr θ (Prolog.strip_apply σ (s := Prolog.rename n none u)
        (t := u.sub fun k => .var (n + k)) (Prolog.strip_rename n none u))
      rw [e1, Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub θ _ u hu]
      simp only [sub]
      rfl
    have head : Proves P (c.head.sub ρc) :=
      .clause ρc (List.mem_of_getElem? hi) fun b hb =>
        .congr (inst b (hnr.2 b hb)) (ih _ (List.mem_map_of_mem hb))
    have eg := hs (goal, Prolog.rename n none c.head) (by simp)
    exact .congr ((unrig_congr θ eg).trans (inst c.head hnr.1)).symm head
  | .thm name args, goal, n, eqs, m => by
    intro h hs hc
    simp only [collect] at h
    cases hf : thms.find? (·.name == name) with
    | none => rw [hf] at h; cases h
    | some t =>
    rw [hf] at h
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hlen
    split at h
    case isFalse => cases h
    rename_i hok
    cases h
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hok
    have hw' := hw t (List.mem_of_find?_eq_some hf)
    have typed : All g (fun _ _ => False) (t.types.zip (args.map (sub θ))) := by
      intro q hq
      obtain ⟨x, hx, e⟩ := Poly.zip_map_snd _ hq
      rw [e]
      exact Poly.has_sound Γ θ hΓ x _ (hok.2 _ hx)
    have pr := hc (name, args) (by simp [calls]) t hf hlen typed
    have nr : noRigid (instGoal t args) = true := by
      refine noRigid_sub _ hw'.1 fun x hx => ?_
      have : x < args.length := by have := hw'.2 x hx; omega
      rw [List.getElem?_eq_getElem this]
      exact hok.1 _ (List.getElem_mem this)
    have e : (instGoal t args).sub θ = instGoal t (args.map (sub θ)) := by
      simp only [instGoal, Prolog.sub_sub]
      refine sub_congr _ fun x hx => ?_
      have : x < args.length := by have := hw'.2 x hx; omega
      simp [List.getElem?_eq_getElem this]
    have eg := hs (goal, rigid (instGoal t args)) (by simp)
    have eg' := unrig_congr θ eg
    rw [apply_rigid, unrig_rigid θ _ nr, e] at eg'
    exact .congr eg'.symm pr

theorem collectList_ok {g P thms Γ σ θ} (hw : ∀ t ∈ thms, Wf t)
    (hΓ : EnvOk g (fun _ _ => False) θ Γ) :
    ∀ (pfs : List Pf) (goals : List Term) (n : Nat) (eqs : Eqs) (m : Nat),
      collectList g P thms Γ pfs goals n = .ok (eqs, m) → pfs.length = goals.length →
      Solves σ eqs → CallsOk g P thms θ (callsList pfs) →
      ∀ goal ∈ goals, Proves P (unrig θ (σ.apply goal))
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | pf :: pfs, goal :: goals, n, eqs, m => by
    intro h hl hs hc g' hg'
    simp only [collectList] at h
    obtain ⟨⟨a, n1⟩, h1, h2⟩ := Poly.bind_ok h
    obtain ⟨⟨b, n2⟩, h4, h3⟩ := Poly.bind_ok h2
    cases h3
    have hs1 : Solves σ a := fun e he => hs e (List.mem_append_left _ he)
    have hs2 : Solves σ b := fun e he => hs e (List.mem_append_right _ he)
    have hc1 : CallsOk g P thms θ (calls pf) :=
      fun q hq => hc q (by simp only [callsList]; exact List.mem_append_left _ hq)
    have hc2 : CallsOk g P thms θ (callsList pfs) :=
      fun q hq => hc q (by simp only [callsList]; exact List.mem_append_right _ hq)
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact collect_ok hw hΓ pf _ n a n1 h1 hs1 hc1
    · exact collectList_ok hw hΓ pfs goals n1 b n2 h4 (by simpa using hl) hs2 hc2 g' hg'
end

/-! ## 2. 網羅性 -/

/-- 値 `v` は形 `p` に合う。変数は何にでも合う。 -/
inductive Match : Term → Term → Prop where
  | var {n v} : Match (.var n) v
  | node {sp sp' l as bs} : as.length = bs.length → (∀ p ∈ as.zip bs, Match p.1 p.2) →
      Match (.node sp l as) (.node sp' l bs)

def MatchRow (r vals : List Term) : Prop := r.length = vals.length ∧ ∀ p ∈ r.zip vals, Match p.1 p.2

theorem MatchRow.cons {p v r vs} (h : Match p v) (hr : MatchRow r vs) :
    MatchRow (p :: r) (v :: vs) := by
  refine ⟨by simpa using hr.1, fun q hq => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact hr.2 q hq

theorem isVarPat_match {p v} (h : isVarPat p = true) : Match p v := by
  cases p with
  | var => exact .var
  | node => simp [isVarPat] at h

theorem missing_sound {g : Grammar} : ∀ (fuel : Nat) (types : List Pat) (rows : List (List Term)),
    missing g fuel types rows = none → ∀ vals : List Term, vals.length = types.length →
    (∀ p ∈ types.zip vals, HasType g (fun _ _ => False) p.1 p.2) → ∃ r ∈ rows, MatchRow r vals := by
  intro fuel
  induction fuel with
  | zero =>
    intro types rows h vals hl _
    cases types with
    | nil =>
      have : vals = [] := by simpa using hl
      subst this
      simp only [missing] at h
      split at h
      · rename_i e
        obtain ⟨r, hr, e⟩ := List.any_eq_true.mp e
        exact ⟨r, hr, by simp [MatchRow, List.isEmpty_iff.mp e]⟩
      · cases h
    | cons => simp [missing] at h
  | succ fuel ih =>
    intro types rows h vals hl ht
    cases types with
    | nil =>
      have : vals = [] := by simpa using hl
      subst this
      simp only [missing] at h
      split at h
      · rename_i e
        obtain ⟨r, hr, e⟩ := List.any_eq_true.mp e
        exact ⟨r, hr, by simp [MatchRow, List.isEmpty_iff.mp e]⟩
      · cases h
    | cons T Ts =>
      cases vals with
      | nil => simp at hl
      | cons v vs =>
      have hl' : vs.length = Ts.length := by simpa using hl
      have hv : HasType g (fun _ _ => False) T v := ht (T, v) (by simp)
      have hvs : ∀ p ∈ Ts.zip vs, HasType g (fun _ _ => False) p.1 p.2 :=
        fun p hp => ht p (by simp [hp])
      -- 先頭が変数の行だけで足りる場合
      have viaDflt : missing g fuel Ts (rows.filterMap dflt) = none →
          ∃ r ∈ rows, MatchRow r (v :: vs) := by
        intro m
        obtain ⟨r', hr', mr⟩ := ih Ts _ m vs hl' hvs
        obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hr'
        cases r with
        | nil => simp [dflt] at e
        | cons p rest =>
          cases p with
          | node => simp [dflt] at e
          | var x =>
            simp only [dflt, Option.some.injEq] at e
            subst e
            exact ⟨_, hr, .cons .var mr⟩
      simp only [missing] at h
      split at h
      · rename_i e
        obtain ⟨r, hr, e⟩ := List.any_eq_true.mp e
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at e
        refine ⟨r, hr, by simp [e.1, hl'], fun p hp => isVarPat_match (e.2 _ (List.of_mem_zip hp).1)⟩
      · split at h
        · exact viaDflt (by simpa using h)
        · split at h
          · cases h
          · rename_i S hS
            obtain ⟨s, hs, fit⟩ := Poly.shapes_complete hv _ _ hS
            have hm := List.findSome?_eq_none_iff.mp h s hs
            cases s with
            | int => exact viaDflt (by simpa using hm)
            | atom => exact viaDflt (by simpa using hm)
            | tvar => exact viaDflt (by simpa using hm)
            | node l As =>
              obtain ⟨_, sp, us, rfl, hlen, hus⟩ := fit
              simp only [Option.map_eq_none_iff] at hm
              have htyped : ∀ p ∈ (As ++ Ts).zip (us ++ vs),
                  HasType g (fun _ _ => False) p.1 p.2 := by
                intro p hp
                rw [List.zip_append hlen] at hp
                rcases List.mem_append.mp hp with hp | hp
                · exact hus p hp
                · exact hvs p hp
              obtain ⟨r', hr', mr⟩ := ih _ _ hm (us ++ vs) (by simp [hlen, hl']) htyped
              obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hr'
              -- 前半は構成子の引数、後半は残りの列
              have cut : ∀ as rest, r' = as ++ rest → as.length = us.length →
                  MatchRow rest vs ∧ ∀ p ∈ as.zip us, Match p.1 p.2 := by
                intro as rest e' hlen'
                subst e'
                have hz : (as ++ rest).zip (us ++ vs) = as.zip us ++ rest.zip vs := List.zip_append hlen'
                refine ⟨⟨?_, fun p hp => mr.2 p (by rw [hz]; exact List.mem_append_right _ hp)⟩,
                  fun p hp => mr.2 p (by rw [hz]; exact List.mem_append_left _ hp)⟩
                have := mr.1
                simp only [List.length_append] at this
                omega
              cases r with
              | nil => simp [spec] at e
              | cons p rest =>
                cases p with
                | var x =>
                  simp only [spec, Option.some.injEq] at e
                  obtain ⟨m1, _⟩ := cut _ _ e.symm (by simp [hlen])
                  exact ⟨_, hr, .cons .var m1⟩
                | node sp' l' as =>
                  simp only [spec] at e
                  split at e
                  · rename_i c
                    obtain ⟨rfl, hal⟩ := c
                    simp only [Option.some.injEq] at e
                    have hal' : as.length = us.length := by omega
                    obtain ⟨m1, m2⟩ := cut _ _ e.symm hal'
                    exact ⟨_, hr, .cons (.node hal' m2) m1⟩
                  · cases e

/-- 同じ変数のない形に合うなら、変数を置き換えて値にできる。 -/
theorem match_list (ps : List Term)
    (ih : ∀ p ∈ ps, ∀ v, Match p v → p.vars.Nodup → ∃ θ : Nat → Term, (p.sub θ).strip = v.strip) :
    ∀ vs : List Term, MatchRow ps vs → (ps.flatMap Term.vars).Nodup →
      ∃ θ : Nat → Term, (ps.map (sub θ)).map strip = vs.map strip := by
  induction ps with
  | nil =>
    intro vs m _
    have : vs = [] := by have := m.1; simpa using this.symm
    exact ⟨.var, by simp [this]⟩
  | cons p ps ihp =>
    intro vs m nd
    cases vs with
    | nil => have := m.1; simp at this
    | cons v vs =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    obtain ⟨nd1, nd2, dis⟩ := nd
    obtain ⟨θ1, h1⟩ := ih p (by simp) v (m.2 (p, v) (by simp)) nd1
    obtain ⟨θ2, h2⟩ := ihp (fun q hq => ih q (List.mem_cons_of_mem _ hq)) vs
      ⟨by simpa using m.1, fun q hq => m.2 q (by simp [hq])⟩ nd2
    refine ⟨fun x => if x ∈ p.vars then θ1 x else θ2 x, ?_⟩
    have e1 : p.sub (fun x => if x ∈ p.vars then θ1 x else θ2 x) = p.sub θ1 :=
      sub_congr p fun x hx => by simp [hx]
    have e2 : ps.map (sub fun x => if x ∈ p.vars then θ1 x else θ2 x) = ps.map (sub θ2) := by
      refine List.map_congr_left fun q hq => sub_congr q fun x hx => ?_
      have : x ∉ p.vars := fun hp => dis x hp x (List.mem_flatMap.mpr ⟨q, hq, hx⟩) rfl
      simp [this]
    simp only [List.map_cons, e1, e2, h1, h2]

theorem match_subst (p : Term) : ∀ v, Match p v → p.vars.Nodup →
    ∃ θ : Nat → Term, (p.sub θ).strip = v.strip := by
  induction p using Prolog.Term.induct' with
  | var n => intro v _ _; exact ⟨fun _ => v, by simp [sub]⟩
  | node sp l as ih =>
    intro v m nd
    cases m with
    | node hl hm =>
      rw [vars_node] at nd
      obtain ⟨θ, h⟩ := match_list as ih _ ⟨hl, hm⟩ nd
      exact ⟨θ, by simp only [sub, strip, h]⟩

/-! ## 3. 停止性 -/

def tsize : Term → Nat
  | .var _ => 1
  | .node _ _ as => 1 + (as.map tsize).sum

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

theorem tsize_smaller (θ : Nat → Term) {p a : Term} (h : smaller p a = true) :
    tsize (a.sub θ) < tsize (p.sub θ) := by
  cases a with
  | node => simp [smaller] at h
  | var x =>
    simp only [smaller, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
    obtain ⟨hp, hx⟩ := h
    cases p with
    | var => simp [isVarPat] at hp
    | node sp l as =>
      rw [vars_node] at hx
      obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
      have h1 := tsize_var_le θ b x hx
      have h2 : tsize (b.sub θ) ≤ ((as.map (sub θ)).map tsize).sum :=
        le_sum_of_mem' (List.mem_map_of_mem (List.mem_map_of_mem hb))
      simp only [sub, tsize]
      omega

/-! ## まとめ -/

theorem forM_ok {α ε} {f : α → Except ε Unit} {L : List α} (h : L.forM f = .ok ()) :
    ∀ x ∈ L, f x = .ok () := Poly.forM_ok h

/-- 定理の判断に値を入れたものは、位置を除けば、値だけで決まる。 -/
theorem instGoal_congr {t : Thm} (hw : Wf t) {a b : List Term} (ha : a.length = t.types.length)
    (h : a.map strip = b.map strip) : (instGoal t a).strip = (instGoal t b).strip := by
  have hb : b.length = t.types.length := by
    have := congrArg List.length h
    simp only [List.length_map] at this
    omega
  simp only [instGoal, Prolog.strip_sub]
  refine sub_congr _ fun x hx => ?_
  have hx' : x < t.types.length := by
    have : ∀ u : Term, u.strip.vars = u.vars := by
      intro u
      induction u using Prolog.Term.induct' with
      | var => simp [strip]
      | node sp l as ih =>
        simp only [strip, vars_node, List.flatMap_map]
        rw [List.flatMap_def, List.flatMap_def, List.map_congr_left (g := Term.vars) ih]
    exact hw.2 x (by rwa [this] at hx)
  have h1 : x < a.length := by omega
  have h2 : x < b.length := by omega
  have := congrArg (·[x]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.map_some, Option.some.injEq] at this
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem checkCase_ok {g P thms t c} (h : checkCase g P thms t c = .ok ()) :
    c.pats.length = t.types.length ∧ (c.pats.flatMap Term.vars).Nodup ∧
    (∀ p ∈ c.pats, noRigid p = true) ∧ ∃ Γ eqs m σ, Poly.bindAll g [] (t.types.zip c.pats) = .ok Γ ∧
      collect g P thms Γ c.proof (rigid (instGoal t c.pats)) 0 = .ok (eqs, m) ∧
      Prolog.unifyList 100000 eqs = .ok σ := by
  unfold checkCase at h
  by_cases hlen : c.pats.length = t.types.length
  case neg => simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hlen, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hnd : (c.pats.flatMap Term.vars).Nodup
  case neg => simp [hnd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hnd, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hpn : c.pats.all noRigid = true
  case neg => simp [hpn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hpn, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  cases hb : Poly.bindAll g [] (t.types.zip c.pats) with
  | error => rw [hb] at h; cases h
  | ok Γ =>
  rw [hb] at h
  change (match collect g P thms Γ c.proof (rigid (instGoal t c.pats)) 0 with
    | .error e => throw (.case c e)
    | .ok (eqs, _) =>
      match Prolog.unifyList 100000 eqs with
      | .ok _ => pure ()
      | _ => throw (.mismatch c (firstFail eqs).1 (firstFail eqs).2) : Except CheckError Unit)
    = .ok () at h
  split at h
  · cases h
  rename_i eqs m hc
  split at h
  case h_2 => cases h
  rename_i σ hu
  exact ⟨hlen, hnd, List.all_eq_true.mp hpn, Γ, eqs, m, σ, rfl, hc, hu⟩

theorem thm_holds {g P earlier t} (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e)
    (h : checkThm g P earlier t = .ok ()) : Wf t ∧ Holds g P t := by
  unfold checkThm at h
  by_cases hvars : (t.goal.vars.all fun x => decide (x < t.types.length)) = true
  case neg => simp [hvars, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hvars, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hnr : noRigid t.goal = true
  case neg => simp [hnr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hnr, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases htv : t.types.all Poly.noTvar = true
  case neg => simp [htv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [htv, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hdup : earlier.any (·.name == t.name) = true
  case pos => simp [hdup, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hdup, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  cases hcases : t.cases.forM (checkCase g P (t :: earlier) t) with
  | error => rw [hcases] at h; cases h
  | ok =>
  rw [hcases] at h
  simp only at h
  cases hm : missing g 100 t.types (t.cases.map (·.pats)) with
  | some w => rw [hm] at h; cases h
  | none =>
  rw [hm] at h
  simp only at h
  by_cases hdec : decreases t = true
  case neg => simp [hdec, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  have wf : Wf t := by
    refine ⟨hnr, fun x hx => ?_⟩
    rw [List.all_eq_true] at hvars
    simpa using hvars x hx
  refine ⟨wf, ?_⟩
  -- どの引数の大きさで帰納するか
  have hk : ∃ k, decreasesAt t k = true := by
    simp only [decreases, Bool.or_eq_true] at hdec
    rcases hdec with hd | hd
    · refine ⟨0, ?_⟩
      simp only [decreasesAt, List.all_eq_true]
      intro c hc q hq
      rw [List.all_eq_true] at hd
      have := hd q (List.mem_flatMap.mpr ⟨c, hc, hq⟩)
      simp only [Bool.or_eq_true]
      exact .inl this
    · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hd
      exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hk
  have main : ∀ N vals, (vals[k]?.map tsize).getD 0 = N → vals.length = t.types.length →
      All g (fun _ _ => False) (t.types.zip vals) → Proves P (instGoal t vals) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
    intro vals hN hl ht
    -- 値に合う場合を選ぶ
    obtain ⟨r, hr, mr⟩ := missing_sound _ _ _ hm vals hl ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlen, hnd, hpn, Γ, eqs, m, σ, hb, hcol, hu⟩ := checkCase_ok (forM_ok hcases c hc)
    obtain ⟨θ, hθ⟩ := match_list c.pats (fun p _ => match_subst p) vals mr hnd
    have at_ : ∀ i (h1 : i < c.pats.length) (h2 : i < vals.length),
        ((c.pats[i]).sub θ).strip = (vals[i]).strip := by
      intro i h1 h2
      have := congrArg (·[i]?) hθ
      simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
    have hΓ : EnvOk g (fun _ _ => False) θ Γ := by
      refine Poly.bindAll_sound hb ?_ (by intro p hp; cases hp)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, Nat.lt_min] at hi
      rw [List.getElem_zip] at e
      subst e
      have h2 : i < vals.length := by omega
      have typed : HasType g (fun _ _ => False) t.types[i] vals[i] :=
        ht (t.types[i], vals[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      refine (Poly.hasType_strip _ _).mp ?_
      show HasType g _ t.types[i] ((c.pats[i]).sub θ).strip
      rw [at_ i hi.2 h2]
      exact typed.strip
    have thms : ∀ e ∈ t :: earlier, Wf e := fun e hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact wf
      · exact (he e hm).1
    have callsOk : CallsOk g P (t :: earlier) θ (calls c.proof) := by
      intro q hq u hf hlq htq
      rw [List.find?_cons] at hf
      split at hf
      · -- 自分自身: 帰納法の仮定
        rename_i hname
        cases hf
        refine ih _ ?_ _ rfl (by simpa using hlq) htq
        have hname' : q.1 = t.name := by
          have := (beq_iff_eq).mp hname
          exact this.symm
        have dec : (calls c.proof).all (fun q => q.1 != t.name ||
            match c.pats[k]?, q.2[k]? with
            | some p, some a => smaller p a
            | _, _ => false) = true := by
          simp only [decreasesAt] at hk
          exact List.all_eq_true.mp hk c hc
        have := List.all_eq_true.mp dec q hq
        simp only [hname', bne_self_eq_false, Bool.false_or] at this
        split at this
        case h_2 => cases this
        rename_i p a hp ha
        have h1 : k < c.pats.length := (List.getElem?_eq_some_iff.mp hp).1
        have h2 : k < vals.length := by omega
        have ep : c.pats[k] = p := (List.getElem?_eq_some_iff.mp hp).2
        have small := tsize_smaller θ this
        have sz : tsize (p.sub θ) = tsize vals[k] := by
          rw [← ep, ← tsize_strip, at_ k h1 h2, tsize_strip]
        rw [← hN, List.getElem?_map, ha, List.getElem?_eq_getElem h2]
        simp only [Option.map_some, Option.getD_some]
        omega
      · -- 前の定理
        have mem := List.mem_of_find?_eq_some hf
        exact (he u mem).2 _ (by simpa using hlq) htq
    have pr := collect_ok thms hΓ c.proof _ 0 eqs m hcol (σ := σ)
      (fun e hm => Prolog.unify_sound _ _ _ hu e hm) callsOk
    have nr : noRigid (instGoal t c.pats) = true := by
      refine noRigid_sub _ wf.1 fun x hx => ?_
      have : x < c.pats.length := by have := wf.2 x hx; omega
      rw [List.getElem?_eq_getElem this]
      exact hpn _ (List.getElem_mem this)
    rw [apply_rigid, unrig_rigid θ _ nr] at pr
    have e : (instGoal t c.pats).sub θ = instGoal t (c.pats.map (sub θ)) := by
      simp only [instGoal, Prolog.sub_sub]
      refine sub_congr _ fun x hx => ?_
      have : x < c.pats.length := by have := wf.2 x hx; omega
      simp [List.getElem?_eq_getElem this]
    rw [e] at pr
    exact .congr (instGoal_congr wf (by simpa using hlen) hθ) pr
  exact fun vals hl ht => main _ vals rfl hl ht

theorem checkAll_sound {g P} : ∀ (rest earlier : List Thm),
    (∀ e ∈ earlier, Wf e ∧ Holds g P e) → checkAll g P earlier rest = .ok () →
    ∀ t ∈ rest, Holds g P t := by
  intro rest
  induction rest with
  | nil => simp
  | cons t rest ih =>
    intro earlier he h u hu
    unfold checkAll at h
    split at h
    case h_2 => cases h
    rename_i hok
    have ht := thm_holds he hok
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht.2
    · refine ih (t :: earlier) (fun e hm => ?_) h u hu
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ht
      · exact he e hm

/-- エラーがなければ、どの定理も、型の合うすべての値について、規則だけで導ける。 -/
theorem errors_sound (src : Source) (h : errors src = []) :
    ∀ t ∈ src.thms, Holds src.poly.grammar src.poly.program t := by
  unfold errors at h
  simp only at h
  by_cases ht : (Poly.typeErrors src.poly).isEmpty = true
  · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : checkAll src.poly.grammar src.poly.program [] src.thms with
    | error => rw [hc] at h; simp at h
    | ok => exact checkAll_sound _ [] (by simp) hc
  · simp only [ht, Bool.not_false, ↓reduceIte] at h
    rw [h] at ht
    simp at ht

end Dep
