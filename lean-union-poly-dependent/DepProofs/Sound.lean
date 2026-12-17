import Dep
import PolyProofs.Sound
import DepProofs.Unify

/-!
# 定理の健全性

検査を通った定理は、引数の型のどんな値についても、仮定が規則だけで導けるなら、
判断も規則だけで導ける（`errors_sound`）。

証明の流れ:
1. 証明の項の型が合えば、判断の導出が作れる（`collect_ok`）
2. 網羅性の検査を通れば、どんな値（仮定の導出）もどれかの場合に合う（`missing_sound`、`missingD_sound`）
3. 停止性の検査を通れば、値の大きさ（導出の高さ）の帰納法が回る（`thm_holds`）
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

/-! ### 高さの付いた導出

仮定のある定理は、導出の高さの帰納法で示す。 -/

inductive ProvesN (P : Program) : Nat → Term → Prop where
  | clause {n c} (ρ : Nat → Term) : c ∈ P → (∀ b ∈ c.body, ProvesN P n (b.sub ρ)) →
      ProvesN P (n + 1) (c.head.sub ρ)
  | congr {n a b} : a.strip = b.strip → ProvesN P n a → ProvesN P n b

theorem ProvesN.mono {P n t} (h : ProvesN P n t) : ∀ m, n ≤ m → ProvesN P m t := by
  induction h with
  | clause ρ hc _ ih =>
    intro m hm
    cases m with
    | zero => omega
    | succ m => exact .clause ρ hc fun b hb => ih b hb m (by omega)
  | congr e _ ih => exact fun m hm => .congr e (ih m hm)

theorem provesN_all {P} : ∀ (L : List Term), (∀ a ∈ L, ∃ n, ProvesN P n a) →
    ∃ n, ∀ a ∈ L, ProvesN P n a := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨0, by simp⟩
  | cons a L ih =>
    intro h
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨m, hm⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max n m, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn.mono _ (by omega)
    · exact (hm b hb).mono _ (by omega)

theorem Proves.height {P t} (h : Proves P t) : ∃ n, ProvesN P n t := by
  induction h with
  | @clause c ρ hc _ ih =>
    obtain ⟨n, hn⟩ := provesN_all (c.body.map (·.sub ρ)) fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ih b hb
    exact ⟨n + 1, .clause ρ hc fun b hb => hn _ (List.mem_map_of_mem hb)⟩
  | congr e _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, .congr e hn⟩

theorem ProvesN.proves {P n t} (h : ProvesN P n t) : Proves P t := by
  induction h with
  | clause ρ hc _ ih => exact .clause ρ hc ih
  | congr e _ ih => exact .congr e ih

/-- 導出の最後に使った規則を取り出す。 -/
theorem ProvesN.inv {P n t} (h : ProvesN P n t) :
    ∃ (r : Nat) (c : Prolog.Clause) (ρ : Nat → Term) (m : Nat), n = m + 1 ∧ P[r]? = some c ∧
      (c.head.sub ρ).strip = t.strip ∧ ∀ b ∈ c.body, ProvesN P m (b.sub ρ) := by
  induction h with
  | clause ρ hc hb _ =>
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hc
    exact ⟨r, _, ρ, _, rfl, hr, rfl, hb⟩
  | congr e _ ih =>
    obtain ⟨r, c, ρ, m, h1, h2, h3, h4⟩ := ih
    exact ⟨r, c, ρ, m, h1, h2, h3.trans e, h4⟩

/-- 値の引数の型が合う。 -/
def Typed (g : Grammar) (ρ : String → Term → Prop) (t : Thm) (θ : Nat → Term) : Prop :=
  All g ρ (t.types.zip ((List.range t.types.length).map θ))

/-- 定理の結論: 「ある」の変数（`t.exs`）の値を選べば（`θ'`）、型が合って、判断が導ける。 -/
def Concl (g : Grammar) (ρ : String → Term → Prop) (P : Program) (t : Thm) (θ : Nat → Term) :
    Prop :=
  ∃ θ' : Nat → Term, (∀ v, v ∉ t.exIdx → θ' v = θ v) ∧
    (∀ p ∈ t.exs, HasType g ρ p.2 (θ' p.1)) ∧ Proves P (t.goal.sub θ')

/-- 定理の中身: 型変数がどんな型でも、値の型が合い、仮定が導けるなら、結論が言える。 -/
def Holds (g : Grammar) (P : Program) (t : Thm) : Prop :=
  ∀ (ρ : String → Term → Prop) (θ : Nat → Term), Typed g ρ t θ →
    (∀ J ∈ t.hyps, Proves P (J.sub θ)) → Concl g ρ P t θ

/-- 定理の形の条件。 -/
structure Wf (t : Thm) : Prop where
  goal : noRigid t.goal = true
  hyps : ∀ J ∈ t.hyps, noRigid J = true
  exs_ge : ∀ v ∈ t.exIdx, t.types.length ≤ v
  nodup : t.exIdx.Nodup
  hyps_free : ∀ J ∈ t.hyps, ∀ v ∈ J.vars, v ∉ t.exIdx

/-! ## 置き換えの道具 -/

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

theorem vars_strip (u : Term) : u.strip.vars = u.vars := by
  induction u using Prolog.Term.induct' with
  | var => simp [strip]
  | node sp l as ih =>
    simp only [strip, vars_node, List.flatMap_map]
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left (g := Term.vars) ih]

/-! ## 1. 証明の項 -/

/-- 項の中の定理の呼び出しが正しいという仮定。`θl` は呼ぶ定理の変数の値、`ρ` は型変数の意味。 -/
def CallsOk (g : Grammar) (P : Program) (thms : List Thm) (θ : Nat → Term) (H : List Term)
    (cs : List (String × List Term × List Pf)) : Prop :=
  ∀ q ∈ cs, ∀ t, thms.find? (·.name == q.1) = some t →
    ∀ (ρ : String → Term → Prop) (θl : Nat → Term),
    q.2.1.length = t.types.length →
    (∀ (j : Nat) (a : Term), q.2.1[j]? = some a → θl j = a.sub θ) →
    Typed g ρ t θl → (∀ J ∈ t.hyps, Proves P (J.sub θl)) →
    (∀ (j i : Nat) (J : Term), q.2.2[j]? = some (.hyp i) → t.hyps[j]? = some J →
      ∃ h, H[i]? = some h ∧ (J.sub θl).strip = (unrig θ h).strip) →
    Concl g ρ P t θl

/-- 使える仮定は、固定した項で、導ける。 -/
def HypsOk (P : Program) (θ : Nat → Term) (H : List Term) : Prop :=
  ∀ h ∈ H, (∀ σ : Prolog.Subst, σ.apply h = h) ∧ Proves P (unrig θ h)

def Solves (σ : Prolog.Subst) (eqs : Eqs) : Prop :=
  ∀ e ∈ eqs, (σ.apply e.1).strip = (σ.apply e.2).strip

/-- 渡す値の型が合うなら、型変数の置き換え `s` があって、型 `tsub s T` の値になる。 -/
theorem argsOk_sound {g Γ types args ρ θ} (h : argsOk g Γ types args = true)
    (hΓ : EnvOk g ρ θ Γ) :
    (∀ a ∈ args, noRigid a = true) ∧
      ∀ p ∈ types.zip args, HasType g ρ (Poly.tsub (instOf g Γ types args).fn p.1) (p.2.sub θ) := by
  unfold argsOk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun p hp => Poly.has_sound Γ θ hΓ p.2 _ (h.2 p hp)⟩

/-- 定理の型変数の意味を、置き換え `s` の型にすれば、値の引数の型が合う。 -/
theorem typed_of_args {g Γ args ρ θ θl} {t : Thm} (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (h : argsOk g Γ t.types args = true) (hΓ : EnvOk g ρ θ Γ)
    (hlen : args.length = t.types.length)
    (data : ∀ (j : Nat) (a : Term), args[j]? = some a → θl j = a.sub θ) :
    Typed g (fun a u => HasType g ρ ((instOf g Γ t.types args).fn a) u) t θl := by
  obtain ⟨_, hs⟩ := argsOk_sound h hΓ
  intro q hq
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, List.length_map, List.length_range, Nat.lt_min] at hi
  rw [List.getElem_zip, List.getElem_map, List.getElem_range] at e
  subst e
  have h2 : i < args.length := by omega
  rw [data i _ (List.getElem?_eq_getElem h2)]
  exact Poly.HasType.unsubst _ hg (hs (t.types[i], args[i])
    (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)) _ rfl

/-- `j` 番目の前提が仮定なら、その仮定との等式がある。 -/
theorem collectList_get {g P thms H Γ} : ∀ (pfs : List Pf) (goals : List Term) (n : Nat)
    (eqs : Eqs) (m j i : Nat) (goal : Term),
    collectList g P thms H Γ pfs goals n = .ok (eqs, m) → pfs[j]? = some (.hyp i) →
    goals[j]? = some goal → ∃ x, H[i]? = some x ∧ (goal, x) ∈ eqs
  | [], _, _, _, _, _, _, _ => by simp
  | _ :: _, [], _, _, _, _, _, _ => by simp
  | pf :: pfs, g0 :: goals, n, eqs, m, j, i, goal => by
    intro h hp hg
    simp only [collectList] at h
    obtain ⟨⟨a, n1⟩, h1, h2⟩ := Poly.bind_ok h
    obtain ⟨⟨b, n2⟩, h4, h3⟩ := Poly.bind_ok h2
    cases h3
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hg
      subst hp hg
      simp only [collect] at h1
      cases hi : H[i]? with
      | none => rw [hi] at h1; cases h1
      | some x =>
        rw [hi] at h1
        cases h1
        exact ⟨x, rfl, by simp⟩
    | succ j =>
      obtain ⟨x, hx, mem⟩ := collectList_get pfs goals n1 b _ j i goal h4
        (by simpa using hp) (by simpa using hg)
      exact ⟨x, hx, List.mem_append_right _ mem⟩

mutual
theorem collect_ok {g P thms H Γ ρ σ θ} (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (hw : ∀ t ∈ thms, Wf t) (hΓ : EnvOk g ρ θ Γ) (hH : HypsOk P θ H) :
    ∀ (pf : Pf) (goal : Term) (n : Nat) (eqs : Eqs) (m : Nat),
      collect g P thms H Γ pf goal n = .ok (eqs, m) → Solves σ eqs →
      CallsOk g P thms θ H (calls pf) → Proves P (unrig θ (σ.apply goal))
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
    have ih := collectList_ok hg hw hΓ hH subs _ _ es _ hcl (by simpa using hlen) hsubs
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
  | .hyp i, goal, n, eqs, m => by
    intro h hs _
    simp only [collect] at h
    cases hi : H[i]? with
    | none => rw [hi] at h; cases h
    | some x =>
      rw [hi] at h
      cases h
      obtain ⟨fx, px⟩ := hH x (List.mem_of_getElem? hi)
      have eg := hs (goal, x) (by simp)
      rw [fx σ] at eg
      exact .congr (unrig_congr θ eg).symm px
  | .thm name args subs, goal, n, eqs, m => by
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
    rename_i hslen
    split at h
    case isFalse => cases h
    rename_i hex
    split at h
    case isFalse => cases h
    rename_i hok
    obtain ⟨⟨es, m'⟩, hcl, h⟩ := Poly.bind_ok h
    cases h
    have hexs : t.exs = [] := by simpa using hex
    have hidx : t.exIdx = [] := by simp [Thm.exIdx, hexs]
    have hw' := hw t (List.mem_of_find?_eq_some hf)
    let τ : Nat → Term := fun j => (args.map rigid)[j]?.getD (.var (n + (j - t.types.length)))
    let θl : Nat → Term := fun j => unrig θ (σ.apply (τ j))
    have inst : ∀ u : Term, noRigid u = true →
        unrig θ (σ.apply (u.sub τ)) = u.sub θl := by
      intro u hu
      rw [Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub θ _ u hu]
      congr 1
      funext j
      simp only [θl]
      rw [← Prolog.apply_eq_sub]
    have nr := (argsOk_sound hok hΓ).1
    have data : ∀ (j : Nat) (a : Term), args[j]? = some a → θl j = a.sub θ := by
      intro j a ha
      have : τ j = rigid a := by simp [τ, ha]
      simp only [θl, this, apply_rigid]
      exact unrig_rigid θ a (nr _ (List.mem_of_getElem? ha))
    have typed := typed_of_args (t := t) hg hok hΓ hlen data
    have hsubs : Solves σ es := fun e he => hs e (List.mem_cons_of_mem _ he)
    have hcsubs : CallsOk g P thms θ H (callsList subs) :=
      fun q hq => hc q (by simp only [calls]; exact List.mem_cons_of_mem _ hq)
    have ih := collectList_ok hg hw hΓ hH subs _ _ es _ hcl (by simpa using hslen) hsubs hcsubs
    have hyps : ∀ J ∈ t.hyps, Proves P (J.sub θl) := by
      intro J hJ
      rw [← inst J (hw'.hyps J hJ)]
      exact ih _ (List.mem_map_of_mem hJ)
    have link : ∀ (j i : Nat) (J : Term), subs[j]? = some (.hyp i) → t.hyps[j]? = some J →
        ∃ x, H[i]? = some x ∧ (J.sub θl).strip = (unrig θ x).strip := by
      intro j i J hp hJ
      obtain ⟨x, hx, mem⟩ := collectList_get subs _ _ es _ j i (J.sub τ) hcl hp
        (by rw [List.getElem?_map, hJ]; rfl)
      refine ⟨x, hx, ?_⟩
      have eg := unrig_congr θ (hsubs _ mem)
      rw [(hH x (List.mem_of_getElem? hx)).1 σ, inst J (hw'.hyps J (List.mem_of_getElem? hJ))] at eg
      exact eg
    obtain ⟨θ', ag, _, pr⟩ := hc (name, args, subs) (by simp [calls]) t hf _ θl hlen data typed hyps link
    have : θ' = θl := funext fun v => ag v (by simp [hidx])
    rw [this] at pr
    have eg := unrig_congr θ (hs (goal, t.goal.sub τ) List.mem_cons_self)
    rw [inst t.goal hw'.goal] at eg
    exact .congr eg.symm pr

theorem collectList_ok {g P thms H Γ ρ σ θ} (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (hw : ∀ t ∈ thms, Wf t) (hΓ : EnvOk g ρ θ Γ) (hH : HypsOk P θ H) :
    ∀ (pfs : List Pf) (goals : List Term) (n : Nat) (eqs : Eqs) (m : Nat),
      collectList g P thms H Γ pfs goals n = .ok (eqs, m) → pfs.length = goals.length →
      Solves σ eqs → CallsOk g P thms θ H (callsList pfs) →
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
    have hc1 : CallsOk g P thms θ H (calls pf) :=
      fun q hq => hc q (by simp only [callsList]; exact List.mem_append_left _ hq)
    have hc2 : CallsOk g P thms θ H (callsList pfs) :=
      fun q hq => hc q (by simp only [callsList]; exact List.mem_append_right _ hq)
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact collect_ok hg hw hΓ hH pf _ n a n1 h1 hs1 hc1
    · exact collectList_ok hg hw hΓ hH pfs goals n1 b n2 h4 (by simpa using hl) hs2 hc2 g' hg'
end

theorem le_foldl_max (L : List Nat) : ∀ a, a ≤ L.foldl (fun m v => max m (v + 1)) a ∧
    ∀ v ∈ L, v < L.foldl (fun m v => max m (v + 1)) a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a (x + 1))
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨by omega, fun v hv => ?_⟩
    rcases hv with rfl | hv
    · omega
    · exact h2 v hv

theorem lt_bound {L : List Term} {t : Term} (ht : t ∈ L) {v : Nat} (hv : v ∈ t.vars) :
    v < bound L :=
  (le_foldl_max _ 0).2 v (List.mem_flatMap.mpr ⟨t, ht, hv⟩)

/-- `n` より下は `θ`、上は規則の変数の値 `ρ`。 -/
def ext (θ : Nat → Term) (n : Nat) (ρ : Nat → Term) : Nat → Term :=
  fun v => if v < n then θ v else ρ (v - n)

theorem sub_ext {θ n ρ} (u : Term) (h : ∀ v ∈ u.vars, v < n) : u.sub (ext θ n ρ) = u.sub θ :=
  sub_congr u fun v hv => by simp [ext, h v hv]

/-- 番号をずらした規則に、`ρ` を入れたものになる。 -/
theorem rename_sub {Θ ρ : Nat → Term} {n : Nat} (u : Term) (h : ∀ v ∈ u.vars, Θ (n + v) = ρ v) :
    ((Prolog.rename n none u).sub Θ).strip = (u.sub ρ).strip := by
  have e : ((Prolog.rename n none u).sub Θ).strip
      = ((u.sub fun k => .var (n + k)).sub Θ).strip := by
    rw [Prolog.strip_sub, Prolog.strip_rename, ← Prolog.strip_sub]
  rw [e, Prolog.sub_sub]
  congr 1
  exact sub_congr u fun v hv => by simp [sub, h v hv]

/-! ## 2. 場合分けの状態

状態 `st` は、割り当て `θ` のもとで次を満たす。`μ` は定理の引数の大きさで、
値の引数は項の大きさ、仮定は導出の高さ。 -/

/-- 仮定 `u` は、導ける。どの位置の導出から来たかで、高さが抑えられる。 -/
def HOk (P : Program) (μ : Nat → Nat) : Origin → Term → Prop
  | none, u => Proves P u
  | some (k, s), u => ∃ m, ProvesN P m u ∧ (if s then m < μ k else m ≤ μ k)

theorem HOk.proves {P μ o u} (h : HOk P μ o u) : Proves P u := by
  cases o with
  | none => exact h
  | some p =>
    obtain ⟨m, h, _⟩ := h
    exact h.proves

theorem HOk.congr {P μ o a b} (e : a.strip = b.strip) (h : HOk P μ o a) : HOk P μ o b := by
  cases o with
  | none => exact Proves.congr e h
  | some p =>
    obtain ⟨m, h, c⟩ := h
    exact ⟨m, .congr e h, c⟩

structure Inv (g : Grammar) (ρ : String → Term → Prop) (P : Program) (t : Thm) (μ : Nat → Nat)
    (st : St) (θ : Nat → Term) : Prop where
  Γ : EnvOk g ρ θ st.Γ
  H : ∀ h ∈ st.H, HOk P μ h.2 (h.1.sub θ)
  data : ∀ k < t.types.length, tsize ((st.σ.apply (.var k)).sub θ) = μ k

/-- 今の場合での、定理の変数の値。 -/
def valueAt (st : St) (θ : Nat → Term) : Nat → Term := fun j => (st.σ.apply (.var j)).sub θ

structure Bounded (t : Thm) (st : St) : Prop where
  V : ∀ j < t.nvars, ∀ v ∈ (st.σ.apply (.var j)).vars, v < st.n
  H : ∀ h ∈ st.H, ∀ v ∈ h.1.vars, v < st.n
  Γ : ∀ p ∈ st.Γ, p.1 < st.n

theorem bounded_ok {t st} (h : st.bounded t = true) : Bounded t st := by
  unfold St.bounded at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
    List.all_eq_true] at h
  refine ⟨fun j hj v hv => ?_, fun x hx v hv => ?_, fun p hp => by simpa using h.2 p hp⟩
  · have := List.all_eq_true.mp (h.1.1 j (List.mem_range.mpr hj)) v hv
    simpa using this
  · have := List.all_eq_true.mp (h.1.2 x hx) v hv
    simpa using this

/-! ## 3. 定理を呼ぶ所と停止性 -/

/-- 位置の順番 `order` の辞書式順序で小さい。 -/
def LexLt : List Nat → (Nat → Nat) → (Nat → Nat) → Prop
  | [], _, _ => False
  | k :: ks, a, b => a k < b k ∨ (a k ≤ b k ∧ LexLt ks a b)

theorem lex_acc : ∀ (order : List Nat) (μ : Nat → Nat), Acc (LexLt order) μ := by
  intro order
  induction order with
  | nil => exact fun μ => ⟨μ, fun _ h => h.elim⟩
  | cons k ks ih =>
    have : ∀ x μ, μ k ≤ x → Acc (LexLt (k :: ks)) μ := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x outer =>
      intro μ hμ
      have inner := ih μ
      induction inner with
      | intro μ _ step =>
      refine ⟨μ, fun μ' h => ?_⟩
      rcases h with h | ⟨h1, h2⟩
      · exact outer (μ' k) (by omega) μ' (Nat.le_refl _)
      · exact step μ' h2 (by omega)
    exact fun μ => this (μ k) μ (Nat.le_refl _)

/-- 記録 `v` が本当のことを言っている。 -/
def VecOk (v : Vec) (μ' μ : Nat → Nat) : Prop :=
  ∀ k, (v[k]? = some (some true) → μ' k < μ k) ∧ (v[k]? = some (some false) → μ' k ≤ μ k)

theorem lexDec_lt {v μ' μ} (h : VecOk v μ' μ) : ∀ order, lexDec order v = true → LexLt order μ' μ := by
  intro order
  induction order with
  | nil => intro h; simp [lexDec] at h
  | cons k ks ih =>
    intro hd
    simp only [lexDec] at hd
    split at hd
    · rename_i e; exact .inl ((h k).1 e)
    · rename_i e; exact .inr ⟨(h k).2 e, ih hd⟩
    · cases hd

theorem properSub_tsize (θ : Nat → Term) (a p : Term) (h : properSub a p = true) :
    tsize (a.sub θ) < tsize (p.sub θ) := by
  induction p using Prolog.Term.induct' with
  | var => simp [properSub] at h
  | node sp l as ih =>
    unfold properSub at h
    rw [List.any_eq_true] at h
    obtain ⟨⟨c, hc⟩, _, h⟩ := h
    have le : tsize (c.sub θ) < tsize ((Term.node sp l as).sub θ) := by
      have : tsize (c.sub θ) ≤ ((as.map (sub θ)).map tsize).sum :=
        le_sum_of_mem' (List.mem_map_of_mem (List.mem_map_of_mem hc))
      simp only [sub, tsize]
      omega
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have e := congrArg tsize (show (a.sub θ).strip = (c.sub θ).strip by
        rw [Prolog.strip_sub, Prolog.strip_sub, Prolog.same_sound a c h])
      rw [tsize_strip, tsize_strip] at e
      omega
    · exact Nat.lt_trans (ih c hc h) le

theorem same_tsize (θ : Nat → Term) (a p : Term) (h : a.same p = true) :
    tsize (a.sub θ) = tsize (p.sub θ) := by
  have e := congrArg tsize (show (a.sub θ).strip = (p.sub θ).strip by
    rw [Prolog.strip_sub, Prolog.strip_sub, Prolog.same_sound a p h])
  rwa [tsize_strip, tsize_strip] at e

/-- 和の比較は正しい。 -/
theorem matchSum_ok {row : Nat → Nat → Option Bool} {f g : Nat → Nat}
    (h : ∀ b a s, row b a = some s → if s then f b < g a else f b ≤ g a) :
    ∀ (bs as : List Nat) (s : Bool), matchSum row bs as = some s →
      if s then (bs.map f).sum < (as.map g).sum else (bs.map f).sum ≤ (as.map g).sum := by
  intro bs
  induction bs with
  | nil =>
    intro as s e
    simp [matchSum] at e
    subst e
    simp
  | cons b bs ih =>
    intro as s e
    simp only [matchSum] at e
    generalize hrs : (as.filterMap fun a =>
      match row b a with
      | none => none
      | some s => (matchSum row bs (as.erase a)).map (s || ·)) = rs at e
    have mem : s ∈ rs := by
      split at e
      · rename_i c
        cases e
        exact List.contains_iff_mem.mp c
      · exact List.mem_of_head? e
    rw [← hrs, List.mem_filterMap] at mem
    obtain ⟨a, ha, e⟩ := mem
    split at e
    · cases e
    rename_i s0 h0
    obtain ⟨s1, h1, e⟩ := Option.map_eq_some_iff.mp e
    have x := h b a s0 h0
    have y := ih _ _ h1
    have total : (as.map g).sum = g a + ((as.erase a).map g).sum := by
      have := ((List.perm_cons_erase ha).map g).sum_nat
      simpa using this
    subst e
    rw [total]
    simp only [List.map_cons, List.sum_cons]
    cases s0 <;> cases s1 <;> simp at x y ⊢ <;> omega

/-- 定理 `i` の、引数の大きさ `μ` での鍵。段ごとの和と、順位。 -/
def key (o : Order) (i : Nat) (μ : Nat → Nat) : Nat → Nat := fun l =>
  if l < o.width then (((o.measures[i]?.getD [])[l]?.getD []).map μ).sum else o.ranks[i]?.getD 0

/-- 鍵が `K` より小さい所では、組のどの定理も言える（帰納法の仮定）。 -/
def Below (g : Grammar) (P : Program) (block : List Thm) (o : Order) (K : Nat → Nat) : Prop :=
  ∀ (i : Nat) (u : Thm), block[i]? = some u → ∀ μ', LexLt (List.range (o.width + 1)) (key o i μ') K →
    ∀ (ρ : String → Term → Prop) (θ : Nat → Term), Typed g ρ u θ →
    (∀ k < u.types.length, tsize (θ k) = μ' k) →
    (∀ (j : Nat) (J : Term), u.hyps[j]? = some J →
      ∃ m, ProvesN P m (J.sub θ) ∧ m ≤ μ' (u.types.length + j)) →
    Concl g ρ P u θ

theorem find_index {α} {p : α → Bool} : ∀ {L : List α} {u : α}, L.find? p = some u →
    ∃ i, L.findIdx? p = some i ∧ L[i]? = some u := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro u h
    rw [List.find?_cons] at h
    cases hp : p a with
    | true =>
      rw [hp] at h
      cases h
      exact ⟨0, by simp [List.findIdx?_cons, hp], rfl⟩
    | false =>
      rw [hp] at h
      obtain ⟨i, hi, hu⟩ := ih h
      exact ⟨i + 1, by simp [List.findIdx?_cons, hp, hi], by simpa using hu⟩

/-- 状態 `st` で定理を呼ぶのは、正しい。 -/
theorem calls_ok {g P t block earlier o self μ ρ st θ} {cs : List (String × List Term × List Pf)}
    (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (ih : Below g P block o (key o self μ))
    (inv : Inv g ρ P t μ st θ) (hnr : ∀ h ∈ st.H, noRigid h.1 = true)
    (hdec : ∀ r ∈ records block t st cs, o.ok self r = true) :
    CallsOk g P (block ++ earlier) θ (st.H.map fun h => rigid h.1) cs := by
  intro q hq u hf ρ' θl hlen hdata htyped hhyps hlink
  rw [List.find?_append] at hf
  cases hb : block.find? (·.name == q.1) with
  | none =>
    rw [hb] at hf
    have mem := List.mem_of_find?_eq_some hf
    exact (he u mem).2 ρ' θl htyped hhyps
  | some u' =>
  rw [hb] at hf
  cases hf
  obtain ⟨c, hc, hu⟩ := find_index hb
  let r : Rec := { callee := c, rows := (List.range u.width).map fun b =>
    (List.range t.width).map fun a => rel t st u q.2.1 q.2.2 b a }
  have dec : o.ok self r = true := by
    refine hdec r (List.mem_filterMap.mpr ⟨q, hq, ?_⟩)
    simp only [hc, hu, r]
  -- 仮定ごとの導出の高さを選ぶ
  have pick : ∀ j : Nat, ∃ m : Nat, ∀ J : Term, u.hyps[j]? = some J →
      ProvesN P m (J.sub θl) ∧ ∀ (a : Nat) (s : Bool),
        rel t st u q.2.1 q.2.2 (u.types.length + j) a = some s →
        if s then m < μ a else m ≤ μ a := by
    intro j
    cases hJ : u.hyps[j]? with
    | none => exact ⟨0, fun J h => by cases h⟩
    | some J =>
    have eq : ∀ a : Nat, rel t st u q.2.1 q.2.2 (u.types.length + j) a =
        match q.2.2[j]? with
        | some (.hyp i) =>
          match st.H[i]? with
          | some (_, some (k, strict)) => if k = a then some strict else none
          | _ => none
        | _ => none := by
      intro a
      unfold rel
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      rfl
    -- 記録がなければ、どの高さでもよい
    have anyh : (∀ a, rel t st u q.2.1 q.2.2 (u.types.length + j) a = none) →
        ∃ m : Nat, ∀ J' : Term, some J = some J' → ProvesN P m (J'.sub θl) ∧
          ∀ (a : Nat) (s : Bool), rel t st u q.2.1 q.2.2 (u.types.length + j) a = some s →
            if s then m < μ a else m ≤ μ a := by
      intro no
      obtain ⟨m, hm⟩ := (hhyps J (List.mem_of_getElem? hJ)).height
      refine ⟨m, fun J' e => ?_⟩
      cases e
      refine ⟨hm, fun a s h => ?_⟩
      rw [no a] at h
      cases h
    cases hs : q.2.2[j]? with
    | none => exact anyh fun a => by rw [eq, hs]
    | some pf =>
    cases pf with
    | rule => exact anyh fun a => by rw [eq, hs]
    | thm => exact anyh fun a => by rw [eq, hs]
    | hyp i =>
    cases hH : st.H[i]? with
    | none => exact anyh fun a => by rw [eq, hs]; simp [hH]
    | some x =>
    obtain ⟨v, origin⟩ := x
    cases origin with
    | none => exact anyh fun a => by rw [eq, hs]; simp [hH]
    | some ks =>
    obtain ⟨k, strict⟩ := ks
    obtain ⟨m, hm, bound⟩ := inv.H _ (List.mem_of_getElem? hH)
    obtain ⟨x, hx, ex⟩ := hlink j i J hs hJ
    rw [List.getElem?_map, hH] at hx
    simp only [Option.map_some, Option.some.injEq] at hx
    subst hx
    rw [unrig_rigid θ v (hnr _ (List.mem_of_getElem? hH))] at ex
    refine ⟨m, fun J' e => ?_⟩
    cases e
    refine ⟨.congr ex.symm hm, fun a s h => ?_⟩
    rw [eq, hs] at h
    simp only [hH] at h
    split at h
    · rename_i hk
      cases h
      subst hk
      exact bound
    · cases h
  let height : Nat → Nat := fun j => Classical.choose (pick j)
  let μ' : Nat → Nat := fun k =>
    if k < u.types.length then tsize (θl k) else height (k - u.types.length)
  -- 記録は本当のことを言っている
  have relOk : ∀ (b a : Nat) (s : Bool), r.rel b a = some s →
      if s then μ' b < μ a else μ' b ≤ μ a := by
    intro b a s h
    have h' : b < u.width ∧ rel t st u q.2.1 q.2.2 b a = some s := by
      unfold Rec.rel at h
      simp only [r] at h
      by_cases hb' : b < u.width
      · by_cases ha : a < t.width
        · simp [hb', ha] at h
          exact ⟨hb', h⟩
        · simp [hb', ha] at h
      · simp [hb'] at h
    obtain ⟨hbw, h⟩ := h'
    by_cases hbd : b < u.types.length
    · have size : μ' b = tsize (θl b) := by simp [μ', hbd]
      unfold rel at h
      rw [if_pos hbd] at h
      split at h
      case isFalse => cases h
      rename_i ha
      split at h
      case h_2 => cases h
      rename_i x hx
      rw [size, hdata b x hx, ← inv.data a ha]
      simp only at h
      split at h
      · rename_i c
        cases h
        exact Nat.le_of_eq (same_tsize θ _ _ c)
      split at h
      · rename_i c
        cases h
        exact properSub_tsize θ _ _ c
      · cases h
    · have eb : u.types.length + (b - u.types.length) = b := by omega
      have size : μ' b = height (b - u.types.length) := by simp [μ', hbd]
      have hj : b - u.types.length < u.hyps.length := by unfold Thm.width at hbw; omega
      have spec := (Classical.choose_spec (pick (b - u.types.length)) _
        (List.getElem?_eq_getElem hj)).2 a s
      change rel t st u q.2.1 q.2.2 (u.types.length + (b - u.types.length)) a = some s →
        (if s then height (b - u.types.length) < μ a else height (b - u.types.length) ≤ μ a) at spec
      rw [size]
      generalize height (b - u.types.length) = m at spec ⊢
      rw [eb] at spec
      exact spec h
  have ok : VecOk (recVec o.width (o.measures[self]?.getD []) (o.measures[c]?.getD [])
      (o.ranks[self]?.getD 0) (o.ranks[c]?.getD 0) r) (key o c μ') (key o self μ) := by
    intro l
    unfold recVec
    by_cases hl : l < o.width
    · have e1 : key o c μ' l = (((o.measures[c]?.getD [])[l]?.getD []).map μ').sum := by
        simp [key, hl]
      have e2 : key o self μ l = (((o.measures[self]?.getD [])[l]?.getD []).map μ).sum := by
        simp [key, hl]
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map,
        List.getElem?_range hl, e1, e2]
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => matchSum_ok relOk _ _ _ h, fun h => matchSum_ok relOk _ _ _ h⟩
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hl)]
      simp only [List.length_map, List.length_range, key, if_neg hl]
      cases e : l - o.width with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        constructor
        · intro h
          split at h
          · assumption
          · cases h
        · intro h
          split at h <;> cases h
      | succ n =>
        simp
  refine ih c u hu μ' (lexDec_lt ok _ dec) ρ' θl htyped (fun k hk => by simp [μ', hk])
    fun j J hJ => ?_
  refine ⟨height j, (Classical.choose_spec (pick j) J hJ).1, ?_⟩
  have : ¬ u.types.length + j < u.types.length := by omega
  simp [μ', this]

theorem rigBelow_node {n sp l as} (h : ∀ s, l = .rule s → as ≠ []) :
    rigBelow n (.node sp l as) = as.all (rigBelow n) := by
  cases l with
  | rule s =>
    cases as with
    | nil => exact absurd rfl (h s rfl)
    | cons => simp [rigBelow]
  | sym => simp [rigBelow]
  | mix => simp [rigBelow]

theorem unrig_below {n : Nat} {θ θ' : Nat → Term} (h : ∀ v < n, θ v = θ' v) (t : Term) :
    rigBelow n t = true → unrig θ t = unrig θ' t := by
  induction t using Prolog.Term.induct' with
  | var => intro _; simp [unrig]
  | node sp l as ih =>
    intro hb
    by_cases c : (∃ s, l = .rule s) ∧ as = []
    · obtain ⟨⟨s, rfl⟩, rfl⟩ := c
      simp only [rigBelow, decide_eq_true_eq] at hb
      simp only [unrig]
      exact h _ hb
    · have c' : ∀ s, l = .rule s → as ≠ [] := fun s e x => c ⟨⟨s, e⟩, x⟩
      rw [unrig_node c', unrig_node c']
      rw [rigBelow_node c', List.all_eq_true] at hb
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (hb a ha)

theorem mapM_sub {θ : Nat → Term} {f : Term → Option Term} {g : Term → Term} :
    ∀ (as bs : List Term), as.mapM f = some bs →
      (∀ a ∈ as, ∀ u, f a = some u → u.sub θ = g a) → bs.map (sub θ) = as.map g := by
  intro as
  induction as with
  | nil => intro bs h _; simp at h; subst h; rfl
  | cons a as ih =>
    intro bs h hf
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some u =>
      cases has : as.mapM f with
      | none => simp [ha, has] at h
      | some us =>
        simp [ha, has] at h
        subst h
        simp only [List.map_cons, hf a (by simp) u ha,
          ih us has fun b hb => hf b (List.mem_cons_of_mem _ hb)]

theorem unrigid_sub (θ : Nat → Term) (t : Term) : ∀ u, unrigid? t = some u →
    u.sub θ = unrig θ t := by
  induction t using Prolog.Term.induct' with
  | var => intro u h; simp [unrigid?] at h
  | node sp l as ih =>
    intro u h
    by_cases c : (∃ s, l = .rule s) ∧ as = []
    · obtain ⟨⟨s, rfl⟩, rfl⟩ := c
      simp only [unrigid?, Option.some.injEq] at h
      subst h
      simp [sub, unrig]
    · have c' : ∀ s, l = .rule s → as ≠ [] := fun s e x => c ⟨⟨s, e⟩, x⟩
      have h' : (as.mapM unrigid?).map (Term.node sp l) = some u := by
        unfold unrigid? at h
        split at h
        · rename_i e; cases e
        · rename_i e
          injection e with _ e1 e2
          exact absurd e2 (c' _ e1)
        · rename_i e
          injection e with e0 e1 e2
          subst e0 e1 e2
          simpa [List.mapM_subtype] using h
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h'
      rw [unrig_node c']
      simp only [sub, Term.node.injEq, true_and]
      exact mapM_sub as bs hbs ih

theorem rigBelow_mono {n m : Nat} (h : n ≤ m) (t : Term) : rigBelow n t = true → rigBelow m t = true := by
  induction t using Prolog.Term.induct' with
  | var => intro _; simp [rigBelow]
  | node sp l as ih =>
    intro hb
    by_cases c : (∃ s, l = .rule s) ∧ as = []
    · obtain ⟨⟨s, rfl⟩, rfl⟩ := c
      simp only [rigBelow, decide_eq_true_eq] at hb ⊢
      omega
    · have c' : ∀ s, l = .rule s → as ≠ [] := fun s e x => c ⟨⟨s, e⟩, x⟩
      rw [rigBelow_node c', List.all_eq_true] at hb ⊢
      exact fun a ha => ih a ha (hb a ha)

theorem rigBelow_rigid {n : Nat} {t : Term} (h : ∀ v ∈ t.vars, v < n) (hr : noRigid t = true) :
    rigBelow n (rigid t) = true := by
  induction t using Prolog.Term.induct' with
  | var x => simpa [rigid, sub, rig, rigBelow] using h x (by simp [Term.vars])
  | node sp l as ih =>
    obtain ⟨hl, ha⟩ := noRigid_node hr
    simp only [rigid, sub]
    rw [rigBelow_node fun s e _ => hl s e, List.all_eq_true]
    intro a m
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
    exact ih b hb (fun v hv => h v (by rw [vars_node]; exact List.mem_flatMap.mpr ⟨b, hb, hv⟩))
      (ha b hb)

theorem checkLet_ok {g P thms H Γ l w G Γn w' ρ θ}
    (hg : g.all (fun d => d.alts.all Poly.noTvar) = true) (hw : ∀ t ∈ thms, Wf t)
    (h : checkLet g P thms H Γ l w = .ok (G, Γn, w'))
    (hΓ : EnvOk g ρ θ Γ) (hΓb : ∀ p ∈ Γ, p.1 < w)
    (hH : HypsOk P θ H) (hHb : ∀ x ∈ H, rigBelow w x = true)
    (hc : CallsOk g P thms θ H ((l.name, l.args, l.subs) :: callsList l.subs)) :
    ∃ θ2 : Nat → Term, (∀ v < w, θ2 v = θ v) ∧ EnvOk g ρ θ2 (Γ ++ Γn) ∧
      (∀ p ∈ Γ ++ Γn, p.1 < w') ∧ HypsOk P θ2 (H ++ [G]) ∧
      (∀ x ∈ H ++ [G], rigBelow w' x = true) ∧ w ≤ w' := by
  unfold checkLet at h
  cases hf : thms.find? (·.name == l.name) with
  | none => rw [hf] at h; cases h
  | some u =>
  rw [hf] at h
  simp only at h
  split at h
  case isFalse => cases h
  rename_i hlen
  split at h
  case isFalse => cases h
  rename_i hslen
  split at h
  case isFalse => cases h
  rename_i hok
  obtain ⟨⟨eqs, m'⟩, hcl, h⟩ := Poly.bind_ok h
  simp only at h
  cases hu : Prolog.unifyList 100000 eqs with
  | fail => rw [hu] at h; cases h
  | outOfFuel => rw [hu] at h; cases h
  | ok σ =>
  rw [hu] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  case isFalse => cases h
  rename_i hchk
  injection h with h
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by
    simpa only [Prod.mk.injEq] using h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
  obtain ⟨⟨hGv, hGb⟩, hUb⟩ := hchk
  have wfu := hw u (List.mem_of_find?_eq_some hf)
  let τ : Nat → Term := fun j =>
    match u.exs.findIdx? (·.1 == j) with
    | some i => rig (w + i)
    | none => (l.args.map rigid)[j]?.getD (.var (w + u.exs.length + j))
  let θl : Nat → Term := fun j => unrig θ (σ.apply (τ j))
  have inst : ∀ (θ : Nat → Term) (x : Term), noRigid x = true →
      unrig θ (σ.apply (x.sub τ)) = x.sub (fun j => unrig θ (σ.apply (τ j))) := by
    intro θ x hx
    rw [Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub θ _ x hx]
    congr 1
    funext j
    rw [← Prolog.apply_eq_sub]
  have notEx : ∀ j, j ∉ u.exIdx → u.exs.findIdx? (·.1 == j) = none := by
    intro j hj
    rw [List.findIdx?_eq_none_iff]
    intro p hp
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun e => hj (List.mem_map.mpr ⟨p, hp, e⟩)
  have nr := (argsOk_sound hok hΓ).1
  have data : ∀ (j : Nat) (a : Term), l.args[j]? = some a → θl j = a.sub θ := by
    intro j a ha
    have hj : j < l.args.length := (List.getElem?_eq_some_iff.mp ha).1
    have ne : j ∉ u.exIdx := fun m => by have := wfu.exs_ge j m; omega
    have : τ j = rigid a := by simp [τ, notEx j ne, ha]
    simp only [θl, this, apply_rigid]
    exact unrig_rigid θ a (nr _ (List.mem_of_getElem? ha))
  have typed := typed_of_args (t := u) hg hok hΓ hlen data
  have solved : Solves σ eqs := fun e hm => Prolog.unify_sound _ _ _ hu e hm
  have hcsubs : CallsOk g P thms θ H (callsList l.subs) :=
    fun q hq => hc q (List.mem_cons_of_mem _ hq)
  have ih := collectList_ok hg hw hΓ hH l.subs _ _ eqs _ hcl (by simpa using hslen) solved hcsubs
  have hyps : ∀ J ∈ u.hyps, Proves P (J.sub θl) := by
    intro J hJ
    rw [← inst θ J (wfu.hyps J hJ)]
    exact ih _ (List.mem_map_of_mem hJ)
  have link : ∀ (j i : Nat) (J : Term), l.subs[j]? = some (.hyp i) → u.hyps[j]? = some J →
      ∃ x, H[i]? = some x ∧ (J.sub θl).strip = (unrig θ x).strip := by
    intro j i J hp hJ
    obtain ⟨x, hx, mem⟩ := collectList_get l.subs _ _ eqs _ j i (J.sub τ) hcl hp
      (by rw [List.getElem?_map, hJ]; rfl)
    refine ⟨x, hx, ?_⟩
    have eg := unrig_congr θ (solved _ mem)
    have e1 := inst θ J (wfu.hyps J (List.mem_of_getElem? hJ))
    rw [(hH x (List.mem_of_getElem? hx)).1 σ] at eg
    have e2 : J.sub θl = unrig θ (σ.apply (J.sub τ)) := e1.symm
    rw [e2]
    exact eg
  obtain ⟨θ', ag, tex, pr⟩ := hc (l.name, l.args, l.subs) List.mem_cons_self u hf _ θl hlen data
    typed hyps link
  -- 受け取った値を足した割り当て
  let θ2 : Nat → Term := fun v => if v < w then θ v else θ' (u.exIdx[v - w]?.getD 0)
  have low : ∀ v < w, θ2 v = θ v := fun v hv => by simp [θ2, hv]
  have len : u.exIdx.length = u.exs.length := by simp [Thm.exIdx]
  have high : ∀ i (hi : i < u.exs.length), θ2 (w + i) = θ' (u.exs[i]).1 := by
    intro i hi
    simp only [θ2]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    simp [Thm.exIdx, hi]
  have hG : (unrig θ2 (σ.apply (u.goal.sub τ))).strip = (u.goal.sub θ').strip := by
    rw [inst θ2 u.goal wfu.goal]
    simp only [Prolog.strip_sub]
    refine sub_congr _ fun j hj => ?_
    rw [vars_strip] at hj
    by_cases m : j ∈ u.exIdx
    · have some_i : ∃ i, u.exs.findIdx? (·.1 == j) = some i := by
        cases e : u.exs.findIdx? (·.1 == j) with
        | some i => exact ⟨i, rfl⟩
        | none =>
          rw [List.findIdx?_eq_none_iff] at e
          obtain ⟨p, hp, ep⟩ := List.mem_map.mp m
          have := e p hp
          simp [ep] at this
      obtain ⟨i, hi⟩ := some_i
      have hi' := List.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨hlt, he, _⟩ := hi'
      have : τ j = rig (w + i) := by simp [τ, hi]
      rw [this]
      have fix : σ.apply (rig (w + i)) = rig (w + i) := by
        have e : rigid (Term.var (w + i)) = rig (w + i) := by simp [rigid, sub]
        rw [← e]
        exact apply_rigid σ _
      rw [fix, unrig_rig, high i hlt]
      simp only [beq_iff_eq] at he
      rw [he]
    · have hb : rigBelow w (σ.apply (τ j)) = true := by
        have := List.all_eq_true.mp hUb j hj
        rw [Bool.or_eq_true] at this
        rcases this with c | c
        · exact absurd (List.contains_iff_mem.mp c) m
        · exact c
      rw [unrig_below low _ hb, ag j m]
  refine ⟨θ2, low, ?_, ?_, ?_, ?_, by omega⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [low _ (hΓb p hp)]; exact hΓ p hp
    · obtain ⟨i, hi, e⟩ := List.mem_mapIdx.mp hp
      subst e
      simp only
      rw [high i hi]
      exact Poly.HasType.subst _ hg (fun _ _ h => h) (tex _ (List.getElem_mem hi))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have := hΓb p hp; omega
    · obtain ⟨i, hi, e⟩ := List.mem_mapIdx.mp hp
      subst e
      simp only
      omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · refine ⟨(hH x hx).1, ?_⟩
      rw [unrig_below low x (hHb x hx)]
      exact (hH x hx).2
    · simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨fun σ' => ?_, .congr hG.symm pr⟩
      rw [Prolog.apply_eq_sub]
      have nov := List.isEmpty_iff.mp hGv
      have := sub_congr (θ := fun n => σ'.apply (.var n)) (θ' := Term.var)
        (σ.apply (u.goal.sub τ)) (fun x hx => by
          exact absurd (show x ∈ ([] : List Nat) from nov ▸ hx) (by simp))
      rw [Prolog.sub_var] at this
      exact this
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hHb x hx
      exact rigBelow_mono (by omega) x this
    · simp only [List.mem_singleton] at hx
      subst hx
      exact hGb

/-! ## 4. 葉と、状態を進める操作 -/

theorem checkDone_ok {g P block thms t st label pf vs ρ θ}
    (hg : g.all (fun d => d.alts.all Poly.noTvar) = true) (hw : ∀ u ∈ thms, Wf u) (wf : Wf t)
    (h : checkDone g P block thms t st label pf = .ok vs) (hΓ : EnvOk g ρ θ st.Γ)
    (hH : ∀ x ∈ st.H, Proves P (x.1.sub θ))
    (hc : (∀ x ∈ st.H, noRigid x.1 = true) → vs = records block t st (calls (pf.subst st.σ)) →
      CallsOk g P thms θ (st.H.map fun h => rigid h.1) (calls (pf.subst st.σ))) :
    Concl g ρ P t (valueAt st θ) := by
  unfold checkDone at h
  split at h
  case isFalse => cases h
  rename_i hchk
  simp only at h
  split at h
  · cases h
  rename_i eqs m' hcol
  split at h
  case h_2 => cases h
  rename_i σ hu
  split at h
  case isFalse => cases h
  rename_i hex
  injection h with h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hchk
  obtain ⟨hnrH, hnrV⟩ := hchk
  have hH' : HypsOk P θ (st.H.map fun h => rigid h.1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine ⟨fun σ' => apply_rigid σ' _, ?_⟩
    rw [unrig_rigid θ _ (hnrH y hy)]
    exact hH y hy
  let V : Nat → Term := fun j => st.σ.apply (.var j)
  let τ : Nat → Term := fun j => if t.exIdx.contains j then .var (st.n + j) else rigid (V j)
  let θ' : Nat → Term := fun v =>
    if t.exIdx.contains v then unrig θ (σ.apply (.var (st.n + v))) else (V v).sub θ
  have pr := collect_ok hg hw hΓ hH' (pf.subst st.σ) _ _ eqs m' hcol (σ := σ)
    (fun e hm => Prolog.unify_sound _ _ _ hu e hm) (hc hnrH h.symm)
  have inst : unrig θ (σ.apply (t.goal.sub τ)) = t.goal.sub θ' := by
    rw [Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub θ _ _ wf.goal]
    refine sub_congr _ fun j hj => ?_
    rw [← Prolog.apply_eq_sub]
    by_cases m : j ∈ t.exIdx
    · simp [τ, θ', m]
    · simp only [τ, θ', List.contains_iff_mem, m, ↓reduceIte, apply_rigid]
      refine unrig_rigid θ _ ?_
      have := hnrV j hj
      rw [Bool.or_eq_true] at this
      rcases this with c | c
      · exact absurd (List.contains_iff_mem.mp c) m
      · exact c
  change Proves P (unrig θ (σ.apply (t.goal.sub τ))) at pr
  rw [inst] at pr
  refine ⟨θ', fun v hv => by simp [θ', hv, valueAt, V], fun p hp => ?_, pr⟩
  have mem : p.1 ∈ t.exIdx := List.mem_map.mpr ⟨p, hp, rfl⟩
  have := List.all_eq_true.mp hex p hp
  split at this
  case h_2 => cases this
  rename_i u hun
  have ht := Poly.has_sound st.Γ θ hΓ u _ this
  rw [unrigid_sub θ _ u hun] at ht
  simpa [θ', mem] using ht

theorem stepObtain_ok {g P thms t st call names st' ρ θ μ}
    (hg : g.all (fun d => d.alts.all Poly.noTvar) = true) (hw : ∀ u ∈ thms, Wf u)
    (h : stepObtain g P thms t st call names = .ok st') (hb : Bounded t st)
    (inv : Inv g ρ P t μ st θ) (nd_le : t.types.length ≤ t.nvars)
    (hc : (∀ x ∈ st.H, noRigid x.1 = true) → CallsOk g P thms θ (st.H.map fun h => rigid h.1)
      (((call.subst st.σ).name, (call.subst st.σ).args, (call.subst st.σ).subs) ::
        callsList (call.subst st.σ).subs)) :
    ∃ θ2, Inv g ρ P t μ st' θ2 ∧ ∀ j < t.nvars, valueAt st' θ2 j = valueAt st θ j := by
  unfold stepObtain at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  case isFalse => cases h
  rename_i hchk
  split at h
  · cases h
  rename_i r hlet
  obtain ⟨G, Γn, n⟩ := r
  simp only at h
  split at h
  case h_2 => cases h
  rename_i G' hG
  split at h
  case isFalse => cases h
  rename_i hnrG
  injection h with h
  subst h
  rw [Bool.and_eq_true, List.all_eq_true] at hchk
  have hnr : ∀ x ∈ st.H, noRigid x.1 = true := hchk.2
  have hH : HypsOk P θ (st.H.map fun h => rigid h.1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine ⟨fun σ' => apply_rigid σ' _, ?_⟩
    rw [unrig_rigid θ _ (hnr y hy)]
    exact (inv.H y hy).proves
  have hHb : ∀ x ∈ st.H.map (fun h => rigid h.1), rigBelow st.n x = true := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact rigBelow_rigid (hb.H y hy) (hnr y hy)
  obtain ⟨θ2, low, hΓ2, _, hH2, _, _⟩ := checkLet_ok hg hw hlet inv.Γ hb.Γ hH hHb (hc hnr)
  have same : ∀ u : Term, (∀ v ∈ u.vars, v < st.n) → u.sub θ2 = u.sub θ :=
    fun u h => sub_congr u fun v hv => low v (h v hv)
  have vals : ∀ j < t.nvars, (st.σ.apply (.var j)).sub θ2 = (st.σ.apply (.var j)).sub θ :=
    fun j hj => same _ (hb.V j hj)
  refine ⟨θ2, ⟨hΓ2, ?_, fun k hk => ?_⟩, vals⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [same _ (hb.H x hx)]
      exact inv.H x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      show Proves P (G'.sub θ2)
      rw [unrigid_sub θ2 G G' hG]
      exact (hH2 G (by simp)).2
  · show tsize ((st.σ.apply (.var k)).sub θ2) = μ k
    rw [vals k (by omega)]
    exact inv.data k hk

theorem advance_ok {g P t st σ n new names st' ρ θ θ' μ}
    (h : St.advance g st σ n new names = .ok st') (hb : Bounded t st) (inv : Inv g ρ P t μ st θ)
    (nd_le : t.types.length ≤ t.nvars) (low : ∀ v < st.n, θ' v = θ v)
    (mg : MoreGeneral θ' σ) (hnew : ∀ x ∈ new, HOk P μ x.2 (x.1.sub θ')) :
    Inv g ρ P t μ st' θ' ∧ ∀ j < t.nvars, (valueAt st' θ' j).strip = (valueAt st θ j).strip := by
  unfold St.advance at h
  split at h
  · cases h
  rename_i Γ hbind
  injection h with h
  subst h
  have same : ∀ u : Term, (∀ v ∈ u.vars, v < st.n) → u.sub θ' = u.sub θ :=
    fun u h => sub_congr u fun v hv => low v (h v hv)
  have vals : ∀ j < t.nvars,
      (((st.σ ++ σ).apply (.var j)).sub θ').strip = ((st.σ.apply (.var j)).sub θ).strip := by
    intro j hj
    rw [Prolog.apply_append, absorb mg, same _ (hb.V j hj)]
  refine ⟨⟨?_, ?_, fun k hk => ?_⟩, vals⟩
  · refine Poly.bindAll_sound hbind ?_ (by intro p hp; cases hp)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    refine (Poly.hasType_strip _ _).mp ?_
    show HasType g ρ x.2 ((σ.apply (.var x.1)).sub θ').strip
    rw [← mg x.1, low _ (hb.Γ x hx)]
    exact (inv.Γ x hx).strip
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    refine HOk.congr (absorb mg x.1).symm ?_
    rcases List.mem_append.mp hx with hx | hx
    · rw [same _ (hb.H x hx)]
      exact inv.H x hx
    · exact hnew x hx
  · have e := congrArg tsize (vals k (by omega))
    rw [tsize_strip, tsize_strip] at e
    exact e.trans (inv.data k hk)

theorem splitRule_ok {g P t st i r names o J c ρ0 μ ρ θ orig}
    (h : St.splitRule g P st i r names = .ok o) (hb : Bounded t st) (inv : Inv g ρ P t μ st θ)
    (nd_le : t.types.length ≤ t.nvars)
    (hi : st.H[i]? = some (J, orig)) (hr : P[r]? = some c)
    (head : (c.head.sub ρ0).strip = (J.sub θ).strip)
    (prem : ∀ b ∈ c.body, HOk P μ (orig.map fun p => (p.1, true)) (b.sub ρ0)) :
    ∃ st', o = some st' ∧ ∃ θ', Inv g ρ P t μ st' θ' ∧
      ∀ j < t.nvars, (valueAt st' θ' j).strip = (valueAt st θ j).strip := by
  unfold St.splitRule at h
  simp only [hi, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  case isFalse => cases h
  have Jb : ∀ v ∈ J.vars, v < st.n := hb.H _ (List.mem_of_getElem? hi)
  have solved : Unifies (ext θ st.n ρ0) [(J, Prolog.rename st.n none c.head)] := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [sub_ext J Jb, rename_sub (ρ := ρ0) c.head fun v _ => by
      simp only [ext]; rw [if_neg (by omega), Nat.add_sub_cancel_left]]
    exact head.symm
  obtain ⟨nf, mg⟩ := unify_complete _ 100000 _ solved
  unfold unifies at h
  split at h
  · rename_i hu
    exact absurd hu nf
  · cases h
  rename_i σ hu
  split at h
  · cases h
  rename_i st' hadv
  injection h with h
  have low : ∀ v < st.n, ext θ st.n ρ0 v = θ v := fun v hv => by simp [ext, hv]
  have new : ∀ x ∈ c.body.map (fun b => (Prolog.rename st.n none b,
      orig.map fun p => (p.1, true))), HOk P μ x.2 (x.1.sub (ext θ st.n ρ0)) := by
    intro x hx
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hx
    refine HOk.congr (rename_sub (ρ := ρ0) b fun v _ => ?_).symm (prem b hb')
    simp only [ext]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  obtain ⟨inv', vals⟩ := advance_ok hadv hb inv nd_le low (mg σ hu) new
  exact ⟨st', h.symm, _, inv', vals⟩

theorem splitData_ok {g P t st x l k names st' sp us μ ρ θ}
    (h : St.splitData g st x l k names = .ok st') (hb : Bounded t st) (inv : Inv g ρ P t μ st θ)
    (nd_le : t.types.length ≤ t.nvars) (hx : x < st.n)
    (hv : θ x = .node sp l us) (hk : us.length = k) :
    ∃ θ', Inv g ρ P t μ st' θ' ∧
      ∀ j < t.nvars, (valueAt st' θ' j).strip = (valueAt st θ j).strip := by
  unfold St.splitData at h
  simp only at h
  let ρ0 : Nat → Term := fun i => us[i]?.getD (.var 0)
  have low : ∀ v < st.n, ext θ st.n ρ0 v = θ v := fun v hv => by simp [ext, hv]
  have mg : MoreGeneral (ext θ st.n ρ0)
      [(x, .node none l ((List.range k).map fun i => .var (st.n + i)))] := by
    intro y
    by_cases e : y = x
    · subst e
      have : ((List.range k).map fun i => Term.var (st.n + i)).map (sub (ext θ st.n ρ0)) = us := by
        refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
        simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply, sub]
        simp only [ext]
        rw [if_neg (by omega), Nat.add_sub_cancel_left]
        simp [ρ0, h2]
      rw [low y hx, hv]
      simp only [Prolog.Subst.apply, Prolog.Term.single, ↓reduceIte, sub, this, strip]
    · simp only [Prolog.Subst.apply, Prolog.Term.single, if_neg e, sub]
  obtain ⟨inv', vals⟩ := advance_ok h hb inv nd_le low mg (by simp)
  exact ⟨_, inv', vals⟩

/-! ## 5. 木の検査の健全性 -/

/-- 子の結論は、親の結論になる。 -/
theorem lift {g ρ P t st st' θ θ'} (wf : Wf t)
    (vals : ∀ j < t.nvars, (valueAt st' θ' j).strip = (valueAt st θ j).strip)
    (c : Concl g ρ P t (valueAt st' θ')) : Concl g ρ P t (valueAt st θ) := by
  obtain ⟨θc, ag, ty, pr⟩ := c
  refine ⟨fun v => if v ∈ t.exIdx then θc v else valueAt st θ v, fun v hv => by simp [hv],
    fun p hp => ?_, .congr ?_ pr⟩
  · have m : p.1 ∈ t.exIdx := List.mem_map.mpr ⟨p, hp, rfl⟩
    simpa [m] using ty p hp
  · simp only [Prolog.strip_sub]
    refine sub_congr _ fun v hv => ?_
    rw [vars_strip] at hv
    by_cases m : v ∈ t.exIdx
    · simp [m]
    · have : v < t.nvars := by
        have := lt_bound (L := t.goal :: t.hyps) (List.mem_cons_self) hv
        unfold Thm.nvars
        omega
      simp only [m, ↓reduceIte, ag v m, vals v this]

variable {g : Grammar} {P : Program} {t : Thm} {block earlier : List Thm} {o : Order} {self : Nat}
  {μ : Nat → Nat} {ρ : String → Term → Prop}

mutual
theorem checkBody_ok (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (hb' : ∀ e ∈ block, Wf e) (wf : Wf t)
    (ih : Below g P block o (key o self μ)) :
    ∀ (b : Body) (st : St) (vs : List Rec), checkBody g P block (block ++ earlier) t b st = .ok vs →
      (∀ r ∈ vs, o.ok self r = true) → ∀ θ, Inv g ρ P t μ st θ →
      Concl g ρ P t (valueAt st θ)
  | .done label pf, st, vs => by
    intro h hd θ inv
    simp only [checkBody] at h
    have hw : ∀ u ∈ block ++ earlier, Wf u := fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact hb' u hu
      · exact (he u hu).1
    exact checkDone_ok hg hw wf h inv.Γ (fun x hx => (inv.H x hx).proves) fun hnr e =>
      calls_ok he ih inv hnr (e ▸ hd)
  | .obtain label call names rest, st, vs => by
    intro h hd θ inv
    simp only [checkBody] at h
    have hw : ∀ u ∈ block ++ earlier, Wf u := fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact hb' u hu
      · exact (he u hu).1
    split at h
    · cases h
    rename_i st' hs
    split at h
    · cases h
    rename_i ws hrest
    injection h with h
    have nd_le : t.types.length ≤ t.nvars := by unfold Thm.nvars; omega
    have hb : st.bounded t = true := by
      unfold stepObtain at hs
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hs
      split at hs
      case isTrue c =>
        rw [Bool.and_eq_true] at c
        exact c.1
      case isFalse => cases hs
    obtain ⟨θ2, inv2, vals⟩ := stepObtain_ok hg hw hs (bounded_ok hb) inv nd_le fun hnr =>
      calls_ok he ih inv hnr fun v hv => hd v (h ▸ List.mem_append_left _ hv)
    have r := checkBody_ok hg he hb' wf ih rest st' ws hrest
      (fun v hv => hd v (h ▸ List.mem_append_right _ hv)) θ2 inv2
    exact lift wf (fun j hj => by rw [vals j hj]) r
  | .split label i bs, st, vs => by
    intro h hd θ inv
    simp only [checkBody] at h
    split at h
    · cases h
    rename_i J orig hi
    split at h
    case isFalse => cases h
    rename_i hchk
    split at h
    · cases h
    rename_i hcov
    rw [Bool.and_eq_true] at hchk
    have hb := bounded_ok hchk.1
    -- 仮定を作った規則を取り出す
    have hok := inv.H _ (List.mem_of_getElem? hi)
    have : ∃ (r : Nat) (c : Clause) (ρ0 : Nat → Term), P[r]? = some c ∧ (c.head.sub ρ0).strip = (J.sub θ).strip ∧
        ∀ b ∈ c.body, HOk P μ (orig.map fun p => (p.1, true)) (b.sub ρ0) := by
      cases orig with
      | none =>
        obtain ⟨n, hn⟩ := Proves.height (show Proves P (J.sub θ) from hok)
        obtain ⟨r, c, ρ0, m, _, hr, e, hb⟩ := hn.inv
        exact ⟨r, c, ρ0, hr, e, fun b hm => (hb b hm).proves⟩
      | some ks =>
        obtain ⟨k, s⟩ := ks
        obtain ⟨n, hn, bnd⟩ := hok
        obtain ⟨r, c, ρ0, m, hm, hr, e, hb⟩ := hn.inv
        refine ⟨r, c, ρ0, hr, e, fun b hb' => ⟨m, hb b hb', ?_⟩⟩
        cases s <;> simp at bnd ⊢ <;> omega
    obtain ⟨r, c, ρ0, hr, ehead, prem⟩ := this
    have mem : r ∈ bs.rules := by
      have := List.find?_eq_none.mp hcov r
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
      by_cases m : r ∈ bs.rules
      · exact m
      exfalso
      apply this
      have solved : Unifies (ext θ st.n ρ0) [(J, Prolog.rename st.n none c.head)] := by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        rw [sub_ext J (hb.H _ (List.mem_of_getElem? hi)), rename_sub (ρ := ρ0) c.head fun v _ => by
          simp only [ext]; rw [if_neg (by omega), Nat.add_sub_cancel_left]]
        exact ehead.symm
      have nf := (unify_complete _ 100000 _ solved).1
      simp only [hr, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, m,
        decide_false, true_and]
      unfold unifies
      split
      · rename_i hu; exact absurd hu nf
      · rfl
    exact checkRules_ok hg he hb' wf ih i bs st vs h hd θ inv hb r mem J orig c ρ0 hi hr ehead prem
  | .data label x bs, st, vs => by
    intro h hd θ inv
    simp only [checkBody] at h
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i S hS
    split at h
    case isFalse => cases h
    rename_i hchk
    rw [Bool.and_eq_true, List.all_eq_true] at hchk
    have hb := bounded_ok hchk.1
    have mem : (x, T) ∈ st.Γ := by
      obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.mp hT
      rw [e]; simp
    obtain ⟨s, hs, fit⟩ := Poly.shapes_complete (inv.Γ _ mem) _ _ hS
    have := hchk.2 s hs
    split at this
    case h_2 => cases this
    rename_i l As
    obtain ⟨_, sp, us, hv, hlen, _⟩ := fit
    exact checkCtors_ok hg he hb' wf ih x bs st vs h hd θ inv hb (hb.Γ _ mem) l As.length
      (by
        obtain ⟨c, hm, e⟩ := List.any_eq_true.mp this
        exact of_decide_eq_true e ▸ hm) sp us hv hlen.symm

theorem checkRules_ok (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (hb' : ∀ e ∈ block, Wf e) (wf : Wf t)
    (ih : Below g P block o (key o self μ)) (i : Nat) :
    ∀ (bs : Branches) (st : St) (vs : List Rec), checkRules g P block (block ++ earlier) t i bs st = .ok vs →
      (∀ r ∈ vs, o.ok self r = true) → ∀ θ, Inv g ρ P t μ st θ → Bounded t st →
      ∀ r ∈ bs.rules, ∀ (J : Term) (orig : Origin) (c : Prolog.Clause) (ρ0 : Nat → Term),
      st.H[i]? = some (J, orig) → P[r]? = some c → (c.head.sub ρ0).strip = (J.sub θ).strip →
      (∀ b ∈ c.body, HOk P μ (orig.map fun p => (p.1, true)) (b.sub ρ0)) →
      Concl g ρ P t (valueAt st θ)
  | .nil, _, _ => by
    intro _ _ _ _ _ r hr
    simp [Branches.rules] at hr
  | .cons r' _ _ names b rest, st, vs => by
    intro h hd θ inv hb r hr J orig c ρ0 hi hP ehead prem
    simp only [checkRules] at h
    have nd_le : t.types.length ≤ t.nvars := by unfold Thm.nvars; omega
    split at h
    · cases h
    · rename_i hsplit
      by_cases e : r = r'
      · subst e
        obtain ⟨st', ho, _⟩ := splitRule_ok hsplit hb inv nd_le hi hP ehead prem
        cases ho
      · have : r ∈ rest.rules := by simpa [Branches.rules, e] using hr
        exact checkRules_ok hg he hb' wf ih i rest st vs h hd θ inv hb r this J orig c ρ0 hi hP ehead prem
    · rename_i st' hsplit
      split at h
      · cases h
      rename_i vs1 hbody
      split at h
      · cases h
      rename_i ws hrest
      injection h with h
      by_cases e : r = r'
      · subst e
        obtain ⟨st2, ho, θ', inv', vals⟩ := splitRule_ok hsplit hb inv nd_le hi hP ehead prem
        cases ho
        have res := checkBody_ok hg he hb' wf ih b st' vs1 hbody
          (fun v hv => hd v (h ▸ List.mem_append_left _ hv)) θ' inv'
        exact lift wf vals res
      · have : r ∈ rest.rules := by simpa [Branches.rules, e] using hr
        exact checkRules_ok hg he hb' wf ih i rest st ws hrest
          (fun v hv => hd v (h ▸ List.mem_append_right _ hv)) θ inv hb r this J orig c ρ0 hi hP
          ehead prem

theorem checkCtors_ok (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (hb' : ∀ e ∈ block, Wf e) (wf : Wf t)
    (ih : Below g P block o (key o self μ)) (x : Nat) :
    ∀ (bs : Branches) (st : St) (vs : List Rec), checkCtors g P block (block ++ earlier) t x bs st = .ok vs →
      (∀ r ∈ vs, o.ok self r = true) → ∀ θ, Inv g ρ P t μ st θ → Bounded t st → x < st.n →
      ∀ (l : Label) (k : Nat), (l, k) ∈ bs.ctors → ∀ sp us, θ x = .node sp l us → us.length = k →
      Concl g ρ P t (valueAt st θ)
  | .nil, _, _ => by
    intro _ _ _ _ _ _ l k hm
    simp [Branches.ctors] at hm
  | .cons _ l' k' names b rest, st, vs => by
    intro h hd θ inv hb hx l k hm sp us hv hlen
    simp only [checkCtors] at h
    have nd_le : t.types.length ≤ t.nvars := by unfold Thm.nvars; omega
    split at h
    · cases h
    rename_i st' hsplit
    split at h
    · cases h
    rename_i vs1 hbody
    split at h
    · cases h
    rename_i ws hrest
    injection h with h
    by_cases e : (l, k) = (l', k')
    · cases e
      obtain ⟨θ', inv', vals⟩ := splitData_ok hsplit hb inv nd_le hx hv hlen
      have res := checkBody_ok hg he hb' wf ih b st' vs1 hbody
        (fun v hv => hd v (h ▸ List.mem_append_left _ hv)) θ' inv'
      exact lift wf vals res
    · have : (l, k) ∈ rest.ctors := by
        rcases List.mem_cons.mp hm with c | c
        · exact absurd c e
        · exact c
      exact checkCtors_ok hg he hb' wf ih x rest st ws hrest
        (fun v hv => hd v (h ▸ List.mem_append_right _ hv)) θ inv hb hx l k this sp us hv hlen
end

/-! ## まとめ -/

theorem stmt_wf {g earlier t} (h : checkStmt g earlier t = .ok ()) :
    Wf t ∧ g.all (fun d => d.alts.all Poly.noTvar) = true := by
  unfold checkStmt at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  case isFalse => cases h
  rename_i hnr
  split at h
  case isFalse => cases h
  rename_i hg
  split at h
  case isTrue => cases h
  split at h
  case isFalse => cases h
  rename_i hex
  rw [Bool.and_eq_true, List.all_eq_true] at hnr
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hex
  refine ⟨⟨hnr.1, hnr.2, fun v hv => by simpa using hex.1.2 v hv,
    of_decide_eq_true hex.1.1, fun J hJ v hv m => ?_⟩, hg⟩
  have := List.all_eq_true.mp (hex.2 J hJ) v hv
  simp [m] at this

theorem checkBodies_ok {g P block earlier} : ∀ (ts : List Thm) (rss : List (List Rec)),
    checkBodies g P block earlier ts = .ok rss → ∀ (i : Nat) (t : Thm), ts[i]? = some t →
      checkStmt g earlier t = .ok () ∧ ∃ rs, rss[i]? = some rs ∧
        checkBody g P block (block ++ earlier) t t.body (.init t) = .ok rs := by
  intro ts
  induction ts with
  | nil => simp
  | cons a ts ih =>
    intro rss h i t ht
    unfold checkBodies at h
    split at h
    · cases h
    rename_i hstmt
    split at h
    · cases h
    rename_i rs hbody
    split at h
    · cases h
    rename_i rest hrest
    cases h
    cases i with
    | zero =>
      cases ht
      exact ⟨hstmt, rs, rfl, hbody⟩
    | succ i => exact ih rest hrest i t ht

theorem block_holds {g P earlier block find} (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e)
    (h : checkBlock g P earlier block find = .ok ()) : ∀ t ∈ block, Wf t ∧ Holds g P t := by
  unfold checkBlock at h
  simp only at h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i rss hbodies
  split at h
  case isFalse => cases h
  rename_i hdec
  have all := checkBodies_ok block rss hbodies
  have wfs : ∀ e ∈ block, Wf e := fun e hm => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact (stmt_wf (all i e hi).1).1
  generalize find rss = o at hdec
  -- 鍵の辞書式順序で帰納する
  have main : ∀ (K : Nat → Nat) (i : Nat) (t : Thm), block[i]? = some t →
      ∀ (μ : Nat → Nat), key o i μ = K →
      ∀ (ρ : String → Term → Prop) (θ : Nat → Term), Typed g ρ t θ →
      (∀ k < t.types.length, tsize (θ k) = μ k) →
      (∀ (j : Nat) (J : Term), t.hyps[j]? = some J →
        ∃ m, ProvesN P m (J.sub θ) ∧ m ≤ μ (t.types.length + j)) →
      Concl g ρ P t θ := by
    intro K
    induction lex_acc (List.range (o.width + 1)) K with
    | intro K _ ih =>
    intro i t ht μ hK ρ θ typed hdata hhyps
    subst hK
    have below : Below g P block o (key o i μ) := fun i' u hu μ' hlt =>
      ih _ hlt i' u hu μ' rfl
    obtain ⟨hstmt, rs, hrs, hbody⟩ := all i t ht
    obtain ⟨wf, hg⟩ := stmt_wf hstmt
    have dec : ∀ r ∈ rs, o.ok i r = true := by
      have : rs.all (o.ok i) = true := by
        refine List.all_eq_true.mp hdec _ (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
        rw [List.getElem?_mapIdx, hrs]
        rfl
      exact List.all_eq_true.mp this
    have inv : Inv g ρ P t μ (.init t) θ := by
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
        exact typed (t.types[j], θ j) (List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩)
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hx
        obtain ⟨m, hm, le⟩ := hhyps j _ (List.getElem?_eq_getElem hj)
        exact ⟨m, hm, by simpa using le⟩
      · simpa [St.init, Prolog.Subst.apply, sub] using hdata k hk
    have res := checkBody_ok (μ := μ) (ρ := ρ) hg he wfs wf below t.body _ rs hbody dec θ inv
    have e : valueAt (.init t) θ = θ := by
      funext j
      simp [valueAt, St.init, Prolog.Subst.apply, sub]
    rwa [e] at res
  intro t hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨wfs t hm, fun ρ θ typed hyps => ?_⟩
  have heights : ∀ j : Nat, ∃ m : Nat, ∀ J : Term, t.hyps[j]? = some J → ProvesN P m (J.sub θ) := by
    intro j
    cases hJ : t.hyps[j]? with
    | none => exact ⟨0, fun J h => by cases h⟩
    | some J =>
      obtain ⟨m, hm⟩ := (hyps J (List.mem_of_getElem? hJ)).height
      exact ⟨m, fun J' e => by cases e; exact hm⟩
  let μ : Nat → Nat := fun k =>
    if k < t.types.length then tsize (θ k)
    else Classical.choose (heights (k - t.types.length))
  refine main _ i t hi μ rfl ρ θ typed (fun k hk => by simp [μ, hk]) fun j J hJ => ?_
  refine ⟨_, Classical.choose_spec (heights j) J hJ, ?_⟩
  have : ¬ t.types.length + j < t.types.length := by omega
  simp [μ, this]

theorem compileBlock_mem {src thms} : ∀ (ds : List Decl) (ts : List Thm),
    compileBlock src thms ds = .ok ts → ∀ d ∈ ds, ∃ body, { d.thm with body } ∈ ts := by
  intro ds
  induction ds with
  | nil => simp
  | cons a ds ih =>
    intro ts h d hd
    unfold compileBlock at h
    simp only at h
    split at h
    · cases h
    rename_i body _
    split at h
    · cases h
    rename_i rest hrest
    cases h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨body, List.mem_cons_self⟩
    · obtain ⟨b, hb⟩ := ih rest hrest d hd
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

theorem checkDecls_sound {src : Poly.Source} : ∀ (groups : List (List Decl)) (earlier : List Thm),
    (∀ e ∈ earlier, Wf e ∧ Holds src.grammar src.program e) →
    checkDecls src earlier groups = .ok () →
    ∀ ds ∈ groups, ∀ d ∈ ds, Holds src.grammar src.program d.thm := by
  intro groups
  induction groups with
  | nil => simp
  | cons ds0 rest ih =>
    intro earlier he h ds hds d hd
    unfold checkDecls at h
    split at h
    · cases h
    rename_i ts hts
    split at h
    · cases h
    rename_i hok
    have hb := block_holds he hok
    rcases List.mem_cons.mp hds with rfl | hds
    · obtain ⟨body, m⟩ := compileBlock_mem ds ts hts d hd
      exact (hb _ m).2
    · refine ih (ts ++ earlier) (fun e hm => ?_) h ds hds d hd
      rcases List.mem_append.mp hm with hm | hm
      · exact hb e hm
      · exact he e hm

/-- エラーがなければ、書いたどの定理も言える。型変数がどんな型でも、値の引数の型の
どんな値についても、仮定が規則だけで導けるなら、「ある」値があって、判断が規則だけで導ける。 -/
theorem errors_sound (src : Source) (h : errors src = []) :
    ∀ d ∈ src.decls, Holds src.poly.grammar src.poly.program d.thm := by
  intro d hd
  unfold errors at h
  simp only at h
  split at h
  · rename_i ne
    rw [h] at ne
    simp at ne
  split at h
  · cases h
  rename_i covered
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  have hlt : i < src.decls.length := (List.getElem?_eq_some_iff.mp hi).1
  have : (groups src.decls).any (·.contains i) = true := by
    have all : (List.range src.decls.length).all
        (fun i => (groups src.decls).any (·.contains i)) = true := by simpa using covered
    exact List.all_eq_true.mp all i (List.mem_range.mpr hlt)
  obtain ⟨gr, hgr, hc⟩ := List.any_eq_true.mp this
  split at h
  · rename_i hok
    exact checkDecls_sound _ [] (by simp) hok _ (List.mem_map.mpr ⟨gr, hgr, rfl⟩) d
      (List.mem_filterMap.mpr ⟨i, List.contains_iff_mem.mp hc, hi⟩)
  · cases h

end Dep
