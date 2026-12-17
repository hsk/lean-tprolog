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
    ∃ (r : Nat) (c : Clause) (ρ : Nat → Term) (m : Nat), n = m + 1 ∧ P[r]? = some c ∧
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
    (∀ i J rest, q.2.2.head? = some (.hyp i) → t.hyps = J :: rest →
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

theorem collectList_head {g P thms H Γ i pfs goal goals n eqs m}
    (h : collectList g P thms H Γ (.hyp i :: pfs) (goal :: goals) n = .ok (eqs, m)) :
    ∃ x, H[i]? = some x ∧ (goal, x) ∈ eqs := by
  simp only [collectList] at h
  obtain ⟨⟨a, n1⟩, h1, h2⟩ := Poly.bind_ok h
  obtain ⟨⟨b, n2⟩, _, h3⟩ := Poly.bind_ok h2
  cases h3
  simp only [collect] at h1
  cases hi : H[i]? with
  | none => rw [hi] at h1; cases h1
  | some x =>
    rw [hi] at h1
    cases h1
    exact ⟨x, rfl, by simp⟩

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
    have link : ∀ i J rest, subs.head? = some (.hyp i) → t.hyps = J :: rest →
        ∃ x, H[i]? = some x ∧ (J.sub θl).strip = (unrig θ x).strip := by
      intro i J rest hhd hJ
      cases subs with
      | nil => cases hhd
      | cons p ps =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rw [hJ, List.map_cons] at hcl
        obtain ⟨x, hx, mem⟩ := collectList_head hcl
        refine ⟨x, hx, ?_⟩
        have eg := unrig_congr θ (hsubs _ mem)
        rw [(hH x (List.mem_of_getElem? hx)).1 σ, inst J (hw'.hyps J (by simp [hJ]))] at eg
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

theorem missing_sound {g : Grammar} {ρ : String → Term → Prop} : ∀ (fuel : Nat) (types : List Pat) (rows : List (List Term)),
    missing g fuel types rows = none → ∀ vals : List Term, vals.length = types.length →
    (∀ p ∈ types.zip vals, HasType g ρ p.1 p.2) → ∃ r ∈ rows, MatchRow r vals := by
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
      have hv : HasType g ρ T v := ht (T, v) (by simp)
      have hvs : ∀ p ∈ Ts.zip vs, HasType g ρ p.1 p.2 :=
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
                  HasType g ρ p.1 p.2 := by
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

/-! ## 2'. 仮定の導出 -/

/-- 規則 `r` の結論が `t` になる。 -/
def Deriv (P : Program) (r : Nat) (t : Term) : Prop :=
  ∃ (c : Clause) (ρ : Nat → Term), P[r]? = some c ∧ (c.head.sub ρ).strip = t.strip

/-- 判断の列が、順に規則 `ks` でできている。 -/
def Derivs (P : Program) (θ : Nat → Term) : List Term → List Nat → Prop
  | [], [] => True
  | J :: js, k :: ks => Deriv P k (J.sub θ) ∧ Derivs P θ js ks
  | _, _ => False

/-- 場合の形の行が、規則の組 `ks` に合う。 -/
def Compat : List (Option Nat) → List Nat → Prop
  | [], [] => True
  | d :: ds, k :: ks => (d = none ∨ d = some k) ∧ Compat ds ks
  | _, _ => False

theorem compat_wild : ∀ (r : List (Option Nat)) (ks : List Nat), r.length = ks.length →
    r.all Option.isNone = true → Compat r ks
  | [], [], _, _ => trivial
  | d :: ds, _ :: ks, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨.inl ?_, compat_wild ds ks (by simpa using hl) h.2⟩
    cases d with
    | none => rfl
    | some => simp at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem derivs_length {P θ} : ∀ (js : List Term) (ks : List Nat), Derivs P θ js ks →
    js.length = ks.length
  | [], [], _ => rfl
  | _ :: js, _ :: ks, h => by simp [derivs_length js ks h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem derivs_map {P θ θ'} {f : Term → Term} : ∀ (js : List Term) (ks : List Nat),
    (∀ J ∈ js, ((f J).sub θ').strip = (J.sub θ).strip) → Derivs P θ js ks →
    Derivs P θ' (js.map f) ks
  | [], [], _, _ => trivial
  | J :: js, k :: ks, hf, h => by
    obtain ⟨⟨c, ρ, hc, e⟩, ht⟩ := h
    exact ⟨⟨c, ρ, hc, e.trans (hf J (by simp)).symm⟩,
      derivs_map js ks (fun J' hJ => hf J' (List.mem_cons_of_mem _ hJ)) ht⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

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

theorem missingD_sound {P : Program} : ∀ (fuel : Nat) (js : List Term)
    (rows : List (List (Option Nat))), missingD P fuel js rows = none →
    ∀ (θ : Nat → Term) (ks : List Nat), Derivs P θ js ks → ∃ r ∈ rows, Compat r ks := by
  have nil : ∀ fuel rows, missingD P fuel [] rows = none → ∀ (ks : List Nat),
      ks.length = 0 → ∃ r ∈ rows, Compat r ks := by
    intro fuel rows h ks hk
    have : ks = [] := by simpa using hk
    subst this
    simp only [missingD] at h
    split at h
    · rename_i e
      obtain ⟨r, hr, e⟩ := List.any_eq_true.mp e
      have : r = [] := by simpa using e
      exact ⟨r, hr, by simp [this, Compat]⟩
    · cases h
  intro fuel
  induction fuel with
  | zero =>
    intro js rows h θ ks hd
    cases js with
    | nil => exact nil _ _ h ks (derivs_length _ _ hd).symm
    | cons => simp [missingD] at h
  | succ fuel ih =>
    intro js rows h θ ks hd
    cases js with
    | nil => exact nil _ _ h ks (derivs_length _ _ hd).symm
    | cons J js =>
    cases ks with
    | nil => exact hd.elim
    | cons k ks =>
    obtain ⟨⟨c, ρ, hc, ehead⟩, htl⟩ := hd
    have hl := derivs_length _ _ htl
    -- 先頭を分けない行だけで足りる場合
    have viaDflt : missingD P fuel js (rows.filterMap dfltD) = none →
        ∃ r ∈ rows, Compat r (k :: ks) := by
      intro m
      obtain ⟨r', hr', cm⟩ := ih js _ m θ ks htl
      obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hr'
      cases r with
      | nil => simp [dfltD] at e
      | cons d rest =>
        cases d with
        | some => simp [dfltD] at e
        | none =>
          simp only [dfltD, Option.some.injEq] at e
          subst e
          exact ⟨_, hr, .inl rfl, cm⟩
    simp only [missingD] at h
    split at h
    · rename_i e
      obtain ⟨r, hr, e⟩ := List.any_eq_true.mp e
      rw [Bool.and_eq_true, beq_iff_eq] at e
      exact ⟨r, hr, compat_wild _ _ (by simp [e.1, hl]) e.2⟩
    split at h
    · exact viaDflt (by simpa using h)
    split at h
    · -- 起こりえない判断がある、ということはない
      rename_i e
      rw [Bool.and_eq_true] at e
      obtain ⟨u, hu, hi⟩ := List.any_eq_true.mp e.2
      have : ∃ (k' : Nat), Deriv P k' (u.sub θ) := by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨k, c, ρ, hc, ehead⟩
        · have : ∀ (js : List Term) (ks : List Nat), Derivs P θ js ks → u ∈ js →
              ∃ k', Deriv P k' (u.sub θ) := by
            intro js
            induction js with
            | nil => intro _ _ m; cases m
            | cons a js ihj =>
              intro ks hd m
              cases ks with
              | nil => exact hd.elim
              | cons k'' ks =>
                rcases List.mem_cons.mp m with rfl | m
                · exact ⟨k'', hd.1⟩
                · exact ihj ks hd.2 m
          exact this _ _ htl hu
      obtain ⟨k', c', ρ', hc', e'⟩ := this
      unfold impossible at hi
      rw [Bool.and_eq_true, List.all_eq_true] at hi
      have hf := hi.2 c' (List.mem_of_getElem? hc')
      split at hf
      case h_2 => cases hf
      rename_i hfail
      refine absurd hfail (unify_complete (ext θ (bound [u]) ρ') _ _ ?_).1
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [sub_ext u fun v hv => lt_bound (by simp) hv,
        rename_sub (ρ := ρ') c'.head fun v _ => by simp only [ext]; rw [if_neg (by omega), Nat.add_sub_cancel_left]]
      exact e'.symm
    split at h
    · cases h
    have hm := List.findSome?_eq_none_iff.mp h k
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hc).1)
    simp only [hc] at hm
    have vars : ∀ u ∈ J :: js, ∀ v ∈ u.vars, v < bound (J :: js) :=
      fun u hu v hv => lt_bound hu hv
    have solved : Unifies (ext θ (bound (J :: js)) ρ)
        [(J, Prolog.rename (bound (J :: js)) none c.head)] := by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [sub_ext J (vars J (by simp)), rename_sub (ρ := ρ) c.head fun v _ => by simp only [ext]; rw [if_neg (by omega), Nat.add_sub_cancel_left]]
      exact ehead.symm
    obtain ⟨nf, mg⟩ := unify_complete _ 100000 _ solved
    unfold unifies at hm
    split at hm
    · rename_i hu
      exact absurd hu nf
    · cases hm
    rename_i σ hu
    rw [Option.map_eq_none_iff] at hm
    have htl' : Derivs P (ext θ (bound (J :: js)) ρ) (js.map σ.apply) ks := by
      refine derivs_map js ks (fun J' hJ => ?_) htl
      rw [absorb (mg σ hu), sub_ext J' (vars J' (List.mem_cons_of_mem _ hJ))]
    obtain ⟨r', hr', cm⟩ := ih _ _ hm _ ks htl'
    obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hr'
    cases r with
    | nil => simp [specD] at e
    | cons d rest =>
      cases d with
      | none =>
        simp only [specD, Option.some.injEq] at e
        subst e
        exact ⟨_, hr, .inl rfl, cm⟩
      | some k' =>
        simp only [specD] at e
        split at e
        · rename_i ek
          cases e
          exact ⟨_, hr, .inr (by rw [ek]), cm⟩
        · cases e

/-- 仮定 `J` が、場合の形 `d` の通りにできている。`Q` は前提についての追加の性質。 -/
def Col (P : Program) (Q : Term → Prop) (θ : Nat → Term) (J : Term) : Option Nat → Prop
  | none => Proves P (J.sub θ)
  | some r => ∃ (c : Clause) (ρ : Nat → Term), P[r]? = some c ∧
      (c.head.sub ρ).strip = (J.sub θ).strip ∧ ∀ b ∈ c.body, Proves P (b.sub ρ) ∧ Q (b.sub ρ)

/-- 仮定の列全体。`Q` は 1 番目の仮定の前提だけに要る。 -/
def Cols (P : Program) (θ : Nat → Term) :
    (Term → Prop) → List Term → List (Option Nat) → Prop
  | _, [], [] => True
  | Q, J :: js, d :: ds => Col P Q θ J d ∧ Cols P θ (fun _ => True) js ds
  | _, _, _ => False

theorem col_congr {P Q θ θ' J d} (h : J.sub θ = J.sub θ') (c : Col P Q θ J d) :
    Col P Q θ' J d := by
  cases d with
  | none => unfold Col at c ⊢; rwa [← h]
  | some => unfold Col at c ⊢; rwa [← h]

theorem cols_congr {P θ θ'} : ∀ (js : List Term) (ds : List (Option Nat)) (Q : Term → Prop),
    (∀ J ∈ js, J.sub θ = J.sub θ') → Cols P θ Q js ds → Cols P θ' Q js ds
  | [], [], _, _, _ => trivial
  | J :: js, d :: ds, _, h, c =>
    ⟨col_congr (h J (by simp)) c.1,
      cols_congr js ds _ (fun J' m => h J' (List.mem_cons_of_mem _ m)) c.2⟩
  | [], _ :: _, _, _, c => c.elim
  | _ :: _, [], _, _, c => c.elim

/-- 分けた仮定が実際にできているなら、等式に解があって、使える仮定はどれも導ける。 -/
theorem split_ok {P : Program} : ∀ (js : List Term) (ds : List (Option Nat)) (n : Nat)
    (eqs : Eqs) (H : List Term) (m : Nat), split P js ds n = .ok (eqs, H, m) →
    (∀ J ∈ js, ∀ v ∈ J.vars, v < n) → ∀ (θ : Nat → Term) (Q : Term → Prop),
    (∀ a b : Term, a.strip = b.strip → Q a → Q b) → Cols P θ Q js ds →
    ∃ Θ : Nat → Term, (∀ v < n, Θ v = θ v) ∧ Unifies Θ eqs ∧ (∀ h ∈ H, Proves P (h.sub Θ)) ∧
      ∀ h ∈ H.take (firstCount P ds), Q (h.sub Θ) := by
  intro js
  induction js with
  | nil =>
    intro ds n eqs H m h _ θ Q _ hc
    cases ds with
    | cons => exact hc.elim
    | nil =>
      cases h
      exact ⟨θ, fun _ _ => rfl, by simp [Unifies], by simp, by simp [firstCount]⟩
  | cons J js ih =>
    intro ds n eqs H m h hv θ Q hQ hc
    cases ds with
    | nil => exact hc.elim
    | cons d ds =>
    obtain ⟨hcol, hrest⟩ := hc
    have hvJ := hv J (by simp)
    have hvs : ∀ J' ∈ js, ∀ v ∈ J'.vars, v < n := fun J' m => hv J' (List.mem_cons_of_mem _ m)
    cases d with
    | none =>
      simp only [split] at h
      obtain ⟨⟨e, H', m'⟩, h1, h2⟩ := Poly.bind_ok h
      cases h2
      obtain ⟨Θ, ag, un, pr, _⟩ := ih ds n _ _ _ h1 hvs θ (fun _ => True) (fun _ _ _ _ => trivial) hrest
      refine ⟨Θ, ag, un, fun h hm => ?_, by simp [firstCount]⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [sub_congr _ fun v hx => ag v (hvJ v hx)]
        exact hcol
      · exact pr h hm
    | some r =>
      obtain ⟨c, ρ, hr, ehead, hbody⟩ := hcol
      simp only [split, hr] at h
      split at h
      case isFalse => cases h
      split at h
      case isFalse => cases h
      rename_i hcv
      obtain ⟨⟨e, H', m'⟩, h1, h2⟩ := Poly.bind_ok h
      cases h2
      have cv : ∀ u ∈ c.head :: c.body, ∀ v ∈ u.vars, v < c.nvars := by
        intro u hu v hv'
        have := List.all_eq_true.mp (List.all_eq_true.mp hcv u hu) v hv'
        simpa using this
      have keep : ∀ J' : Term, (∀ v ∈ J'.vars, v < n) → J'.sub (ext θ n ρ) = J'.sub θ :=
        fun J' h => sub_ext J' h
      obtain ⟨Θ, ag, un, pr, _⟩ := ih ds (n + c.nvars) _ _ _ h1
        (fun J' m v hx => by have := hvs J' m v hx; omega) (ext θ n ρ) (fun _ => True)
        (fun _ _ _ _ => trivial)
        (cols_congr js ds _ (fun J' m => (keep J' (hvs J' m)).symm) hrest)
      have inst : ∀ u ∈ c.head :: c.body,
          ((Prolog.rename n none u).sub Θ).strip = (u.sub ρ).strip := by
        intro u hu
        refine rename_sub u fun v hx => ?_
        have := cv u hu v hx
        rw [ag (n + v) (by omega)]
        simp only [ext]
        rw [if_neg (by omega), Nat.add_sub_cancel_left]
      have old : ∀ v < n, Θ v = θ v := fun v hx => by
        rw [ag v (by omega)]
        simp [ext, hx]
      refine ⟨Θ, old, fun q hq => ?_, fun h hm => ?_, fun h hm => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp only
          rw [sub_congr J fun v hx => old v (hvJ v hx), inst c.head (by simp)]
          exact ehead.symm
        · exact un q hq
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
          exact .congr (inst b (List.mem_cons_of_mem _ hb)).symm (hbody b hb).1
        · exact pr h hm
      · have e : firstCount P (some r :: ds) = (c.body.map (Prolog.rename n none)).length := by
          simp [firstCount, hr]
        rw [e, List.take_left] at hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
        exact hQ _ _ (inst b (List.mem_cons_of_mem _ hb)).symm (hbody b hb).2

/-- 仮定が導けるなら、それぞれを作った規則がある。 -/
theorem choose_rules {P θ} : ∀ (js : List Term), (∀ J ∈ js, Proves P (J.sub θ)) →
    ∃ ks, Derivs P θ js ks ∧ ∀ ds, Compat ds ks → Cols P θ (fun _ => True) js ds := by
  intro js
  induction js with
  | nil =>
    refine fun _ => ⟨[], trivial, fun ds h => ?_⟩
    cases ds with
    | nil => trivial
    | cons => exact h.elim
  | cons J js ih =>
    intro h
    obtain ⟨ks, hd, hc⟩ := ih fun J' m => h J' (List.mem_cons_of_mem _ m)
    have hJ := h J (by simp)
    obtain ⟨n, hn⟩ := hJ.height
    obtain ⟨k, c, ρ, m, _, hk, e, hb⟩ := hn.inv
    refine ⟨k :: ks, ⟨⟨c, ρ, hk, e⟩, hd⟩, fun ds hcm => ?_⟩
    cases ds with
    | nil => exact hcm.elim
    | cons d ds =>
      obtain ⟨hd', hcm⟩ := hcm
      refine ⟨?_, hc ds hcm⟩
      rcases hd' with rfl | rfl
      · exact hJ
      · exact ⟨c, ρ, hk, e, fun b hm => ⟨(hb b hm).proves, trivial⟩⟩

/-! ## 3. 停止性 -/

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

/-! ## 4. 場合の右側 -/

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

theorem bodyCalls_cons (l : Call) (ls : List Call) (pf : Pf) :
    bodyCalls (l :: ls) pf = ((l.name, l.args, l.subs) :: callsList l.subs) ++ bodyCalls ls pf := by
  simp [bodyCalls, List.flatMap_cons]

/-- `obtain` 1 つ。受け取った値を `θ` に足せる。 -/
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
  have link : ∀ i J rest, l.subs.head? = some (.hyp i) → u.hyps = J :: rest →
      ∃ x, H[i]? = some x ∧ (J.sub θl).strip = (unrig θ x).strip := by
    intro i J rest hhd hJ
    cases hsubs : l.subs with
    | nil => rw [hsubs] at hhd; cases hhd
    | cons p ps =>
      rw [hsubs] at hhd hcl
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      rw [hJ, List.map_cons] at hcl
      obtain ⟨x, hx, mem⟩ := collectList_head hcl
      refine ⟨x, hx, ?_⟩
      have eg := unrig_congr θ (solved _ mem)
      have e1 := inst θ J (wfu.hyps J (by simp [hJ]))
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

theorem checkLets_ok {g P thms ρ} (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (hw : ∀ t ∈ thms, Wf t) (pf : Pf) : ∀ (ls : List Call) (H : List Term) (Γ : Poly.Env) (w : Nat)
    (H' : List Term) (Γ' : Poly.Env) (m : Nat) (θ : Nat → Term),
    checkLets g P thms ls H Γ w = .ok (H', Γ', m) → EnvOk g ρ θ Γ → (∀ p ∈ Γ, p.1 < w) →
    HypsOk P θ H → (∀ x ∈ H, rigBelow w x = true) →
    (∀ (θ2 : Nat → Term) (H2 : List Term), (∀ v < w, θ2 v = θ v) → H <+: H2 →
      CallsOk g P thms θ2 H2 (bodyCalls ls pf)) →
    ∃ θ2 : Nat → Term, (∀ v < w, θ2 v = θ v) ∧ EnvOk g ρ θ2 Γ' ∧ HypsOk P θ2 H' ∧
      CallsOk g P thms θ2 H' (calls pf) := by
  intro ls
  induction ls with
  | nil =>
    intro H Γ w H' Γ' m θ h hΓ _ hH _ hc
    cases h
    exact ⟨θ, fun _ _ => rfl, hΓ, hH, by
      simpa [bodyCalls] using hc θ H (fun _ _ => rfl) (List.prefix_refl _)⟩
  | cons l ls ih =>
    intro H Γ w H' Γ' m θ h hΓ hΓb hH hHb hc
    simp only [checkLets] at h
    obtain ⟨⟨G, Γn, w'⟩, h1, h2⟩ := Poly.bind_ok h
    have hcl : CallsOk g P thms θ H ((l.name, l.args, l.subs) :: callsList l.subs) :=
      fun q hq => hc θ H (fun _ _ => rfl) (List.prefix_refl _) q
        (by rw [bodyCalls_cons]; exact List.mem_append_left _ hq)
    simp only at h2
    obtain ⟨θ1, low, hΓ1, hΓ1b, hH1, hH1b, le⟩ := checkLet_ok hg hw h1 hΓ hΓb hH hHb hcl
    obtain ⟨θ2, low2, r1, r2, r3⟩ := ih _ _ _ _ _ _ θ1 h2 hΓ1 hΓ1b hH1 hH1b (by
      intro θ2 H2 ag pre q hq
      refine hc θ2 H2 (fun v hv => ?_) ?_ q (by rw [bodyCalls_cons]; exact List.mem_append_right _ hq)
      · rw [ag v (by omega), low v hv]
      · exact (List.prefix_append H [G]).trans pre)
    exact ⟨θ2, fun v hv => by rw [low2 v (by omega), low v hv], r1, r2, r3⟩

theorem checkFinal_ok {g P thms H Γ t c pf V m ρ θ}
    (hg : g.all (fun d => d.alts.all Poly.noTvar) = true) (hw : ∀ u ∈ thms, Wf u) (wf : Wf t)
    (h : checkFinal g P thms H Γ t c pf V m = .ok ()) (hΓ : EnvOk g ρ θ Γ) (hH : HypsOk P θ H)
    (hc : CallsOk g P thms θ H (calls pf))
    (hV : ∀ v ∈ t.goal.vars, v ∉ t.exIdx → noRigid (V v) = true) :
    ∃ θ' : Nat → Term, (∀ v, v ∉ t.exIdx → θ' v = (V v).sub θ) ∧
      (∀ p ∈ t.exs, HasType g ρ p.2 (θ' p.1)) ∧ Proves P (t.goal.sub θ') := by
  unfold checkFinal at h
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
  let τ : Nat → Term := fun j => if t.exIdx.contains j then .var (m + j) else rigid (V j)
  let θ' : Nat → Term := fun v =>
    if t.exIdx.contains v then unrig θ (σ.apply (.var (m + v))) else (V v).sub θ
  have pr := collect_ok hg hw hΓ hH pf _ _ eqs m' hcol (σ := σ)
    (fun e hm => Prolog.unify_sound _ _ _ hu e hm) hc
  have inst : unrig θ (σ.apply (t.goal.sub τ)) = t.goal.sub θ' := by
    rw [Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub θ _ _ wf.goal]
    refine sub_congr _ fun j hj => ?_
    rw [← Prolog.apply_eq_sub]
    by_cases m' : j ∈ t.exIdx
    · simp [τ, θ', m']
    · simp only [τ, θ', List.contains_iff_mem, m', ↓reduceIte, apply_rigid]
      exact unrig_rigid θ _ (hV j hj m')
  change Proves P (unrig θ (σ.apply (t.goal.sub τ))) at pr
  rw [inst] at pr
  refine ⟨θ', fun v hv => by simp [θ', hv], fun p hp => ?_, pr⟩
  have mem : p.1 ∈ t.exIdx := List.mem_map.mpr ⟨p, hp, rfl⟩
  have := List.all_eq_true.mp hex p hp
  split at this
  case h_2 => cases this
  rename_i u hun
  have ht := Poly.has_sound Γ θ hΓ u _ this
  rw [unrigid_sub θ _ u hun] at ht
  simpa [θ', mem] using ht

/-- 場合の右側が検査を通れば、`θm` のもとで結論が言える。 -/
theorem checkBody_ok {g P thms H Γ t c lets pf V base ρ θm}
    (hg : g.all (fun d => d.alts.all Poly.noTvar) = true) (hw : ∀ u ∈ thms, Wf u) (wf : Wf t)
    (h : checkBody g P thms H Γ t c lets pf V base = .ok ()) (hΓ : EnvOk g ρ θm Γ)
    (hH : HypsOk P θm H)
    (hc : ∀ (θ2 : Nat → Term) (H2 : List Term), (∀ v < base, θ2 v = θm v) → H <+: H2 →
      (∀ x ∈ H, rigBelow base x = true) → CallsOk g P thms θ2 H2 (bodyCalls lets pf)) :
    ∃ θ' : Nat → Term, (∀ v ∈ t.goal.vars, v ∉ t.exIdx → θ' v = (V v).sub θm) ∧
      (∀ p ∈ t.exs, HasType g ρ p.2 (θ' p.1)) ∧ Proves P (t.goal.sub θ') := by
  unfold checkBody at h
  by_cases hchk : (H.all (rigBelow base) && Γ.all (fun p => decide (p.1 < base)) &&
      t.goal.vars.all fun j =>
        t.exIdx.contains j || (noRigid (V j) && rigBelow base (rigid (V j)))) = true
  case neg => rw [if_neg hchk] at h; cases h
  rw [if_pos hchk] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hl : checkLets g P thms lets H Γ base with
  | error => rw [hl] at h; cases h
  | ok r =>
  obtain ⟨H', Γ', m⟩ := r
  rw [hl] at h
  simp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
    List.all_eq_true] at hchk
  obtain ⟨⟨hHb, hΓb⟩, hVb⟩ := hchk
  have vok : ∀ v ∈ t.goal.vars, v ∉ t.exIdx →
      noRigid (V v) = true ∧ rigBelow base (rigid (V v)) = true := by
    intro v hv m
    have := hVb v hv
    rw [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with c | c
    · exact absurd (List.contains_iff_mem.mp c) m
    · exact c
  obtain ⟨θ2, low, hΓ2, hH2, hc2⟩ := checkLets_ok hg hw pf lets H Γ base H' Γ' m θm hl hΓ
    (fun p hp => by simpa using hΓb p hp) hH hHb (fun θ2 H2 ag pre => hc θ2 H2 ag pre hHb)
  obtain ⟨θ', ag, tex, pr⟩ := checkFinal_ok hg hw wf h hΓ2 hH2 hc2 (fun v hv m => (vok v hv m).1)
  refine ⟨θ', fun v hv m => ?_, tex, pr⟩
  obtain ⟨nr, rb⟩ := vok v hv m
  rw [ag v m, ← unrig_rigid θ2 _ nr, ← unrig_rigid θm _ nr]
  exact unrig_below low _ rb

theorem checkCase_ok {g P thms t c} (h : checkCase g P thms t c = .ok ()) :
    c.pats.length = t.types.length ∧ (c.pats.flatMap Term.vars).Nodup ∧
    ∃ Γ, Poly.bindAll g [] (t.types.zip c.pats) = .ok Γ ∧
      checkBody g P thms [] Γ t c c.lets c.proof (fun j => (c.pats[j]?).getD (.var j))
        (bound c.pats) = .ok () := by
  unfold checkCase at h
  by_cases hlen : c.pats.length = t.types.length
  case neg => simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hlen, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hnd : (c.pats.flatMap Term.vars).Nodup
  case neg => simp [hnd] at h
  simp only [hnd, ↓reduceIte] at h
  by_cases hpn : c.pats.all noRigid = true
  case neg => simp [hpn] at h
  simp only [hpn, ↓reduceIte] at h
  cases hb : Poly.bindAll g [] (t.types.zip c.pats) with
  | error => rw [hb] at h; cases h
  | ok Γ =>
  rw [hb] at h
  exact ⟨hlen, hnd, Γ, rfl, h⟩

theorem checkDeriv_ok {g P thms t c} (h : checkDeriv g P thms t c = .ok ()) :
    ∃ eqs H n σ Γ, split P t.hyps c.dpats t.nvars = .ok (eqs, H, n) ∧
      Prolog.unifyList 100000 eqs = .ok σ ∧
      Poly.bindAll g []
        (t.types.zip ((List.range t.types.length).map fun j => σ.apply (.var j))) = .ok Γ ∧
      (∀ u ∈ H.map σ.apply, noRigid u = true) ∧
      hypDecreases t.name (firstCount P c.dpats) (c.lets.map (Call.subst σ))
        (c.proof.subst σ) = true ∧
      checkBody g P thms (H.map fun h => rigid (σ.apply h)) Γ t c (c.lets.map (Call.subst σ))
        (c.proof.subst σ) (fun j => σ.apply (.var j)) n = .ok () := by
  unfold checkDeriv at h
  by_cases hp : (decide (c.pats.length = t.types.length) &&
      c.pats.zipIdx.all fun p => isVarAt p.2 p.1) = true
  case neg => simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  cases hs : split P t.hyps c.dpats t.nvars with
  | error => rw [hs] at h; cases h
  | ok r =>
  obtain ⟨eqs, H, n⟩ := r
  rw [hs] at h
  simp only at h
  cases hu : Prolog.unifyList 100000 eqs with
  | fail => rw [hu] at h; cases h
  | outOfFuel => rw [hu] at h; cases h
  | ok σ =>
  rw [hu] at h
  simp only at h
  cases hb : Poly.bindAll g []
      (t.types.zip ((List.range t.types.length).map fun j => σ.apply (.var j))) with
  | error => rw [hb] at h; cases h
  | ok Γ =>
  rw [hb] at h
  simp only at h
  by_cases hnr : ((H.map σ.apply).all noRigid) = true
  case neg => simp [hnr] at h
  simp only [hnr, ↓reduceIte] at h
  by_cases hd : hypDecreases t.name (firstCount P c.dpats) (c.lets.map (Call.subst σ))
      (c.proof.subst σ) = true
  case neg => simp [hd] at h
  simp only [hd, ↓reduceIte] at h
  exact ⟨eqs, H, n, σ, Γ, rfl, hu, hb, List.all_eq_true.mp hnr, hd, h⟩

/-- 仮定のない定理。値の大きさの帰納法。 -/
theorem data_holds {g P earlier t} (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (wf : Wf t)
    (hhyps : t.hyps = [])
    (hvars : ∀ x ∈ t.goal.vars, x < t.types.length ∨ x ∈ t.exIdx)
    (hcases : ∀ c ∈ t.cases, checkCase g P (t :: earlier) t c = .ok ())
    (hm : missing g 100 t.types (t.cases.map (·.pats)) = none)
    (hdec : decreases t = true) : Holds g P t := by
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
  have thms : ∀ e ∈ t :: earlier, Wf e := fun e hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact wf
    · exact (he e hm).1
  have main : ∀ N (ρ : String → Term → Prop) (θ : Nat → Term), tsize (θ k) = N →
      Typed g ρ t θ → Concl g ρ P t θ := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
    intro ρ θ hN typed
    -- 値に合う場合を選ぶ
    let vals := (List.range t.types.length).map θ
    obtain ⟨r, hr, mr⟩ := missing_sound _ _ _ hm vals (by simp [vals]) typed
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlen, hnd, Γ, hb, hbody⟩ := checkCase_ok (hcases c hc)
    obtain ⟨θm, hθ⟩ := match_list c.pats (fun p _ => match_subst p) vals mr hnd
    have at_ : ∀ i (h1 : i < c.pats.length), ((c.pats[i]).sub θm).strip = (θ i).strip := by
      intro i h1
      have h2 : i < t.types.length := by omega
      have := congrArg (·[i]?) hθ
      simpa [vals, h1, h2] using this
    have hΓ : EnvOk g ρ θm Γ := by
      refine Poly.bindAll_sound hb ?_ (by intro p hp; cases hp)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, Nat.lt_min] at hi
      rw [List.getElem_zip] at e
      subst e
      have ty : HasType g ρ t.types[i] (θ i) :=
        typed (t.types[i], θ i) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      refine (Poly.hasType_strip _ _).mp ?_
      show HasType g ρ t.types[i] ((c.pats[i]).sub θm).strip
      rw [at_ i hi.2]
      exact ty.strip
    have patsBound : ∀ p ∈ c.pats, ∀ v ∈ p.vars, v < bound c.pats :=
      fun p hp v hv => lt_bound hp hv
    obtain ⟨θ', ag, tex, pr⟩ := checkBody_ok hg thms wf hbody hΓ (by intro h hm; cases hm) (by
      intro θ2 H2 low _ _ q hq u hf ρ' θl hlq hdata htq hhypsq _
      rw [List.find?_cons] at hf
      split at hf
      · -- 自分自身: 帰納法の仮定
        rename_i hname
        cases hf
        have hname' : q.1 = t.name := by
          have := (beq_iff_eq).mp hname
          exact this.symm
        refine ih _ ?_ ρ' θl rfl htq
        have dec : (bodyCalls c.lets c.proof).all (fun q => q.1 != t.name ||
            match c.pats[k]?, q.2.1[k]? with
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
        have ep : c.pats[k] = p := (List.getElem?_eq_some_iff.mp hp).2
        have small := tsize_smaller θ2 this
        have same : p.sub θ2 = p.sub θm :=
          sub_congr p fun v hv => low v (patsBound p (List.mem_of_getElem? hp) v hv)
        have sz : tsize (p.sub θm) = tsize (θ k) := by
          rw [← ep, ← tsize_strip, at_ k h1, tsize_strip]
        rw [← hN, hdata k a ha]
        rw [same] at small
        omega
      · -- 前の定理
        have mem := List.mem_of_find?_eq_some hf
        exact (he u mem).2 ρ' θl htq hhypsq)
    refine ⟨fun j => if j ∈ t.exIdx then θ' j else θ j, fun v hv => by simp [hv], fun p hp => ?_, ?_⟩
    · have m : p.1 ∈ t.exIdx := List.mem_map.mpr ⟨p, hp, rfl⟩
      simpa [m] using tex p hp
    refine .congr ?_ pr
    simp only [Prolog.strip_sub]
    refine sub_congr _ fun x hx => ?_
    rw [vars_strip] at hx
    by_cases hmx : x ∈ t.exIdx
    · simp [hmx]
    · have hx' : x < t.types.length := (hvars x hx).resolve_right hmx
      have i1 : x < c.pats.length := by omega
      simp only [hmx, ↓reduceIte, ag x hx hmx]
      simp [i1, at_ x i1]
  intro ρ θ typed _
  exact main _ ρ θ rfl typed

/-- 仮定のある定理。1 番目の仮定の導出の高さの帰納法。 -/
theorem deriv_holds {g P earlier t} (hg : g.all (fun d => d.alts.all Poly.noTvar) = true)
    (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (wf : Wf t)
    (hne : t.hyps ≠ [])
    (hcases : ∀ c ∈ t.cases, checkDeriv g P (t :: earlier) t c = .ok ())
    (hm : missingD P 100 t.hyps (t.cases.map (·.dpats)) = none) : Holds g P t := by
  have nd_le : t.types.length ≤ t.nvars := by unfold Thm.nvars; omega
  have vars_lt : ∀ u ∈ t.goal :: t.hyps, ∀ v ∈ u.vars, v < t.nvars := by
    intro u hu v hv
    have := lt_bound hu hv
    unfold Thm.nvars
    omega
  have thms : ∀ e ∈ t :: earlier, Wf e := fun e hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact wf
    · exact (he e hm).1
  have main : ∀ N (ρ : String → Term → Prop) (θ : Nat → Term), Typed g ρ t θ →
      ∀ J0 rest, t.hyps = J0 :: rest → ProvesN P N (J0.sub θ) →
      (∀ J ∈ rest, Proves P (J.sub θ)) → Concl g ρ P t θ := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
    intro ρ θ typed J0 rest hhyps h0 hrest
    -- 仮定を作った規則に合う場合を選ぶ
    obtain ⟨r, c0, ρ0, m, rfl, hr, e0, hb0⟩ := h0.inv
    obtain ⟨ks, hd, hcols⟩ := choose_rules rest hrest
    have hderivs : Derivs P θ t.hyps (r :: ks) := by
      rw [hhyps]
      exact ⟨⟨c0, ρ0, hr, e0⟩, hd⟩
    obtain ⟨row, hrow, compat⟩ := missingD_sound _ _ _ hm θ _ hderivs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrow
    have cols : Cols P θ (ProvesN P m) t.hyps c.dpats := by
      rw [hhyps]
      cases hdp : c.dpats with
      | nil => rw [hdp] at compat; exact compat.elim
      | cons d ds =>
        rw [hdp] at compat
        obtain ⟨hd', compat⟩ := compat
        refine ⟨?_, hcols ds compat⟩
        rcases hd' with rfl | rfl
        · exact h0.proves
        · exact ⟨c0, ρ0, hr, e0, fun b hb => ⟨(hb0 b hb).proves, hb0 b hb⟩⟩
    obtain ⟨eqs, H, n, σ, Γ, hs, hu, hb, hnrH, hdec, hbody⟩ := checkDeriv_ok (hcases c hc)
    obtain ⟨Θ, old, solved, prH, smallH⟩ := split_ok t.hyps c.dpats t.nvars eqs H n hs
      (fun J hJ => vars_lt J (List.mem_cons_of_mem _ hJ)) θ (ProvesN P m)
      (fun _ _ e h => .congr e h) cols
    have mg : MoreGeneral Θ σ := (unify_complete Θ _ _ solved).2 σ hu
    have hΓ : EnvOk g ρ Θ Γ := by
      refine Poly.bindAll_sound hb ?_ (by intro p hp; cases hp)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, List.length_map, List.length_range, Nat.lt_min] at hi
      rw [List.getElem_zip, List.getElem_map, List.getElem_range] at e
      subst e
      have typed_i : HasType g ρ t.types[i] (θ i) :=
        typed (t.types[i], θ i) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      refine (Poly.hasType_strip _ _).mp ?_
      show HasType g ρ t.types[i] ((σ.apply (.var i)).sub Θ).strip
      rw [← mg i, old i (by omega)]
      exact typed_i.strip
    have hH : HypsOk P Θ (H.map fun h => rigid (σ.apply h)) := by
      intro x hx
      obtain ⟨h0', hm0, rfl⟩ := List.mem_map.mp hx
      refine ⟨fun σ' => apply_rigid σ' _, ?_⟩
      rw [unrig_rigid Θ _ (hnrH _ (List.mem_map_of_mem hm0))]
      exact .congr (absorb mg h0').symm (prH h0' hm0)
    obtain ⟨θ', ag, tex, pr⟩ := checkBody_ok hg thms wf hbody hΓ hH (by
      intro θ2 H2 low pre hbelow q hq u hf ρ' θl hlq hdata htq hhq link
      rw [List.find?_cons] at hf
      split at hf
      · -- 自分自身: 帰納法の仮定
        rename_i hname
        cases hf
        have hname' : q.1 = t.name := by
          have := (beq_iff_eq).mp hname
          exact this.symm
        have dec := List.all_eq_true.mp hdec q hq
        simp only [hname', bne_self_eq_false, Bool.false_or] at dec
        split at dec
        case h_2 => cases dec
        rename_i i tail hq2
        have hi : i < firstCount P c.dpats := of_decide_eq_true dec
        obtain ⟨x, hx, ex⟩ := link i J0 rest (by rw [hq2]; rfl) hhyps
        have hmap : (H.map fun h => rigid (σ.apply h))[i]? = some x := by
          obtain ⟨more, rfl⟩ := pre
          rw [List.getElem?_append] at hx
          split at hx
          · exact hx
          · rename_i hlt
            exfalso
            apply hlt
            have : firstCount P c.dpats ≤ H.length := by
              cases hds : c.dpats with
              | nil => simp [firstCount]
              | cons d ds =>
                cases d with
                | none => simp [firstCount]
                | some r' =>
                  cases hys : t.hyps with
                  | nil => simp [hys, hds, split] at hs
                  | cons J js =>
                    rw [hys, hds] at hs
                    simp only [split] at hs
                    cases hr' : P[r']? with
                    | none => rw [hr'] at hs; cases hs
                    | some c' =>
                      rw [hr'] at hs
                      simp only at hs
                      split at hs
                      case isFalse => cases hs
                      split at hs
                      case isFalse => cases hs
                      obtain ⟨⟨e, H', m'⟩, _, h2⟩ := Poly.bind_ok hs
                      cases h2
                      simp [firstCount, hr']
            simp only [List.length_map]
            omega
        rw [List.getElem?_map, Option.map_eq_some_iff] at hmap
        obtain ⟨h0', hget, rfl⟩ := hmap
        have hmem : h0' ∈ H.take (firstCount P c.dpats) :=
          List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take, if_pos hi]; exact hget⟩
        have inH := List.mem_of_getElem? hget
        rw [unrig_below low _ (hbelow _ (List.mem_map_of_mem inH)),
          unrig_rigid Θ _ (hnrH _ (List.mem_map_of_mem inH))] at ex
        have small : ProvesN P m (J0.sub θl) :=
          .congr (ex.trans (absorb mg h0')).symm (smallH h0' hmem)
        exact ih m (by omega) ρ' θl htq J0 rest hhyps small
          (fun J hJ => hhq J (by rw [hhyps]; exact List.mem_cons_of_mem _ hJ))
      · -- 前の定理
        have mem := List.mem_of_find?_eq_some hf
        exact (he u mem).2 ρ' θl htq hhq)
    refine ⟨fun j => if j ∈ t.exIdx then θ' j else θ j, fun v hv => by simp [hv], fun p hp => ?_, ?_⟩
    · have m : p.1 ∈ t.exIdx := List.mem_map.mpr ⟨p, hp, rfl⟩
      simpa [m] using tex p hp
    refine .congr ?_ pr
    simp only [Prolog.strip_sub]
    refine sub_congr _ fun x hx => ?_
    rw [vars_strip] at hx
    by_cases hmx : x ∈ t.exIdx
    · simp [hmx]
    · have lt := vars_lt t.goal (by simp) x hx
      simp only [hmx, ↓reduceIte, ag x hx hmx]
      rw [← mg x, old x lt]
  intro ρ θ typed hyps
  cases hh : t.hyps with
  | nil => exact absurd hh hne
  | cons J0 rest =>
    rw [hh] at hyps
    obtain ⟨N, hN⟩ := (hyps J0 (by simp)).height
    exact main N ρ θ typed J0 rest hh hN fun J hJ => hyps J (List.mem_cons_of_mem _ hJ)

theorem thm_holds {g P earlier t} (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e)
    (h : checkThm g P earlier t = .ok ()) : Wf t ∧ Holds g P t := by
  unfold checkThm at h
  by_cases hnr : (noRigid t.goal && t.hyps.all noRigid) = true
  case neg => simp [hnr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hnr, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hg : (g.all fun d => d.alts.all Poly.noTvar) = true
  case neg => rw [if_neg hg] at h; cases h
  rw [if_pos hg] at h
  by_cases hdup : earlier.any (·.name == t.name) = true
  case pos => simp [hdup] at h
  simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hex : (decide t.exIdx.Nodup && (t.exIdx.all fun x => decide (t.types.length ≤ x)) &&
      t.hyps.all fun h => h.vars.all fun v => !t.exIdx.contains v) = true
  case neg => rw [if_neg hex] at h; cases h
  rw [if_pos hex] at h
  rw [Bool.and_eq_true, List.all_eq_true] at hnr
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hex
  have wf : Wf t := by
    refine ⟨hnr.1, hnr.2, fun v hv => by simpa using hex.1.2 v hv,
      of_decide_eq_true hex.1.1, fun J hJ v hv m => ?_⟩
    have := List.all_eq_true.mp (hex.2 J hJ) v hv
    simp [m] at this
  refine ⟨wf, ?_⟩
  by_cases hemp : t.hyps.isEmpty = true
  · simp only [hemp, ↓reduceIte] at h
    by_cases hvars : (t.goal.vars.all fun x =>
        decide (x < t.types.length) || t.exIdx.contains x) = true
    case neg => rw [if_neg hvars] at h; cases h
    rw [if_pos hvars] at h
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
    case neg => simp [hdec] at h
    rw [List.all_eq_true] at hvars
    exact data_holds hg he wf (by simpa using hemp)
      (fun x hx => by simpa using hvars x hx) (forM_ok hcases) hm hdec
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    cases hcases : t.cases.forM (checkDeriv g P (t :: earlier) t) with
    | error => rw [hcases] at h; cases h
    | ok =>
    rw [hcases] at h
    simp only at h
    cases hm : missingD P 100 t.hyps (t.cases.map (·.dpats)) with
    | some w => rw [hm] at h; cases h
    | none => exact deriv_holds hg he wf (fun e => hemp (by simp [e])) (forM_ok hcases) hm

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
