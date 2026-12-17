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
def Typed (g : Grammar) (t : Thm) (θ : Nat → Term) : Prop :=
  All g (fun _ _ => False) (t.types.zip ((List.range t.types.length).map θ))

/-- 定理の中身: 値の型が合い、仮定が導けるなら、判断が導ける。
「ある」の変数（`t.exs`）の値は、`θ` のものと違ってよい（`θ'` として選ぶ）。 -/
def Holds (g : Grammar) (P : Program) (t : Thm) : Prop :=
  ∀ θ : Nat → Term, Typed g t θ → (∀ J ∈ t.hyps, Proves P (J.sub θ)) →
    ∃ θ' : Nat → Term, (∀ v, v ∉ t.exs → θ' v = θ v) ∧ Proves P (t.goal.sub θ')

/-- 定理の形の条件。 -/
structure Wf (t : Thm) : Prop where
  goal : noRigid t.goal = true
  hyps : ∀ J ∈ t.hyps, noRigid J = true
  exs_ge : ∀ v ∈ t.exs, t.types.length ≤ v
  /-- 「ある」を付けた定理は、仮定がなく、判断の変数は値の引数か「ある」変数。 -/
  exs_ok : t.exs ≠ [] → t.hyps = [] ∧ ∀ v ∈ t.goal.vars, v < t.types.length ∨ v ∈ t.exs

/-! ### 「ある」値の選び方

検査器が固定した定数にした値は、定理の中身から実際に 1 つ選んで入れる。 -/

/-- 「ある」値の選び方。定理の名前、変数の番号、引数の値（位置は捨てる）で決まる。 -/
abbrev Wit := String → Nat → List Term → Term

/-- 引数が `vals` の時に、判断が導ける値の割り当て。 -/
def Spec (P : Program) (t : Thm) (vals : List Term) (θ : Nat → Term) : Prop :=
  (∀ (i : Nat) (v : Term), vals[i]? = some v → (θ i).strip = v) ∧ Proves P (t.goal.sub θ)

noncomputable def choose (P : Program) (thms : List Thm) : Wit := fun name j vals =>
  match thms.find? (·.name == name) with
  | some t => Classical.epsilon (Spec P t vals) j
  | none => .var 0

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

/-- 固定した番号の定数なら、その番号。 -/
def rigIndex : Term → Option Nat
  | .node _ (.rule s) [] => some s.length
  | _ => none

theorem rigIndex_strip (a : Term) : rigIndex a.strip = rigIndex a := by
  cases a with
  | var => simp [strip]
  | node sp l as =>
    cases l <;> cases as <;> simp [strip, rigIndex]

/-- 固定した定数を、値に戻す。 -/
def unrig (W : Wit) (θ : Nat → Term) : Term → Term
  | .var n => .var n
  | .node sp l as =>
    match l, as, as.map (unrig W θ) with
    | .rule s, [], _ => θ s.length
    | .rule name, a :: _, r :: rest =>
      match rigIndex a with
      | some j => W name j (rest.map strip)
      | none => .node sp l (r :: rest)
    | _, _, rs => .node sp l rs

theorem unrig_node {W θ sp l as} (h : ∀ s, l ≠ .rule s) :
    unrig W θ (.node sp l as) = .node sp l (as.map (unrig W θ)) := by
  cases l with
  | rule s => exact absurd rfl (h s)
  | sym => simp [unrig]
  | mix => simp [unrig]

theorem unrig_rig (W θ n) : unrig W θ (rig n) = θ n := by simp [rig, unrig]

theorem unrig_strip (W : Wit) (θ : Nat → Term) (a : Term) :
    (unrig W θ a).strip = (unrig W (fun n => (θ n).strip) a.strip).strip := by
  induction a using Prolog.Term.induct' with
  | var n => simp [unrig, strip]
  | node sp l as ih =>
    have args : (as.map (unrig W θ)).map strip
        = ((as.map strip).map (unrig W fun n => (θ n).strip)).map strip := by
      simp only [List.map_map]
      exact List.map_congr_left fun a ha => ih a ha
    cases l with
    | sym s => simp only [strip, unrig_node (l := .sym s) (by simp), args]
    | mix s => simp only [strip, unrig_node (l := .mix s) (by simp), args]
    | rule s =>
      cases as with
      | nil => simp [unrig, strip, Poly.strip_strip]
      | cons b rest =>
        have tail : (rest.map (unrig W θ)).map strip
            = ((rest.map strip).map (unrig W fun n => (θ n).strip)).map strip := by
          simp only [List.map_cons, List.cons.injEq] at args
          exact args.2
        simp only [strip, List.map_cons]
        unfold unrig
        simp only [List.map_cons, rigIndex_strip]
        cases rigIndex b with
        | some j =>
          simp only
          rw [tail]
        | none =>
          simp only [strip, List.map_cons, Term.node.injEq, true_and]
          simpa only [List.map_cons] using args

theorem unrig_congr (W : Wit) (θ : Nat → Term) {a b : Term} (h : a.strip = b.strip) :
    (unrig W θ a).strip = (unrig W θ b).strip := by
  rw [unrig_strip W θ a, unrig_strip W θ b, h]

theorem unrig_sub (W : Wit) (θ ρ : Nat → Term) (t : Term) (h : noRigid t = true) :
    unrig W θ (t.sub ρ) = t.sub (fun n => unrig W θ (ρ n)) := by
  induction t using Prolog.Term.induct' with
  | var n => simp [sub]
  | node sp l as ih =>
    obtain ⟨hl, ha⟩ := noRigid_node h
    simp only [sub]
    rw [unrig_node hl]
    simp only [List.map_map, Term.node.injEq, true_and]
    exact List.map_congr_left fun a m => ih a m (ha a m)

theorem unrig_rigid (W : Wit) (θ : Nat → Term) (t : Term) (h : noRigid t = true) :
    unrig W θ (rigid t) = t.sub θ := by
  rw [rigid, unrig_sub W θ rig t h]
  simp only [unrig_rig]

theorem unrig_witness (W : Wit) (θ : Nat → Term) (name : String) (j : Nat) (args : List Term)
    (h : ∀ a ∈ args, noRigid a = true) :
    unrig W θ (witness name j (args.map rigid)) = W name j ((args.map (sub θ)).map strip) := by
  have e : (args.map rigid).map (unrig W θ) = args.map (sub θ) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => unrig_rigid W θ a (h a ha)
  have e1 : rigIndex (rig j) = some j := by simp [rig, rigIndex]
  simp only [witness]
  unfold unrig
  simp only [List.map_cons, e1, e]

theorem sub_witness (ρ : Nat → Term) (name : String) (j : Nat) (args : List Term) :
    (witness name j (args.map rigid)).sub ρ = witness name j (args.map rigid) := by
  have e : (args.map rigid).map (sub ρ) = args.map rigid := by
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show (a.sub rig).sub ρ = a.sub rig
    rw [Prolog.sub_sub]
    congr 1
    funext n
    simp [rig, sub]
  have ej : (rig j).sub ρ = rig j := by simp [rig, sub]
  simp only [witness, sub, List.map_cons, e, ej]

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

/-- 項の中の定理の呼び出しが正しいという仮定。`θl` は呼ぶ定理の変数の値。 -/
def CallsOk (W : Wit) (g : Grammar) (P : Program) (thms : List Thm) (θ : Nat → Term) (H : List Term)
    (cs : List (String × List Term × List Pf)) : Prop :=
  ∀ q ∈ cs, ∀ t, thms.find? (·.name == q.1) = some t → ∀ θl : Nat → Term,
    q.2.1.length = t.types.length →
    (∀ (j : Nat) (a : Term), q.2.1[j]? = some a → θl j = a.sub θ) →
    (∀ j ∈ t.exs, θl j = W q.1 j ((q.2.1.map (sub θ)).map strip)) →
    Typed g t θl → (∀ J ∈ t.hyps, Proves P (J.sub θl)) →
    (∀ i J rest, q.2.2.head? = some (.hyp i) → t.hyps = J :: rest →
      ∃ h, H[i]? = some h ∧ (J.sub θl).strip = (unrig W θ h).strip) →
    Proves P (t.goal.sub θl)

/-- 使える仮定は、固定した項で、導ける。 -/
def HypsOk (W : Wit) (P : Program) (θ : Nat → Term) (H : List Term) : Prop :=
  ∀ h ∈ H, (∀ σ : Prolog.Subst, σ.apply h = h) ∧ Proves P (unrig W θ h)

def Solves (σ : Prolog.Subst) (eqs : Eqs) : Prop :=
  ∀ e ∈ eqs, (σ.apply e.1).strip = (σ.apply e.2).strip

/-- 1 番目の前提が仮定なら、その仮定との等式がある。 -/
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
theorem collect_ok {W g P thms H Γ σ θ} (hw : ∀ t ∈ thms, Wf t)
    (hΓ : EnvOk g (fun _ _ => False) θ Γ) (hH : HypsOk W P θ H) :
    ∀ (pf : Pf) (goal : Term) (n : Nat) (eqs : Eqs) (m : Nat),
      collect g P thms H Γ pf goal n = .ok (eqs, m) → Solves σ eqs →
      CallsOk W g P thms θ H (calls pf) → Proves P (unrig W θ (σ.apply goal))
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
    have ih := collectList_ok (W := W) hw hΓ hH subs _ _ es _ hcl (by simpa using hlen) hsubs
      (by simpa only [calls] using hc)
    -- 規則の変数の値
    let ρc : Nat → Term := fun k => unrig W θ (σ.apply (.var (n + k)))
    have inst : ∀ u : Term, noRigid u = true →
        (unrig W θ (σ.apply (Prolog.rename n none u))).strip = (u.sub ρc).strip := by
      intro u hu
      have e1 := unrig_congr W θ (Prolog.strip_apply σ (s := Prolog.rename n none u)
        (t := u.sub fun k => .var (n + k)) (Prolog.strip_rename n none u))
      rw [e1, Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub W θ _ u hu]
      simp only [sub]
      rfl
    have head : Proves P (c.head.sub ρc) :=
      .clause ρc (List.mem_of_getElem? hi) fun b hb =>
        .congr (inst b (hnr.2 b hb)) (ih _ (List.mem_map_of_mem hb))
    have eg := hs (goal, Prolog.rename n none c.head) (by simp)
    exact .congr ((unrig_congr W θ eg).trans (inst c.head hnr.1)).symm head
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
      exact .congr (unrig_congr W θ eg).symm px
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
    rename_i hok
    obtain ⟨⟨es, m'⟩, hcl, h⟩ := Poly.bind_ok h
    cases h
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hok
    have hw' := hw t (List.mem_of_find?_eq_some hf)
    let τ : Nat → Term := fun j =>
      if t.exs.contains j then witness name j (args.map rigid)
      else (args.map rigid)[j]?.getD (.var (n + (j - t.types.length)))
    let θl : Nat → Term := fun j => unrig W θ (σ.apply (τ j))
    have inst : ∀ u : Term, noRigid u = true →
        unrig W θ (σ.apply (u.sub τ)) = u.sub θl := by
      intro u hu
      rw [Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub W θ _ u hu]
      congr 1
      funext j
      simp only [θl]
      rw [← Prolog.apply_eq_sub]
    have data : ∀ (j : Nat) (a : Term), args[j]? = some a → θl j = a.sub θ := by
      intro j a ha
      have hj : j < args.length := (List.getElem?_eq_some_iff.mp ha).1
      have ne : t.exs.contains j = false := by
        cases h : t.exs.contains j with
        | false => rfl
        | true =>
          have := hw'.exs_ge j (List.contains_iff_mem.mp h)
          omega
      have ne' : j ∉ t.exs := by simpa using ne
      have : τ j = rigid a := by simp [τ, ne', ha]
      simp only [θl, this, apply_rigid]
      exact unrig_rigid W θ a (hok.1 _ (List.mem_of_getElem? ha))
    have wit : ∀ j ∈ t.exs, θl j = W name j ((args.map (sub θ)).map strip) := by
      intro j hj
      have : τ j = witness name j (args.map rigid) := by simp [τ, hj]
      simp only [θl, this]
      rw [Prolog.apply_eq_sub, sub_witness]
      exact unrig_witness W θ name j args hok.1
    have typed : Typed g t θl := by
      intro q hq
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hq
      simp only [List.length_zip, List.length_map, List.length_range, Nat.lt_min] at hi
      rw [List.getElem_zip, List.getElem_map, List.getElem_range] at e
      subst e
      have h2 : i < args.length := by omega
      rw [data i _ (List.getElem?_eq_getElem h2)]
      exact Poly.has_sound Γ θ hΓ _ _ (hok.2 (t.types[i], args[i])
        (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))
    have hsubs : Solves σ es := fun e he => hs e (List.mem_cons_of_mem _ he)
    have hcsubs : CallsOk W g P thms θ H (callsList subs) :=
      fun q hq => hc q (by simp only [calls]; exact List.mem_cons_of_mem _ hq)
    have ih := collectList_ok (W := W) hw hΓ hH subs _ _ es _ hcl (by simpa using hslen) hsubs hcsubs
    have hyps : ∀ J ∈ t.hyps, Proves P (J.sub θl) := by
      intro J hJ
      rw [← inst J (hw'.hyps J hJ)]
      exact ih _ (List.mem_map_of_mem hJ)
    have link : ∀ i J rest, subs.head? = some (.hyp i) → t.hyps = J :: rest →
        ∃ x, H[i]? = some x ∧ (J.sub θl).strip = (unrig W θ x).strip := by
      intro i J rest hhd hJ
      cases subs with
      | nil => cases hhd
      | cons p ps =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rw [hJ, List.map_cons] at hcl
        obtain ⟨x, hx, mem⟩ := collectList_head hcl
        refine ⟨x, hx, ?_⟩
        have eg := unrig_congr W θ (hsubs _ mem)
        rw [(hH x (List.mem_of_getElem? hx)).1 σ, inst J (hw'.hyps J (by simp [hJ]))] at eg
        exact eg
    have pr := hc (name, args, subs) (by simp [calls]) t hf θl hlen data wit typed hyps link
    have eg := unrig_congr W θ (hs (goal, t.goal.sub τ) List.mem_cons_self)
    rw [inst t.goal hw'.goal] at eg
    exact .congr eg.symm pr

theorem collectList_ok {W g P thms H Γ σ θ} (hw : ∀ t ∈ thms, Wf t)
    (hΓ : EnvOk g (fun _ _ => False) θ Γ) (hH : HypsOk W P θ H) :
    ∀ (pfs : List Pf) (goals : List Term) (n : Nat) (eqs : Eqs) (m : Nat),
      collectList g P thms H Γ pfs goals n = .ok (eqs, m) → pfs.length = goals.length →
      Solves σ eqs → CallsOk W g P thms θ H (callsList pfs) →
      ∀ goal ∈ goals, Proves P (unrig W θ (σ.apply goal))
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
    have hc1 : CallsOk W g P thms θ H (calls pf) :=
      fun q hq => hc q (by simp only [callsList]; exact List.mem_append_left _ hq)
    have hc2 : CallsOk W g P thms θ H (callsList pfs) :=
      fun q hq => hc q (by simp only [callsList]; exact List.mem_append_right _ hq)
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact collect_ok (W := W) hw hΓ hH pf _ n a n1 h1 hs1 hc1
    · exact collectList_ok (W := W) hw hΓ hH pfs goals n1 b n2 h4 (by simpa using hl) hs2 hc2 g' hg'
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

theorem checkProof_ok {g P thms H Γ c pf goal n}
    (h : checkProof g P thms H Γ c pf goal n = .ok ()) :
    ∃ eqs m σ, collect g P thms H Γ pf goal n = .ok (eqs, m) ∧
      Prolog.unifyList 100000 eqs = .ok σ := by
  unfold checkProof at h
  split at h
  · cases h
  rename_i eqs m hc
  split at h
  case h_2 => cases h
  rename_i σ hu
  exact ⟨eqs, m, σ, hc, hu⟩

theorem checkCase_ok {g P thms t c} (h : checkCase g P thms t c = .ok ()) :
    c.pats.length = t.types.length ∧ (c.pats.flatMap Term.vars).Nodup ∧
    (∀ p ∈ c.pats, noRigid p = true) ∧ ∃ Γ, Poly.bindAll g [] (t.types.zip c.pats) = .ok Γ ∧
      checkProof g P thms [] Γ c c.proof (t.goal.sub fun j =>
          if t.exs.contains j then .var (bound c.pats + j) else rigid ((c.pats[j]?).getD (.var j)))
        (bound c.pats + t.nvars) = .ok () := by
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
  exact ⟨hlen, hnd, List.all_eq_true.mp hpn, Γ, rfl, h⟩

theorem checkDeriv_ok {g P thms t c} (h : checkDeriv g P thms t c = .ok ()) :
    ∃ eqs H n σ Γ, split P t.hyps c.dpats t.nvars = .ok (eqs, H, n) ∧
      Prolog.unifyList 100000 eqs = .ok σ ∧
      Poly.bindAll g []
        (t.types.zip ((List.range t.types.length).map fun j => σ.apply (.var j))) = .ok Γ ∧
      (∀ u ∈ H.map σ.apply, noRigid u = true) ∧ noRigid (σ.apply t.goal) = true ∧
      hypDecreases t.name (firstCount P c.dpats) (c.proof.subst σ) = true ∧
      checkProof g P thms (H.map fun h => rigid (σ.apply h)) Γ c (c.proof.subst σ)
        (rigid (σ.apply t.goal)) n = .ok () := by
  unfold checkDeriv at h
  by_cases hp : (decide (c.pats.length = t.types.length) &&
      c.pats.zipIdx.all fun p => isVarAt p.2 p.1) = true
  case neg => simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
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
  by_cases hnr : (∀ x, x ∈ H → noRigid (σ.apply x) = true) ∧ noRigid (σ.apply t.goal) = true
  case neg =>
    split at h
    · rename_i e
      rw [Bool.and_eq_true, List.all_eq_true] at e
      exact absurd ⟨fun x hx => e.1 _ (List.mem_map_of_mem hx), e.2⟩ hnr
    · cases h
  have hb' : ((H.map σ.apply).all noRigid && noRigid (σ.apply t.goal)) = true := by
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun u hm => ?_, hnr.2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact hnr.1 x hx
  rw [if_pos hb'] at h
  by_cases hd : hypDecreases t.name (firstCount P c.dpats) (c.proof.subst σ) = true
  case neg => rw [if_neg hd] at h; cases h
  rw [if_pos hd] at h
  refine ⟨eqs, H, n, σ, Γ, rfl, hu, hb, fun u hm => ?_, hnr.2, hd, h⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact hnr.1 x hx

/-- 定理を使う: 定理の中身から、固定した定数に入れた値についての判断が出る。 -/
theorem use_thm {P thms u name θ θl} {args : List Term} (wf : Wf u)
    (find : thms.find? (·.name == name) = some u) (hlen : args.length = u.types.length)
    (data : ∀ (j : Nat) (a : Term), args[j]? = some a → θl j = a.sub θ)
    (wit : ∀ j ∈ u.exs, θl j = choose P thms name j ((args.map (sub θ)).map strip))
    (h : ∃ θ' : Nat → Term, (∀ v, v ∉ u.exs → θ' v = θl v) ∧ Proves P (u.goal.sub θ')) :
    Proves P (u.goal.sub θl) := by
  by_cases he : u.exs = []
  · obtain ⟨θ', ag, pr⟩ := h
    have : θ' = θl := funext fun v => ag v (by simp [he])
    rwa [this] at pr
  obtain ⟨_, gv⟩ := wf.exs_ok he
  have ex : ∃ θ'', Spec P u ((args.map (sub θ)).map strip) θ'' := by
    obtain ⟨θ', ag, pr⟩ := h
    refine ⟨θ', fun i v hv => ?_, pr⟩
    rw [List.getElem?_map, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hi : i < args.length := (List.getElem?_eq_some_iff.mp ha).1
    rw [ag i fun m => by have := wf.exs_ge i m; omega, data i a ha]
  have spec := Classical.epsilon_spec ex
  refine .congr ?_ spec.2
  simp only [Prolog.strip_sub]
  refine sub_congr _ fun v hv => ?_
  rw [vars_strip] at hv
  by_cases hm : v ∈ u.exs
  · rw [wit v hm]
    simp [choose, find]
  · have hv' : v < args.length := by
      rcases gv v hv with h | h
      · omega
      · exact absurd h hm
    rw [spec.1 v ((args[v].sub θ).strip) (by simp [hv']), data v _ (List.getElem?_eq_getElem hv')]

/-- 仮定のない定理。値の大きさの帰納法。 -/
theorem data_holds {g P earlier t} (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (wf : Wf t)
    (hhyps : t.hyps = [])
    (hvars : ∀ x ∈ t.goal.vars, x < t.types.length ∨ x ∈ t.exs)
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
  have main : ∀ N (θ : Nat → Term), tsize (θ k) = N → Typed g t θ →
      ∃ θ' : Nat → Term, (∀ v, v ∉ t.exs → θ' v = θ v) ∧ Proves P (t.goal.sub θ') := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
    intro θ hN typed
    -- 値に合う場合を選ぶ
    let vals := (List.range t.types.length).map θ
    obtain ⟨r, hr, mr⟩ := missing_sound _ _ _ hm vals (by simp [vals]) typed
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlen, hnd, hpn, Γ, hb, hcp⟩ := checkCase_ok (hcases c hc)
    obtain ⟨eqs, m, σ, hcol, hu⟩ := checkProof_ok hcp
    obtain ⟨θm, hθ⟩ := match_list c.pats (fun p _ => match_subst p) vals mr hnd
    have at_ : ∀ i (h1 : i < c.pats.length), ((c.pats[i]).sub θm).strip = (θ i).strip := by
      intro i h1
      have h2 : i < t.types.length := by omega
      have := congrArg (·[i]?) hθ
      simpa [vals, h1, h2] using this
    have hΓ : EnvOk g (fun _ _ => False) θm Γ := by
      refine Poly.bindAll_sound hb ?_ (by intro p hp; cases hp)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, Nat.lt_min] at hi
      rw [List.getElem_zip] at e
      subst e
      have ty : HasType g (fun _ _ => False) t.types[i] (θ i) :=
        typed (t.types[i], θ i) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      refine (Poly.hasType_strip _ _).mp ?_
      show HasType g _ t.types[i] ((c.pats[i]).sub θm).strip
      rw [at_ i hi.2]
      exact ty.strip
    have thms : ∀ e ∈ t :: earlier, Wf e := fun e hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact wf
      · exact (he e hm).1
    have callsOk : CallsOk (choose P (t :: earlier)) g P (t :: earlier) θm [] (calls c.proof) := by
      intro q hq u hf θl hlq hdata hwit htq hhypsq _
      have wfu := thms u (List.mem_of_find?_eq_some hf)
      refine use_thm wfu hf hlq hdata hwit ?_
      rw [List.find?_cons] at hf
      split at hf
      · -- 自分自身: 帰納法の仮定
        rename_i hname
        cases hf
        have hname' : q.1 = t.name := by
          have := (beq_iff_eq).mp hname
          exact this.symm
        refine ih _ ?_ θl rfl htq
        have dec : (calls c.proof).all (fun q => q.1 != t.name ||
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
        have small := tsize_smaller θm this
        have sz : tsize (p.sub θm) = tsize (θ k) := by
          rw [← ep, ← tsize_strip, at_ k h1, tsize_strip]
        rw [← hN, hdata k a ha]
        omega
      · -- 前の定理
        have mem := List.mem_of_find?_eq_some hf
        exact (he u mem).2 θl htq hhypsq
    have pr := collect_ok thms hΓ (by intro h hm; cases hm) c.proof _ _ eqs m hcol (σ := σ)
      (fun e hm => Prolog.unify_sound _ _ _ hu e hm) callsOk
    -- 「ある」値は、解いた置き換えから読む
    let τ : Nat → Term := fun j =>
      if t.exs.contains j then .var (bound c.pats + j) else rigid ((c.pats[j]?).getD (.var j))
    let θc : Nat → Term := fun j => unrig (choose P (t :: earlier)) θm (σ.apply (τ j))
    have inst : unrig (choose P (t :: earlier)) θm (σ.apply (t.goal.sub τ)) = t.goal.sub θc := by
      rw [Prolog.apply_eq_sub, Prolog.sub_sub, unrig_sub _ θm _ _ wf.goal]
      congr 1
      funext j
      simp only [θc]
      rw [← Prolog.apply_eq_sub]
    change Proves P (unrig (choose P (t :: earlier)) θm (σ.apply (t.goal.sub τ))) at pr
    rw [inst] at pr
    refine ⟨fun j => if j ∈ t.exs then θc j else θ j, fun v hv => by simp [hv], ?_⟩
    refine .congr ?_ pr
    simp only [Prolog.strip_sub]
    refine sub_congr _ fun x hx => ?_
    rw [vars_strip] at hx
    by_cases hmx : x ∈ t.exs
    · simp [hmx]
    · have hx' : x < t.types.length := (hvars x hx).resolve_right hmx
      have i1 : x < c.pats.length := by omega
      have e : τ x = rigid c.pats[x] := by simp [τ, hmx, i1]
      simp only [θc, hmx, ↓reduceIte, e, apply_rigid]
      rw [unrig_rigid _ θm _ (hpn _ (List.getElem_mem i1)), at_ x i1]
  intro θ typed _
  exact main _ θ rfl typed

/-- 仮定のある定理。1 番目の仮定の導出の高さの帰納法。 -/
theorem deriv_holds {g P earlier t} (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e) (wf : Wf t)
    (hne : t.hyps ≠ []) (hexs : t.exs = [])
    (hcases : ∀ c ∈ t.cases, checkDeriv g P (t :: earlier) t c = .ok ())
    (hm : missingD P 100 t.hyps (t.cases.map (·.dpats)) = none) : Holds g P t := by
  have nd_le : t.types.length ≤ t.nvars := by unfold Thm.nvars; omega
  have vars_lt : ∀ u ∈ t.goal :: t.hyps, ∀ v ∈ u.vars, v < t.nvars := by
    intro u hu v hv
    have := lt_bound hu hv
    unfold Thm.nvars
    omega
  let W := choose P (t :: earlier)
  have main : ∀ N (θ : Nat → Term), Typed g t θ → ∀ J0 rest, t.hyps = J0 :: rest →
      ProvesN P N (J0.sub θ) → (∀ J ∈ rest, Proves P (J.sub θ)) → Proves P (t.goal.sub θ) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
    intro θ typed J0 rest hhyps h0 hrest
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
    obtain ⟨eqs, H, n, σ, Γ, hs, hu, hb, hnrH, hnrG, hdec, hcp⟩ := checkDeriv_ok (hcases c hc)
    obtain ⟨eqs2, m2, σ2, hcol, hu2⟩ := checkProof_ok hcp
    obtain ⟨Θ, old, solved, prH, smallH⟩ := split_ok t.hyps c.dpats t.nvars eqs H n hs
      (fun J hJ => vars_lt J (List.mem_cons_of_mem _ hJ)) θ (ProvesN P m)
      (fun _ _ e h => .congr e h) cols
    have mg : MoreGeneral Θ σ := (unify_complete Θ _ _ solved).2 σ hu
    have hΓ : EnvOk g (fun _ _ => False) Θ Γ := by
      refine Poly.bindAll_sound hb ?_ (by intro p hp; cases hp)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, List.length_map, List.length_range, Nat.lt_min] at hi
      rw [List.getElem_zip, List.getElem_map, List.getElem_range] at e
      subst e
      have typed_i : HasType g (fun _ _ => False) t.types[i] (θ i) :=
        typed (t.types[i], θ i) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      refine (Poly.hasType_strip _ _).mp ?_
      show HasType g _ t.types[i] ((σ.apply (.var i)).sub Θ).strip
      rw [← mg i, old i (by omega)]
      exact typed_i.strip
    have hH : HypsOk W P Θ (H.map fun h => rigid (σ.apply h)) := by
      intro x hx
      obtain ⟨h0', hm0, rfl⟩ := List.mem_map.mp hx
      refine ⟨fun σ' => apply_rigid σ' _, ?_⟩
      rw [unrig_rigid W Θ _ (hnrH _ (List.mem_map_of_mem hm0))]
      exact .congr (absorb mg h0').symm (prH h0' hm0)
    have thms : ∀ e ∈ t :: earlier, Wf e := fun e hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact wf
      · exact (he e hm).1
    have callsOk : CallsOk W g P (t :: earlier) Θ (H.map fun h => rigid (σ.apply h))
        (calls (c.proof.subst σ)) := by
      intro q hq u hf θl hlq hdata hwit htq hhq link
      have wfu := thms u (List.mem_of_find?_eq_some hf)
      refine use_thm (P := P) wfu hf hlq hdata hwit ?_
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
        rw [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨h0', hget, rfl⟩ := hx
        have hmem : h0' ∈ H.take (firstCount P c.dpats) :=
          List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take, if_pos hi]; exact hget⟩
        rw [unrig_rigid W Θ _ (hnrH _ (List.mem_map_of_mem (List.mem_of_getElem? hget)))] at ex
        have small : ProvesN P m (J0.sub θl) :=
          .congr (ex.trans (absorb mg h0')).symm (smallH h0' hmem)
        refine ⟨θl, fun _ _ => rfl, ?_⟩
        exact ih m (by omega) θl htq J0 rest hhyps small
          (fun J hJ => hhq J (by rw [hhyps]; exact List.mem_cons_of_mem _ hJ))
      · -- 前の定理
        have mem := List.mem_of_find?_eq_some hf
        exact (he u mem).2 θl htq hhq
    have pr := collect_ok thms hΓ hH _ _ n eqs2 m2 hcol (σ := σ2)
      (fun e hm => Prolog.unify_sound _ _ _ hu2 e hm) callsOk
    rw [apply_rigid, unrig_rigid W Θ _ hnrG] at pr
    have eg : t.goal.sub Θ = t.goal.sub θ :=
      sub_congr _ fun v hv => old v (vars_lt t.goal (by simp) v hv)
    rw [← eg]
    exact .congr (absorb mg t.goal) pr
  intro θ typed hyps
  refine ⟨θ, fun _ _ => rfl, ?_⟩
  cases hh : t.hyps with
  | nil => exact absurd hh hne
  | cons J0 rest =>
    rw [hh] at hyps
    obtain ⟨N, hN⟩ := (hyps J0 (by simp)).height
    exact main N θ typed J0 rest hh hN fun J hJ => hyps J (List.mem_cons_of_mem _ hJ)

theorem thm_holds {g P earlier t} (he : ∀ e ∈ earlier, Wf e ∧ Holds g P e)
    (h : checkThm g P earlier t = .ok ()) : Wf t ∧ Holds g P t := by
  unfold checkThm at h
  by_cases hnr : (noRigid t.goal && t.hyps.all noRigid) = true
  case neg => simp [hnr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hnr, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases htv : t.types.all Poly.noTvar = true
  case neg => simp [htv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [htv, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  by_cases hdup : earlier.any (·.name == t.name) = true
  case pos => simp [hdup, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hdup, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  rw [Bool.and_eq_true, List.all_eq_true] at hnr
  by_cases hge : (t.exs.all fun x => decide (t.types.length ≤ x)) = true
  case neg => simp [hge, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hge, ↓reduceIte] at h
  rw [List.all_eq_true] at hge
  have hge' : ∀ v ∈ t.exs, t.types.length ≤ v := fun v hv => by simpa using hge v hv
  by_cases hexh : (t.exs.isEmpty || t.hyps.isEmpty) = true
  case neg => simp [hexh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  simp only [hexh, ↓reduceIte] at h
  by_cases hemp : t.hyps.isEmpty = true
  · simp only [hemp, ↓reduceIte] at h
    by_cases hvars : ∀ x ∈ t.goal.vars, x < t.types.length ∨ x ∈ t.exs
    case neg => simp [hvars, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
    have hvb : (t.goal.vars.all fun x => decide (x < t.types.length) || t.exs.contains x) = true := by
      simpa using hvars
    simp only [hvb, ↓reduceIte] at h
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
    have hh : t.hyps = [] := by simpa using hemp
    have wf : Wf t := ⟨hnr.1, hnr.2, hge', fun _ => ⟨hh, hvars⟩⟩
    exact ⟨wf, data_holds he wf hh hvars (forM_ok hcases) hm hdec⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    cases hcases : t.cases.forM (checkDeriv g P (t :: earlier) t) with
    | error => rw [hcases] at h; cases h
    | ok =>
    rw [hcases] at h
    simp only at h
    cases hm : missingD P 100 t.hyps (t.cases.map (·.dpats)) with
    | some w => rw [hm] at h; cases h
    | none =>
      have hexs : t.exs = [] := by
        rw [Bool.or_eq_true] at hexh
        exact hexh.elim (by simp) (fun e => absurd e hemp)
      have wf : Wf t := ⟨hnr.1, hnr.2, hge', fun e => absurd hexs e⟩
      exact ⟨wf, deriv_holds he wf (fun e => hemp (by simp [e])) hexs (forM_ok hcases) hm⟩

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
