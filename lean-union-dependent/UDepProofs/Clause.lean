import UDepProofs.Subst

/-!
# 節の検査の健全性

検査器（`UDep/Check.lean`）は `partial` で書いてあり、そのままでは推論できない。
そこで、検査器がしていることを宣言的な規則（`HasD`、`BodyD`、`ClauseD`）で書き、
その規則が物差し（`Mem`、`Derivable`、`Valid`）に対して正しいことを示す。

1. `HasD Γ t T`: 開いた項 `t`（節の変数を含む）が、文脈 `Γ` の下で型 `T` を持つ
2. `BodyD`: 節の本体のゴールを順に型付けする。呼ぶ述語の型を `ρ` で写し、出力の変数を文脈に足す
3. `ClauseD`: 頭の出力が、本体の後の文脈で、述語の出力の型を持つ
-/
namespace UDep.Sem
open Prolog (Term)

/-! ## 開いた項の型付け -/

/-- 文脈を満たす: 変数の値が、その型に入る。 -/
def Sat (env : Env) (θ : Nat → Term) (Γ : List (Nat × Term)) : Prop :=
  ∀ x A, (x, A) ∈ Γ → Mem env (θ x) (A.sub θ)

inductive HasD (env : Env) (Γ : List (Nat × Term)) : Term → Term → Prop where
  | var : (x, A) ∈ Γ → HasD env Γ (.var x) A
  /-- 部分型で広げる。 -/
  | sub : HasD env Γ t A → SubD env [] A B → HasD env Γ t B
  | unionL : shape env T = .union A B → HasD env Γ t A → HasD env Γ t T
  | unionR : shape env T = .union A B → HasD env Γ t B → HasD env Γ t T
  | inter : shape env T = .inter A B → HasD env Γ t A → HasD env Γ t B → HasD env Γ t T
  | top : shape env T = .top → HasD env Γ t T
  | data : shape env T = .data d us → HasD env Γ t (unfold d us) → HasD env Γ t T
  | con : shape env T = .con l Ts → ts.length = Ts.length →
      (∀ i (h : i < ts.length) (h' : i < Ts.length), HasD env Γ ts[i] Ts[i]) →
      HasD env Γ (.node sp l ts) T
  /-- 判断の型。`σ` は規則の変数を、節の項に写す。 -/
  | rule : shape env T = .fam f us → k ∈ env.ktors → symName k.result = some f →
      args.length = k.nimpl + k.args.length → k.implTypes.length = k.nimpl →
      (∀ i (h : i < k.nimpl) (h' : i < args.length), (σ i).strip = args[i].strip) →
      (k.result.sub σ).strip = T.strip →
      (∀ i (h : i < k.args.length) (h' : k.nimpl + i < args.length),
        HasD env Γ args[k.nimpl + i] (k.args[i].sub σ)) →
      (∀ i (h : i < k.nimpl) (h' : i < args.length) (h'' : i < k.implTypes.length),
        HasD env Γ args[i] (k.implTypes[i].sub σ)) →
      HasD env Γ (.node sp (.sym k.name) args) T

/-- 開いた項の型付けは、文脈を満たす閉じた値で置き換えると、型の意味に合う。 -/
theorem hasD_sound {env : Env} (hwf : WF env) {θ : Nat → Term} (hθ : ∀ v, closed (θ v))
    {Γ} (hΓ : Sat env θ Γ) {t T} (d : HasD env Γ t T) : Mem env (t.sub θ) (T.sub θ) := by
  induction d with
  | var hm => simpa [Term.sub] using hΓ _ _ hm
  | sub _ hs ih => exact subD_sound env (by simpa using subD_subst hwf θ hs) ih
  | unionL hs _ ih => exact .unionL (shape_subst_of hs (by simp)) ih
  | unionR hs _ ih => exact .unionR (shape_subst_of hs (by simp)) ih
  | inter hs _ _ ih1 ih2 => exact .inter (shape_subst_of hs (by simp)) ih1 ih2
  | top hs => exact .top (shape_subst_of hs (by simp)) (closed_sub hθ _)
  | data hs _ ih =>
    obtain ⟨hd, hlen⟩ := shape_data hs
    refine .data (shape_subst_of hs (by simp)) ?_
    rw [unfold_sub θ hlen (hwf _ hd)]
    exact ih
  | con hs hlen _ ih =>
    simp only [Term.sub]
    refine .con (shape_subst_of hs (by simp)) (by simp [hlen]) ?_
    intro i h h'
    simp only [List.getElem_map]
    exact ih i (by simpa using h) (by simpa using h')
  | @rule T f us k σ args sp hs hk hf hlen hil hσ hres _ _ ih1 ih2 =>
    simp only [Term.sub]
    refine .rule (σ := fun i => (σ i).sub θ) (shape_subst_of hs (by simp)) hk hf
      (by simp [hlen]) hil ?_ ?_ ?_ ?_
    · intro i h h'
      simp only [List.getElem_map]
      exact strip_eq_sub θ (hσ i h (by simpa using h'))
    · rw [← sub_sub]; exact strip_eq_sub θ hres
    · intro i h h'
      simp only [List.getElem_map]
      rw [← sub_sub]
      exact ih1 i h (by simpa using h')
    · intro i h h' h''
      simp only [List.getElem_map]
      rw [← sub_sub]
      exact ih2 i h (by simpa using h') h''

/-! ## 補助: 決まる変数、値の書き足し -/

/-- 項 `t` の値は、`D` の変数の値だけで決まる。 -/
def Det (D : List Nat) (t : Term) : Prop :=
  ∀ θ1 θ2 : Nat → Term, (∀ v ∈ D, θ1 v = θ2 v) → t.sub θ1 = t.sub θ2

theorem Det.mono {D D' : List Nat} {t : Term} (h : Det D t) (hs : ∀ v ∈ D, v ∈ D') : Det D' t :=
  fun θ1 θ2 hag => h θ1 θ2 fun v hv => hag v (hs v hv)

/-- 文脈の変数は `D` にあり、型は `D` で決まる。 -/
def WFC (D : List Nat) (Γ : List (Nat × Term)) : Prop :=
  ∀ x A, (x, A) ∈ Γ → x ∈ D ∧ Det D A

/-- 出力の変数 `outs` に値 `ys` を書き足す。 -/
def upd (θ : Nat → Term) (outs : List Nat) (ys : List Term) : Nat → Term :=
  fun v => if v ∈ outs then ys.getD (outs.idxOf v) top else θ v

theorem upd_out {θ : Nat → Term} {outs : List Nat} {ys : List Term} (hnd : outs.Nodup) (j : Nat)
    (hj : j < outs.length) (hj' : j < ys.length) : upd θ outs ys outs[j] = ys[j] := by
  simp [upd, hnd.idxOf_getElem j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']

theorem upd_not {θ : Nat → Term} {outs : List Nat} {ys : List Term} {v : Nat} (h : v ∉ outs) :
    upd θ outs ys v = θ v := by simp [upd, h]

theorem Derivable.of_strip {P : Prolog.Program} {g g' : Term} (d : Derivable P g)
    (h : g.strip = g'.strip) : Derivable P g' := by
  induction d generalizing g' with
  | step hc hθ hh hb _ => exact .step hc hθ (hh.trans h) hb
  | @call sp sp' l as more _ ih =>
    cases g' with
    | var n => simp [Term.strip] at h
    | node sp2 l2 args2 =>
      simp only [Term.strip, Term.node.injEq] at h
      obtain ⟨_, rfl, h⟩ := h
      cases args2 with
      | nil => simp at h
      | cons a rest =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨ha, hrest⟩ := h
        cases a with
        | var _ => simp [Term.strip] at ha
        | node sp3 l3 as3 =>
          simp only [Term.strip, Term.node.injEq] at ha
          obtain ⟨_, rfl, has⟩ := ha
          exact .call (ih (by simp [Term.strip, List.map_append, has, hrest]))

theorem strip_eq_var {t : Term} {n : Nat} (h : t.strip = (Term.var n).strip) : t = .var n := by
  cases t <;> simp_all [Term.strip]

theorem Mem.closed {env : Env} {t T : Term} (h : Mem env t T) : closed t := by
  obtain ⟨n, hn⟩ := h.toH; exact hn.closed

theorem top_closed : closed top := by simp [top, closed, Term.ground]

theorem semTy_eq {a : Arg} (h : predTy? a.ty = none) : semTy a = a.ty := by simp [semTy, h]

theorem semTy_vars (a : Arg) : ∀ v ∈ (semTy a).vars, v ∈ a.ty.vars := by
  intro v hv
  unfold semTy at hv
  split at hv
  · simp [top, Term.vars] at hv
  · exact hv

/-- 出力の名前でない変数か、ある出力の名前か。 -/
theorem out_binder_cases (outs : List Arg) (v : Nat) :
    (outs.all fun a => a.binder != some v) = true ∨
    ∃ j, ∃ (h : j < outs.length), outs[j].binder = some v := by
  by_cases hv : (outs.all fun a => a.binder != some v) = true
  · exact .inl hv
  · right
    refine Classical.byContradiction fun hne => hv ?_
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    simp only [bne_iff_ne, ne_eq]
    intro hb
    exact hne ⟨j, hj, hb⟩

/-! ## 本体のゴール

ゴール `q[暗黙, 入力, 出力]` は、呼ぶ述語 `q` の型を `ρ` で節の項に写して型付けする。
出力は新しい変数で、`q` の出力の型を持つものとして文脈に足す。
`Calls q ins` は、`q` をこの入力で呼んでよいこと（再帰なら、入力が小さくなること）。 -/
inductive BodyD (env : Env) (sigs : List Sig) (Calls : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop) :
    List Nat → List (Nat × Term) → List Term → List Nat → List (Nat × Term) → Prop where
  | nil : BodyD env sigs Calls D Γ [] D Γ
  | call {D : List Nat} {Γ : List (Nat × Term)} {rest : List Term} {D' : List Nat}
      {Γ' : List (Nat × Term)} {g : Term}
      {q : Sig} {ρ : Nat → Term} {ins : List Term} {outs : List Nat} :
      q ∈ sigs → Calls q ins ρ Γ →
      ins.length = q.ins.length → outs.length = q.outs.length →
      (∀ i (h : i < q.ins.length) (h' : i < ins.length), binds ρ q.ins[i] ins[i]) →
      (∀ i (h : i < q.outs.length) (h' : i < outs.length), binds ρ q.outs[i] (.var outs[i])) →
      (∀ i (h : i < q.ins.length) (h' : i < ins.length), HasD env Γ ins[i] ((semTy q.ins[i]).sub ρ)) →
      (∀ i (h : i < q.impl.length) (h' : i < q.implTypes.length),
        HasD env Γ (ρ q.impl[i]) (q.implTypes[i].sub ρ)) →
      (∀ t ∈ ins, Det D t) → (∀ v ∈ q.impl, Det D (ρ v)) →
      (∀ v, (q.outs.all fun a => a.binder != some v) = true → Det D (ρ v)) →
      outs.Nodup → (∀ y ∈ outs, y ∉ D) →
      BodyD env sigs Calls (outs ++ D) (Γ ++ outs.zip (q.outs.map fun a => a.ty.sub ρ)) rest D' Γ' →
      g.strip = (Term.node none (.sym q.name) (q.impl.map ρ ++ ins ++ outs.map .var)).strip →
      BodyD env sigs Calls D Γ (g :: rest) D' Γ'

theorem body_sound {env : Env} (hwf : WF env) {P : Prolog.Program} {sigs : List Sig}
    {Calls : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop} {D0 : List Nat} {θ0 : Nat → Term}
    (hcall : ∀ q ins ρ Γ (θ : Nat → Term), q ∈ sigs → Calls q ins ρ Γ → (∀ v ∈ D0, θ v = θ0 v) →
      (∀ v, closed (θ v)) → Sat env θ Γ →
      ValidWith env P q (fun v => (ρ v).sub θ) (ins.map (·.sub θ)) True)
    {D Γ gs D' Γ'} (d : BodyD env sigs Calls D Γ gs D' Γ') :
    ∀ θ : Nat → Term, (∀ v, closed (θ v)) → (∀ v ∈ D0, θ v = θ0 v) → (∀ v ∈ D0, v ∈ D) →
      WFC D Γ → Sat env θ Γ →
      ∃ θ' : Nat → Term, (∀ v, closed (θ' v)) ∧ (∀ v ∈ D, θ' v = θ v) ∧ (∀ v ∈ D, v ∈ D') ∧
        WFC D' Γ' ∧ Sat env θ' Γ' ∧ ∀ g ∈ gs, Derivable P (g.sub θ') := by
  induction d with
  | nil =>
    intro θ hθ _ _ hwfc hsat
    exact ⟨θ, hθ, fun _ _ => rfl, fun _ h => h, hwfc, hsat, by simp⟩
  | @call D Γ rest D' Γ' g q ρ ins outs hq hc hilen holen hbi hbo0 hti htimpl hdi hdimpl hdρ hnd hfresh
      _ hgs ih =>
    have hbo : ∀ j (hj : j < q.outs.length) (hj' : j < outs.length) v, q.outs[j].binder = some v →
        ρ v = .var outs[j] := fun j hj hj' v hb => strip_eq_var (hbo0 j hj hj' v hb)
    intro θ hθ hag0 hsub hwfc hsat
    -- 呼ぶ述語が証明であることを使う
    have hv := hcall q ins ρ Γ θ hq hc hag0 hθ hsat
    obtain ⟨ys, σ', hylen, hσ'c, hσ'eq, hbind, hmem, hder⟩ := hv
      (fun v => closed_sub hθ _)
      (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact closed_sub hθ t)
      (by simp [hilen])
      (by intro i h h'; simp only [List.getElem_map]; intro b hb
          exact strip_eq_sub θ (hbi i h (by simpa using h') b hb))
      (by intro i h h'; simp only [List.getElem_map]; rw [← sub_sub]
          exact hasD_sound hwf hθ hsat (hti i h (by simpa using h')))
      (by intro i h h'; rw [← sub_sub]; exact hasD_sound hwf hθ hsat (htimpl i h h'))
      trivial
    have hyc : ∀ y ∈ ys, closed y := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact (hmem j (by omega) hj).closed
    let θ1 := upd θ outs ys
    have hθ1c : ∀ v, closed (θ1 v) := by
      intro v
      simp only [θ1, upd]
      split
      · rw [List.getD_eq_getElem?_getD]
        cases hg : ys[outs.idxOf v]? with
        | none => exact top_closed
        | some y => exact hyc y (List.mem_of_getElem? hg)
      · exact hθ v
    have hθ1D : ∀ v ∈ D, θ1 v = θ v := fun v hv => upd_not fun ho => hfresh v ho hv
    have hθ1o : ∀ j (hj : j < outs.length) (hj' : j < ys.length), θ1 outs[j] = ys[j] :=
      fun j hj hj' => upd_out hnd j hj hj'
    -- 出力の型: ρ を θ1 で閉じると、呼んだ述語の σ' になる
    have key : ∀ v, ((ρ v).sub θ1).strip = (σ' v).strip := by
      intro v
      rcases out_binder_cases q.outs v with hv | ⟨j, hj, hb⟩
      · rw [hσ'eq v hv, hdρ v hv θ1 θ hθ1D]
      · rw [hbind j hj (by omega) v hb, hbo j hj (by omega) v hb]
        simp only [Term.sub]
        rw [hθ1o j (by omega) (by omega)]
    have hdetρ : ∀ v, Det (outs ++ D) (ρ v) := by
      intro v
      rcases out_binder_cases q.outs v with hv | ⟨j, hj, hb⟩
      · exact (hdρ v hv).mono fun w hw => List.mem_append_right _ hw
      · rw [hbo j hj (by omega) v hb]
        intro θa θb hag
        simp only [Term.sub]
        exact hag _ (List.mem_append_left _ (List.getElem_mem _))
    have hwfc1 : WFC (outs ++ D) (Γ ++ outs.zip (q.outs.map fun a => a.ty.sub ρ)) := by
      intro x A hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨hx, hd⟩ := hwfc x A hm
        exact ⟨List.mem_append_right _ hx, hd.mono fun w hw => List.mem_append_right _ hw⟩
      · obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨List.mem_append_left _ (List.getElem_mem _), ?_⟩
        intro θa θb hag
        rw [sub_sub, sub_sub]
        congr 1
        funext v
        exact hdetρ v θa θb hag
    have hsat1 : Sat env θ1 (Γ ++ outs.zip (q.outs.map fun a => a.ty.sub ρ)) := by
      intro x A hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨hx, hd⟩ := hwfc x A hm
        rw [hθ1D x hx, hd θ1 θ hθ1D]
        exact hsat x A hm
      · obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [List.length_zip, List.length_map] at hj
        rw [hθ1o j (by omega) (by omega), sub_sub]
        refine (hmem j (by omega) (by omega)).of_stripT ?_
        exact (sub_strip_congr _ fun v _ => key v).symm
    obtain ⟨θ', hθ'c, hθ'ag, hDD', hwfc', hsat', hders⟩ := ih θ1 hθ1c
      (fun v hv => by rw [hθ1D v (hsub v hv)]; exact hag0 v hv)
      (fun v hv => List.mem_append_right _ (hsub v hv)) hwfc1 hsat1
    have hθ'D : ∀ v ∈ D, θ' v = θ v := fun v hv => by
      rw [hθ'ag v (List.mem_append_right _ hv)]; exact hθ1D v hv
    refine ⟨θ', hθ'c, hθ'D, fun v hv => hDD' v (List.mem_append_right _ hv), hwfc', hsat', ?_⟩
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine hder.of_strip ?_
      rw [strip_eq_sub θ' hgs]
      have h1 : (q.impl.map ρ).map (·.sub θ') = q.impl.map fun v => (ρ v).sub θ := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro v hv
        exact hdimpl v hv θ' θ hθ'D
      have h2 : ins.map (·.sub θ') = ins.map (·.sub θ) := by
        apply List.map_congr_left
        intro t ht
        exact hdi t ht θ' θ hθ'D
      have h3 : (outs.map Term.var).map (·.sub θ') = ys := by
        apply List.ext_getElem (by simp; omega)
        intro j hj hj'
        simp only [List.getElem_map, Term.sub]
        simp only [List.length_map] at hj
        rw [hθ'ag _ (List.mem_append_left _ (List.getElem_mem _))]
        exact hθ1o j hj hj'
      simp only [Term.sub, Term.strip, List.map_append, h1, h2, h3]
    · exact hders g hg

/-! ## 節 -/

/-- 節 `c` が述語 `p` の証明の 1 つの場合になっている。頭は `p[暗黙, 入力, 出力]`。
`Γ0` は頭の入力の型から読み取った文脈（`D0` はその変数）。本体の後の文脈で、頭の出力が出力の型を持つ。 -/
structure ClauseD (env : Env) (sigs : List Sig) (Calls : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop) (p : Sig)
    (c : Prolog.Clause) (D0 : List Nat) (Γ0 : List (Nat × Term)) (ρ : Nat → Term)
    (ins outs : List Term) : Prop where
  head : c.head.strip = (Term.node none (.sym p.name) (p.impl.map ρ ++ ins ++ outs)).strip
  body : ∃ D' Γ', BodyD env sigs Calls D0 Γ0 c.body D' Γ' ∧
    ∀ i (h : i < outs.length) (h' : i < p.outs.length), HasD env Γ' outs[i] (p.outs[i].ty.sub ρ)
  outLen : outs.length = p.outs.length
  outBinds : ∀ i (h : i < p.outs.length) (h' : i < outs.length), binds ρ p.outs[i] outs[i]

/-- 節の健全性: 呼ぶ述語が証明で、頭の文脈を満たす値があれば、
本体を満たすように出力の変数を決められ、頭が導け、頭の出力は出力の型に入る。 -/
theorem clause_sound {env : Env} (hwf : WF env) {P : Prolog.Program} {sigs : List Sig}
    {Calls : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop} {p : Sig} {c : Prolog.Clause} {D0 Γ0 ρ ins outs}
    (hc : ClauseD env sigs Calls p c D0 Γ0 ρ ins outs) (hcP : c ∈ P)
    {θ : Nat → Term} (hθ : ∀ v, closed (θ v)) (hwfc : WFC D0 Γ0) (hsat : Sat env θ Γ0)
    (hcall : ∀ q ins ρ' Γ (θ1 : Nat → Term), q ∈ sigs → Calls q ins ρ' Γ → (∀ v ∈ D0, θ1 v = θ v) →
      (∀ v, closed (θ1 v)) → Sat env θ1 Γ →
      ValidWith env P q (fun v => (ρ' v).sub θ1) (ins.map (·.sub θ1)) True) :
    ∃ θ' : Nat → Term, (∀ v, closed (θ' v)) ∧ (∀ v ∈ D0, θ' v = θ v) ∧
      Derivable P (c.head.sub θ') ∧
      ∀ i (h : i < outs.length) (h' : i < p.outs.length),
        Mem env (outs[i].sub θ') ((p.outs[i].ty.sub ρ).sub θ') := by
  obtain ⟨D', Γ', hb, hout⟩ := hc.body
  obtain ⟨θ', hθ'c, hag, _, _, hsat', hders⟩ :=
    body_sound hwf hcall hb θ hθ (fun _ _ => rfl) (fun _ h => h) hwfc hsat
  exact ⟨θ', hθ'c, hag, .step hcP hθ'c rfl hders,
    fun i h h' => hasD_sound hwf hθ'c hsat' (hout i h h')⟩

/-- 呼んでよい: ほかの述語（述語の型の引数がないもの）か、入力が小さくなる自分自身。 -/
def CallsOf (p : Sig) (others : List Sig) (μ : List Term → Nat) (headIns : List Term)
    (q : Sig) (ins : List Term) (_ρ : Nat → Term) (_Γ : List (Nat × Term)) : Prop :=
  (q ∈ others ∧ ∀ a ∈ q.ins, predTy? a.ty = none) ∨ (q = p ∧ ∀ θ, μ (ins.map (·.sub θ)) < μ (headIns.map (·.sub θ)))

theorem all_false_of_binder {outs : List Arg} {i : Nat} (h : i < outs.length) {b : Nat}
    (hb : outs[i].binder = some b) : (outs.all fun a => a.binder != some b) = false := by
  rw [Bool.eq_false_iff]
  intro ha
  rw [List.all_eq_true] at ha
  have := ha _ (List.getElem_mem h)
  simp [hb] at this

theorem BodyD.mono {env : Env} {sigs sigs' : List Sig} {Calls Calls' : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop}
    (hm : ∀ q ins ρ Γ, q ∈ sigs → Calls q ins ρ Γ → q ∈ sigs' ∧ Calls' q ins ρ Γ)
    {D Γ gs D' Γ'} (d : BodyD env sigs Calls D Γ gs D' Γ') : BodyD env sigs' Calls' D Γ gs D' Γ' := by
  induction d with
  | nil => exact .nil
  | call hq hc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 _ hg ih =>
    exact .call (hm _ _ _ _ hq hc).1 (hm _ _ _ _ hq hc).2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ih hg

theorem ClauseD.mono {env : Env} {sigs sigs' : List Sig} {Calls Calls' : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop}
    (hm : ∀ q ins ρ Γ, q ∈ sigs → Calls q ins ρ Γ → q ∈ sigs' ∧ Calls' q ins ρ Γ)
    {p c D0 Γ0 ρ ins outs} (hc : ClauseD env sigs Calls p c D0 Γ0 ρ ins outs) :
    ClauseD env sigs' Calls' p c D0 Γ0 ρ ins outs := by
  obtain ⟨D', Γ', hb, ho⟩ := hc.body
  exact { head := hc.head, body := ⟨D', Γ', hb.mono hm, ho⟩, outLen := hc.outLen, outBinds := hc.outBinds }

/-! ## 相互再帰の群

群 `G` は述語と、その入力の大きさ `μ` の組の列。群の中の `p` が群の中の `q` を呼べるのは、
`q` の入力の大きさが `p` の頭の入力の大きさより小さい時だけ。群の外（`others`）は自由に呼べる。
自分だけの群が、ふつうの再帰。 -/

def CallsG (G : List (Sig × (List Term → Nat))) (others : List Sig) (pars : List (Nat × PredTy))
    (μ : List Term → Nat) (headIns : List Term) (ρh : Nat → Term) (q : Sig) (ins : List Term)
    (ρ : Nat → Term) : Prop :=
  q ∈ others ∨ (∃ μq, (q, μq) ∈ G ∧ ∀ θ, μq (ins.map (·.sub θ)) < μ (headIns.map (·.sub θ))) ∨
    -- 述語の型の引数を呼ぶ（call[F, ..]）。F と、型の局所でない変数は、頭と同じ
    (∃ b pt, (b, pt) ∈ pars ∧ q = predSig b pt ∧ ∀ v ∈ b :: predOuter pt, (ρ v).strip = (ρh v).strip)

/-! ## 名前で渡す述語

述語 `f` を、述語の型 `s`（`predSig b pt`）の値として渡す。`f` の型の変数を写し `τ` で `s` の変数に写すと、
入力と出力の型が `s` と同じになる（`Simulates`）。今は、部分適用なし、暗黙の引数なし、
述語の型の入力なしの `f` だけ。 -/

/-- 述語の型 `f` に出てくる型の変数。 -/
def fTyVars (f : Sig) : List Nat := (f.ins ++ f.outs).flatMap (·.ty.vars)

theorem sub_closed {σ : Nat → Term} : (t : Term) → closed t → t.sub σ = t
  | .var x, h => by simp [closed, Term.ground] at h
  | .node sp l as, h => by
    simp only [closed, Term.ground, List.all_eq_true] at h
    simp only [Term.sub]
    congr 1
    calc List.map (Term.sub σ) as = List.map id as :=
          List.map_congr_left fun a ha => sub_closed a (h ⟨a, ha⟩ (by simp))
      _ = as := List.map_id as

/-- 述語 `f` の暗黙の引数の型は、入力の型から出る（判断の型の索引から読める）。 -/
def ImplTyped (env : Env) (f : Sig) : Prop :=
  ∀ (σ : Nat → Term) (xs : List Term), (∀ v, closed (σ v)) → xs.length = f.ins.length →
    (∀ i (h : i < f.ins.length) (h' : i < xs.length), Mem env xs[i] ((semTy f.ins[i]).sub σ)) →
    ∀ i (h : i < f.impl.length) (h' : i < f.implTypes.length), Mem env (σ f.impl[i]) (f.implTypes[i].sub σ)

/-- 暗黙の引数を補う中継ぎの節 `f[xs] :- f[is, xs]` がプログラムにある。 -/
def Wrapper (P : Prolog.Program) (f : Sig) : Prop :=
  let n := f.ins.length + f.outs.length
  ∃ c ∈ P, c.head.strip = (Term.node none (.sym f.name) ((List.range n).map .var)).strip ∧
    c.body.map Term.strip =
      [(Term.node none (.sym f.name) ((List.range f.impl.length).map (fun i => .var (n + i)) ++
        (List.range n).map .var)).strip]

theorem wrapper_derivable {P : Prolog.Program} {f : Sig} (hw : Wrapper P f) {vs as : List Term}
    (hvl : vs.length = f.impl.length) (hal : as.length = f.ins.length + f.outs.length)
    (hvc : ∀ x ∈ vs, closed x) (hac : ∀ x ∈ as, closed x)
    (hd : Derivable P (.node none (.sym f.name) (vs ++ as))) : Derivable P (.node none (.sym f.name) as) := by
  obtain ⟨c, hcP, hh, hb⟩ := hw
  let n := f.ins.length + f.outs.length
  let θ : Nat → Term := fun v => if v < n then as.getD v top else vs.getD (v - n) top
  have hθc : ∀ v, closed (θ v) := by
    intro v
    simp only [θ]
    split
    · rw [List.getD_eq_getElem?_getD]
      cases hg : as[v]? with
      | none => exact top_closed
      | some y => exact hac y (List.mem_of_getElem? hg)
    · rw [List.getD_eq_getElem?_getD]
      cases hg : vs[v - n]? with
      | none => exact top_closed
      | some y => exact hvc y (List.mem_of_getElem? hg)
  have has : ((List.range n).map Term.var).map (Term.sub θ) = as := by
    apply List.ext_getElem (by simp [n, hal])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [Term.sub, θ, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hvs : ((List.range f.impl.length).map (fun i => Term.var (n + i))).map (Term.sub θ) = vs := by
    apply List.ext_getElem (by simp [hvl])
    intro i h1 h2
    have : ¬ (n + i < n) := by omega
    simp [Term.sub, θ, this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  refine .step hcP hθc ?_ ?_
  · rw [strip_eq_sub θ hh]
    simp only [Term.sub]
    rw [has]
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hj' : j < (c.body.map Term.strip).length := by simpa using hj
    have e := List.getElem_of_eq hb hj'
    simp only [List.getElem_map] at e
    have hl1 : c.body.length = 1 := by simpa using congrArg List.length hb
    have hj0 : j = 0 := by omega
    subst hj0
    refine hd.of_strip ?_
    rw [strip_eq_sub θ e]
    simp only [List.getElem_cons_zero, Term.sub, List.map_append]
    rw [hvs, has]

theorem mapM_mem {α β} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by simp at h; subst h; simp at hy
  | a :: l, r, h, y, hy => by
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [List.mapM_cons, ha, hl] at h
      | some bs =>
        simp [List.mapM_cons, ha, hl] at h
        subst h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_mem hl y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mem_vars_node {sp l} {as : List Term} {v : Nat} :
    v ∈ (Term.node sp l as).vars ↔ ∃ a ∈ as, v ∈ a.vars := by
  simp [Term.vars]

theorem predArg_vars {x : Term} {c : Option Term × Term} (h : predArg x = some c) :
    (∀ v ∈ c.2.vars, v ∈ x.vars) ∧ ∀ v ∈ c.1.toList.flatMap Term.vars, v ∈ x.vars := by
  unfold predArg at h
  split at h <;> simp at h <;> subst h
  all_goals
    constructor <;> intro v hv
    all_goals simp at hv
    all_goals rw [mem_vars_node]
    all_goals simp [hv]

theorem predTy_vars {T : Term} {pt : PredTy} (h : predTy? T = some pt) :
    ∀ c ∈ pt.ins ++ pt.outs, (∀ v ∈ c.2.vars, v ∈ T.vars) ∧
      ∀ v ∈ c.1.toList.flatMap Term.vars, v ∈ T.vars := by
  unfold predTy? at h
  split at h
  · rename_i sp sp1 l1 ls sp2 l2 is sp3 l3 os
    cases hi : is.mapM predArg with
    | none => simp [hi] at h
    | some ins =>
    cases ho : os.mapM predArg with
    | none => simp [hi, ho] at h
    | some outs =>
    simp [hi, ho] at h
    subst h
    intro c hc
    have hT : ∀ x ∈ is ++ os, ∀ v ∈ x.vars, v ∈ (Term.node sp (.sym "#pred")
        [.node sp1 l1 ls, .node sp2 l2 is, .node sp3 l3 os]).vars := by
      intro x hx v hv
      rw [mem_vars_node]
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨Term.node sp2 l2 is, by simp, mem_vars_node.2 ⟨x, hx, hv⟩⟩
      · exact ⟨Term.node sp3 l3 os, by simp, mem_vars_node.2 ⟨x, hx, hv⟩⟩
    obtain ⟨x, hx, hpx⟩ : ∃ x ∈ is ++ os, predArg x = some c := by
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨x, hx, e⟩ := mapM_mem hi c hc; exact ⟨x, List.mem_append_left _ hx, e⟩
      · obtain ⟨x, hx, e⟩ := mapM_mem ho c hc; exact ⟨x, List.mem_append_right _ hx, e⟩
    obtain ⟨h1, h2⟩ := predArg_vars hpx
    exact ⟨fun v hv => hT x hx v (h1 v hv), fun v hv => hT x hx v (h2 v hv)⟩
  · simp at h

/-- 一階で、局所の変数も名前も持たない述語の型 `pf`、`ps` は、写し `τ`、`κ` で同じ型になる。 -/
def PredMatch (pf ps : PredTy) (τ κ : Nat → Term) : Prop :=
  FOPred pf ∧ FOPred ps ∧ pf.locals = [] ∧ ps.locals = [] ∧
  (∀ c ∈ pf.ins ++ pf.outs, c.1 = none) ∧ (∀ c ∈ ps.ins ++ ps.outs, c.1 = none) ∧
  pf.ins.length = ps.ins.length ∧ pf.outs.length = ps.outs.length ∧
  (∀ j (h : j < pf.ins.length) (h' : j < ps.ins.length),
    ((pf.ins[j].2).sub τ).strip = ((ps.ins[j].2).sub κ).strip) ∧
  (∀ j (h : j < pf.outs.length) (h' : j < ps.outs.length),
    ((pf.outs[j].2).sub τ).strip = ((ps.outs[j].2).sub κ).strip)

/-- `κ` は、`s` の型の変数のいくつかを、呼ぶ所で決まった項に決める（外の変数。閉じた値か、同じ値に
決まったほかの外の変数）。 -/
structure Simulates (env : Env) (f s : Sig) (τ κ : Nat → Term) (k : Nat) : Prop where
  inLen : f.ins.length = k + s.ins.length
  outLen : f.outs.length = s.outs.length
  /-- 先に渡した述語の型の外の変数は、`f` の入力の名前ではない。 -/
  capPred : ∀ i (h : i < k) (h' : i < f.ins.length) pt, predTy? f.ins[i].ty = some pt →
    ∀ v ∈ predOuter pt, some v ∉ f.ins.map (·.binder)
  /-- 先に渡した `k` 個の入力の名前は、型に出てこない。 -/
  capBind : ∀ i (h : i < k) (h' : i < f.ins.length) v, f.ins[i].binder = some v → v ∉ fTyVars f
  /-- 入力は広げてよく、出力は狭めてよい（部分型）。 -/
  inTy : ∀ i (h : k + i < f.ins.length) (h' : i < s.ins.length), predTy? f.ins[k + i].ty = none →
    predTy? s.ins[i].ty = none ∧ SubD env [] (s.ins[i].ty.sub κ) (f.ins[k + i].ty.sub τ)
  /-- 述語の型の入力（入力に述語を取る述語の型）: 一階で、局所の変数も名前も持たず、写すと同じ型。
  `s` の側は名前を持ち、その名前は型に出てこない。 -/
  inPred : ∀ i (h : k + i < f.ins.length) (h' : i < s.ins.length) pf, predTy? f.ins[k + i].ty = some pf →
    ∃ ps u, predTy? s.ins[i].ty = some ps ∧ s.ins[i].binder = some u ∧ u ∉ predOuter ps ∧
      PredMatch pf ps τ κ
  outTy : ∀ i (h : i < f.outs.length) (h' : i < s.outs.length),
    SubD env [] (f.outs[i].ty.sub τ) (s.outs[i].ty.sub κ)
  kap : ∀ v, κ v = .var v ∨ ((s.outs.all fun a => a.binder != some v) = true ∧
    ∀ u ∈ (κ v).vars, (s.outs.all fun a => a.binder != some u) = true)
  /-- `f` の入力の名前は、型に出てこないか、`s` の同じ位置の名前に写る。 -/
  inBind : ∀ i (h : k + i < f.ins.length) (h' : i < s.ins.length) v, f.ins[k + i].binder = some v →
    v ∉ fTyVars f ∨ ∃ x, s.ins[i].binder = some x ∧ τ v = .var x
  outBind : ∀ i (h : i < f.outs.length) (h' : i < s.outs.length) v, f.outs[i].binder = some v →
    v ∉ fTyVars f ∨ ∃ x, s.outs[i].binder = some x ∧ τ v = .var x
  inNd : ((f.ins.map (·.binder)).filterMap id).Nodup
  outNd : ((s.outs.map (·.binder)).filterMap id).Nodup
  /-- 出力の名前でない変数の写しは、`s` の出力の名前を使わない。 -/
  fresh : ∀ v ∈ fTyVars f, (f.outs.all fun a => a.binder != some v) = true →
    ∀ x ∈ (τ v).vars, (s.outs.all fun a => a.binder != some x) = true

theorem idxOf_some : ∀ {l : List (Option Nat)}, (l.filterMap id).Nodup → ∀ {i} (hi : i < l.length) {v},
    l[i] = some v → l.idxOf (some v) = i
  | [], _, _, hi, _, _ => by simp at hi
  | a :: l, hnd, i, hi, v, h => by
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h
      subst h; simp
    | succ k =>
      simp only [List.getElem_cons_succ] at h
      have hne : a ≠ some v := by
        rintro rfl
        simp only [List.filterMap_cons, id] at hnd
        have hm : v ∈ l.filterMap id :=
          List.mem_filterMap.2 ⟨l[k]'(by simpa using hi), List.getElem_mem _, by simp [h]⟩
        exact (List.nodup_cons.1 hnd).1 hm
      have hnd' : (l.filterMap id).Nodup := by
        cases a <;> simp only [List.filterMap_cons, id] at hnd
        · exact hnd
        · exact (List.nodup_cons.1 hnd).2
      have hb : (a == some v) = false := by simpa using hne
      simp [List.idxOf_cons, hb, idxOf_some hnd' (by simpa using hi) h]

/-- 名前の列 `bl` の位置に、値 `xs` を置いた写し（ほかは `d`）。 -/
def updB (d : Nat → Term) (bl : List (Option Nat)) (xs : List Term) : Nat → Term :=
  fun v => if some v ∈ bl then xs.getD (bl.idxOf (some v)) top else d v

theorem updB_at {d : Nat → Term} {bl : List (Option Nat)} {xs : List Term} (hnd : (bl.filterMap id).Nodup)
    {i} (hi : i < bl.length) (hi' : i < xs.length) {v} (h : bl[i] = some v) : updB d bl xs v = xs[i] := by
  have hm : some v ∈ bl := h ▸ List.getElem_mem hi
  simp [updB, hm, idxOf_some hnd hi h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

theorem updB_closed {d : Nat → Term} {bl : List (Option Nat)} {xs : List Term} (hd : ∀ v, closed (d v))
    (hxs : ∀ x ∈ xs, closed x) : ∀ v, closed (updB d bl xs v) := by
  intro v
  simp only [updB]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases hg : xs[bl.idxOf (some v)]? with
    | none => exact top_closed
    | some y => exact hxs y (List.mem_of_getElem? hg)
  · exact hd v

theorem mem_fTyVars_in {f : Sig} {i} (hi : i < f.ins.length) {v} (hv : v ∈ f.ins[i].ty.vars) :
    v ∈ fTyVars f :=
  List.mem_flatMap.2 ⟨_, List.mem_append_left _ (List.getElem_mem hi), hv⟩

theorem mem_fTyVars_out {f : Sig} {i} (hi : i < f.outs.length) {v} (hv : v ∈ f.outs[i].ty.vars) :
    v ∈ fTyVars f :=
  List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.getElem_mem hi), hv⟩

/-- `f` が証明なら、`f` の名前は `s` の値として証明になっている。 -/
theorem kap_sub {κ : Nat → Term}
    {σ0 : Nat → Term} (h : ∀ v, ((κ v).sub σ0).strip = (σ0 v).strip) (T : Term) :
    ((T.sub κ).sub σ0).strip = (T.sub σ0).strip := by
  rw [sub_sub]
  apply sub_strip_congr
  intro v _
  exact h v

theorem ValidWith.mono {env : Env} {P : Prolog.Program} {p : Sig} {σ : Nat → Term} {xs : List Term}
    {E1 E2 : Prop} (h : ValidWith env P p σ xs E1) (hE : E2 → E1) : ValidWith env P p σ xs E2 :=
  fun a b c d e f g => h a b c d e f (hE g)

theorem PredOK1.congr {env : Env} {P : Prolog.Program} {t : Term} {b : Nat} {pt : PredTy}
    {σ1 σ2 : Nat → Term} (h : PredOK1 env P t b pt σ1)
    (hag : ∀ v ∈ predOuter pt, (σ1 v).strip = (σ2 v).strip) : PredOK1 env P t b pt σ2 :=
  fun σ' hag' hb xs => h σ' (fun v hv => (hag' v hv).trans (hag v hv).symm) hb xs

/-- 何も仮定しない証明は、証明。 -/
theorem PredOK1.toOK {env : Env} {P : Prolog.Program} {t : Term} {b : Nat} {pt : PredTy}
    {σ : Nat → Term} (h : PredOK1 env P t b pt σ) : PredOK env P t b pt σ :=
  fun σ' hag hb xs => fun a b c d e f _ => h σ' hag hb xs a b c d e f trivial

/-- 一階の述語の型なら、証明は何も仮定しない証明。 -/
theorem PredOK.toOK1 {env : Env} {P : Prolog.Program} {t : Term} {b : Nat} {pt : PredTy}
    {σ : Nat → Term} (hfo : FOPred pt) (h : PredOK env P t b pt σ) : PredOK1 env P t b pt σ :=
  fun σ' hag hb xs => fun a b' c d e f _ => h σ' hag hb xs a b' c d e f (by
    intro i hi _ pt' _ hp
    simp only [predSig, List.getElem_map] at hp
    have := hfo _ (List.getElem_mem (by simpa [predSig] using hi))
    rw [this] at hp; cases hp)

theorem PredsOK.toOK1 {env : Env} {P : Prolog.Program} {p : Sig} {σ : Nat → Term} {xs : List Term}
    (h : PredsOK env P p σ xs) : PredsOK1 env P p σ xs :=
  fun i hi hi' pt b hpt hfo hb => (h i hi hi' pt b hpt hb).toOK1 hfo

theorem outer_of_vars {pt : PredTy} (hl : pt.locals = []) {c : Option Term × Term}
    (hc : c ∈ pt.ins ++ pt.outs) {v : Nat} (hv : v ∈ c.2.vars) : v ∈ predOuter pt := by
  simp only [predOuter, hl, List.filterMap_nil, List.mem_filter, List.mem_flatMap]
  exact ⟨⟨c, hc, by simp [hv]⟩, by simp⟩

theorem outer_vars {pt : PredTy} {v : Nat} (hv : v ∈ predOuter pt) :
    ∃ c ∈ pt.ins ++ pt.outs, v ∈ c.1.toList.flatMap Term.vars ∨ v ∈ c.2.vars := by
  simp only [predOuter, List.mem_filter, List.mem_flatMap] at hv
  obtain ⟨⟨c, hc, hv⟩, _⟩ := hv
  exact ⟨c, hc, by simpa [List.mem_append] using hv⟩

/-- 一階で局所の変数も名前もない述語の型どうしは、写した型が同じなら、何も仮定しない証明が移る。 -/
theorem predOK1_transport {env : Env} {P : Prolog.Program} {t : Term} {ps pf : PredTy} {bs bf : Nat}
    {σs σf : Nat → Term} (hfs : FOPred ps) (hff : FOPred pf) (hls : ps.locals = []) (hlf : pf.locals = [])
    (hbs : ∀ c ∈ ps.ins ++ ps.outs, c.1 = none) (hbf : ∀ c ∈ pf.ins ++ pf.outs, c.1 = none)
    (hbo : bs ∉ predOuter ps) (hil : pf.ins.length = ps.ins.length) (hol : pf.outs.length = ps.outs.length)
    (hti : ∀ j (h : j < pf.ins.length) (h' : j < ps.ins.length),
      ((pf.ins[j].2).sub σf).strip = ((ps.ins[j].2).sub σs).strip)
    (hto : ∀ j (h : j < pf.outs.length) (h' : j < ps.outs.length),
      ((pf.outs[j].2).sub σf).strip = ((ps.outs[j].2).sub σs).strip)
    (hσs : ∀ v, closed (σs v)) (h : PredOK1 env P t bs ps σs) : PredOK1 env P t bf pf σf := by
  intro σf' hag hb xs
  let σs' : Nat → Term := fun v => if v = bs then σf' bf else σs v
  have hs := h σs' (fun v hv => by
      simp only [σs']; rw [if_neg (fun e : v = bs => hbo (e ▸ hv))]) (by simp only [σs', if_pos rfl]; exact hb) xs
  -- 写した型は同じ
  have eqT : ∀ (cs cf : Option Term × Term), cs ∈ ps.ins ++ ps.outs → cf ∈ pf.ins ++ pf.outs →
      (cf.2.sub σf).strip = (cs.2.sub σs).strip → (cf.2.sub σf').strip = (cs.2.sub σs').strip := by
    intro cs cf hcs hcf he
    have e1 : cs.2.sub σs' = cs.2.sub σs := sub_congr _ fun v hv => by
      simp only [σs']; rw [if_neg (fun e : v = bs => hbo (e ▸ outer_of_vars hls hcs hv))]
    rw [e1, ← he]
    exact sub_strip_congr _ fun v hv => hag v (outer_of_vars hlf hcf hv)
  have hbnone : ∀ (pt : PredTy) (b : Nat), (∀ c ∈ pt.ins ++ pt.outs, c.1 = none) →
      (∀ a ∈ (predSig b pt).ins ++ (predSig b pt).outs, a.binder = none) := by
    intro pt b hn a ha
    simp only [predSig, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · simp [hn c (List.mem_append_left _ hc)]
    · simp [hn c (List.mem_append_right _ hc)]
  intro hσc hxc hlen hbi hmi hmimpl _
  have hlen' : xs.length = (predSig bs ps).ins.length := by simpa [predSig, hil] using hlen
  obtain ⟨ys, σ1, hyl, _, hag1, _, hmo, hder⟩ := hs
    (fun v => by
      simp only [σs']; split
      · exact hσc bf
      · exact hσs v) hxc hlen'
    (fun i hi _ b' hb' => by
      rw [hbnone ps bs hbs _ (List.mem_append_left _ (List.getElem_mem hi))] at hb'; cases hb')
    (fun i hi hi' => by
      have hi2 : i < pf.ins.length := by simpa [predSig, hil] using hi
      have hi1 : i < ps.ins.length := by simpa [predSig] using hi
      have hm := hmi i (by simpa [predSig] using hi2) hi'
      simp only [predSig, List.getElem_map] at hm ⊢
      rw [semTy_eq (hfs _ (List.getElem_mem hi1))]
      rw [semTy_eq (hff _ (List.getElem_mem hi2))] at hm
      exact hm.of_stripT (eqT _ _ (List.mem_append_left _ (List.getElem_mem hi1))
        (List.mem_append_left _ (List.getElem_mem hi2)) (hti i hi2 hi1)))
    (fun i hi _ => by
      have : i = 0 := by simpa [predSig] using hi
      subst this
      simp only [predSig, List.getElem_cons_zero]
      exact .top (by simp [top, Term.sub, shape]) (by simp only [σs', if_pos rfl]; exact hσc bf))
    trivial
  have hout1 : ∀ v, σ1 v = σs' v := fun v => hag1 v (by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    intro a ha
    rw [hbnone ps bs hbs a (List.mem_append_right _ ha)]; simp)
  refine ⟨ys, σf', by simpa [predSig, hol] using hyl, hσc, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i hi _ b' hb'
    rw [hbnone pf bf hbf _ (List.mem_append_right _ (List.getElem_mem hi))] at hb'; cases hb'
  · intro j hj hj'
    have hj2 : j < pf.outs.length := by simpa [predSig] using hj
    have hj1 : j < ps.outs.length := by omega
    have hm := hmo j (by simpa [predSig] using hj1) (by omega)
    simp only [predSig, List.getElem_map] at hm ⊢
    rw [sub_congr _ fun v _ => hout1 v] at hm
    exact hm.of_stripT (eqT _ _ (List.mem_append_right _ (List.getElem_mem hj1))
      (List.mem_append_right _ (List.getElem_mem hj2)) (hto j hj2 hj1)).symm
  · have e : σs' bs = σf' bf := by simp only [σs', if_pos rfl]
    simpa [predSig, e] using hder

theorem PredOK.congr {env : Env} {P : Prolog.Program} {t : Term} {b : Nat} {pt : PredTy}
    {σ1 σ2 : Nat → Term} (h : PredOK env P t b pt σ1)
    (hag : ∀ v ∈ predOuter pt, (σ1 v).strip = (σ2 v).strip) : PredOK env P t b pt σ2 :=
  fun σ' hag' hb xs => h σ' (fun v hv => (hag' v hv).trans (hag v hv).symm) hb xs

theorem simulates_valid {env : Env} {P : Prolog.Program} {f s : Sig} {τ κ : Nat → Term} {cv : List Term}
    (hwf : WF env) (hs : Simulates env f s τ κ cv.length) {b : Nat} (σ' : Nat → Term)
    (hf : ∀ σf xsf, (∀ v, some v ∉ f.ins.map (·.binder) → σf v = (τ v).sub σ') →
      ValidWith env P f σf xsf (PredsOK env P f σf xsf))
    (hname : s.name = "call") (himpl : s.impl = [b]) (xs : List Term)
    (hcv : ∀ i (h : i < cv.length) (h' : i < f.ins.length),
      Mem env cv[i] ((semTy f.ins[i]).sub (fun v => (τ v).sub σ')))
    -- 先に渡した述語は、写した型の値として証明
    (hcp : ∀ i (h : i < cv.length) (h' : i < f.ins.length) pt b', predTy? f.ins[i].ty = some pt →
      f.ins[i].binder = some b' → PredOK env P cv[i] b' pt (fun v => (τ v).sub σ'))
    (hκ : ∀ v, ((κ v).sub σ').strip = (σ' v).strip)
    (hit : ImplTyped env f)
    -- 実行: 名前で渡す（`f[cv..]`。暗黙の引数は中継ぎの節で補う）か、受け取った述語をそのまま渡す
    (hw : ((σ' b).strip = (Term.node none (.sym f.name) cv).strip ∧ (f.impl = [] ∨ Wrapper P f)) ∨
      (f.name = "call" ∧ cv = [] ∧ ∃ b', f.impl = [b'] ∧ some b' ∉ f.ins.map (·.binder) ∧ τ b' = .var b)) :
    ValidWith env P s σ' xs (PredsOK1 env P s σ' xs) := by
  intro hσc hxc hlen hbi hmi _ hE
  let k := cv.length
  let xsf := cv ++ xs
  let bl := f.ins.map (·.binder)
  let σf := updB (fun v => (τ v).sub σ') bl xsf
  have hlf : xsf.length = f.ins.length := by simp [xsf, hlen, hs.inLen]
  have hcvc : ∀ x ∈ cv, closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hcv i hi (by rw [hs.inLen]; omega)).closed
  have hxfc : ∀ x ∈ xsf, closed x := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hcvc x h
    · exact hxc x h
  have hσfc : ∀ v, closed (σf v) := updB_closed (fun v => closed_sub hσc _) hxfc
  have hat : ∀ i (hi : i < f.ins.length) v, f.ins[i].binder = some v → σf v = xsf[i]'(by omega) := by
    intro i hi v hv
    exact updB_at hs.inNd (by simpa [bl] using hi) (by omega) (by simpa [bl] using hv)
  have hxr : ∀ i (hi : k + i < xsf.length) (hi' : i < xs.length), xsf[k + i] = xs[i] := by
    intro i hi hi'
    simp only [xsf, k]
    rw [List.getElem_append_right (by omega)]
    simp
  -- 型に出てくる変数では、σf は τ を σ' で閉じたもの
  have hF3 : ∀ v ∈ fTyVars f, (σf v).strip = ((τ v).sub σ').strip := by
    intro v hv
    by_cases hm : some v ∈ bl
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
      simp only [bl, List.length_map, List.getElem_map] at hi he
      rw [hat i hi v he]
      by_cases hik : i < k
      · exact absurd hv (hs.capBind i hik hi v he)
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hik)
      have hi's : i' < s.ins.length := by have := hs.inLen; omega
      rw [hxr i' (by omega) (by omega)]
      rcases hs.inBind i' hi hi's v he with hn | ⟨x, hx, hτ⟩
      · exact absurd hv hn
      · rw [hτ]; simp only [Term.sub]
        exact (hbi i' hi's (by omega) x hx).symm
    · simp [σf, updB, hm]
  have hmemf : ∀ i (hi : i < f.ins.length) (hi' : i < xsf.length),
      Mem env xsf[i] ((semTy f.ins[i]).sub σf) := by
      intro i hi hi'
      by_cases hik : i < k
      · have : xsf[i] = cv[i] := by simp only [xsf]; rw [List.getElem_append_left hik]
        rw [this]
        exact (hcv i hik hi).of_stripT
          (sub_strip_congr _ fun v hv => (hF3 v (mem_fTyVars_in hi (semTy_vars _ v hv))).symm)
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hik)
      have hi's : i' < s.ins.length := by have := hs.inLen; omega
      have hm := hmi i' hi's (by omega)
      rw [hxr i' hi' (by omega)]
      cases hpf : predTy? f.ins[k + i'].ty with
      | some pf =>
        -- 述語の型の入力: 値の条件は top
        obtain ⟨ps, u, hps, _⟩ := hs.inPred i' hi hi's pf hpf
        simp only [semTy, hpf, hps, Option.isSome_some, ite_true] at hm ⊢
        rw [sub_closed _ top_closed] at hm ⊢
        exact hm
      | none =>
      obtain ⟨hsn, hsub⟩ := hs.inTy i' hi hi's hpf
      rw [semTy_eq hpf]
      rw [semTy_eq hsn] at hm
      have m1 := hm.of_stripT (kap_sub hκ _).symm
      have m2 := subD_sound env (by simpa using subD_subst hwf σ' hsub) m1
      refine m2.of_stripT ?_
      rw [sub_sub]
      exact sub_strip_congr _ fun v hv => (hF3 v (mem_fTyVars_in hi hv)).symm
  have hvf := hf σf xsf (fun v hv => by simp [σf, updB, bl, hv]) hσfc hxfc hlf
    (fun i hi hi' v hv => by rw [hat i hi v hv])
    hmemf (hit σf xsf hσfc hlf hmemf) (by
      intro i hi hi' pt b' hpt hb'
      by_cases hik : i < k
      rotate_left
      · -- 述語の型の入力: 渡された述語（何も仮定しない証明）を、`f` の型に移す
        obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hik)
        have hi's : i' < s.ins.length := by have := hs.inLen; omega
        obtain ⟨ps, u, hps, hu, hbo, hfs0, hfs, hlf, hls, hbf, hbs, hil, hol, hti, hto⟩ :=
          hs.inPred i' hi hi's pt hpt
        have h1 := hE i' hi's (by omega) ps u hps hfs hu
        rw [hxr i' hi' (by omega)]
        refine PredOK1.toOK (predOK1_transport hfs hfs0 hls hlf hbs hbf hbo hil hol ?_ ?_ hσc h1)
        all_goals
          intro j hj hj'
          rw [← kap_sub hκ, ← strip_eq_sub σ' (by first | exact hti j hj hj' | exact hto j hj hj'), sub_sub]
          refine sub_strip_congr _ fun v hv => hF3 v (mem_fTyVars_in hi ?_)
          exact (predTy_vars hpt _ (by simp) ).1 v hv
      have : xsf[i] = cv[i] := by simp only [xsf]; rw [List.getElem_append_left hik]
      rw [this]
      refine (hcp i hik hi pt b' hpt hb').congr fun v hv => ?_
      have hm : some v ∉ bl := hs.capPred i hik hi pt hpt v hv
      simp [σf, updB, hm])
  obtain ⟨ys, σf'', hyl, hcl, hag, hbo, hmo, hder⟩ := hvf
  let ol := s.outs.map (·.binder)
  let σ'' := updB σ' ol ys
  have hyc : ∀ y ∈ ys, closed y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact (hmo j (by omega) hj).closed
  have hat' : ∀ j (hj : j < s.outs.length) x, s.outs[j].binder = some x →
      σ'' x = ys[j]'(by rw [hyl, hs.outLen]; exact hj) := by
    intro j hj x hx
    exact updB_at hs.outNd (by simpa [ol] using hj) _ (by simpa [ol] using hx)
  have hnot : ∀ x, (s.outs.all fun a => a.binder != some x) = true → σ'' x = σ' x := by
    intro x hx
    have : some x ∉ ol := by
      intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
      have := List.all_eq_true.1 hx a ha
      simp [he] at this
    simp [σ'', updB, this]
  refine ⟨ys, σ'', by rw [hyl, hs.outLen], updB_closed hσc hyc, hnot, ?_, ?_, ?_⟩
  · intro j hj hj' x hx
    rw [hat' j hj x hx]
  · intro j hj hj'
    have hκ'' : ∀ v, ((κ v).sub σ'').strip = (σ'' v).strip := by
      intro v
      rcases hs.kap v with he | ⟨hno, hvs⟩
      · rw [he]; simp [Term.sub]
      · rw [hnot v hno, ← hκ v]
        exact sub_strip_congr _ fun u hu => by rw [hnot u (hvs u hu)]
    refine (subD_sound env (by simpa using subD_subst hwf σ'' (hs.outTy j (by omega) hj))
      ((hmo j (by omega) hj').of_stripT ?_)).of_stripT (kap_sub hκ'' _)
    rw [sub_sub]
    apply sub_strip_congr
    intro v hv
    have hvT := mem_fTyVars_out (by omega : j < f.outs.length) hv
    by_cases ho : (f.outs.all fun a => a.binder != some v) = true
    · rw [hag v ho, hF3 v hvT]
      exact (sub_strip_congr _ fun x hx => by rw [hnot x (hs.fresh v hvT ho x hx)]).symm
    · rw [Bool.not_eq_true, List.all_eq_false] at ho
      obtain ⟨a, ha, hav⟩ := ho
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have hbk : f.outs[k].binder = some v := by simpa using hav
      have hks : k < s.outs.length := by rw [← hs.outLen]; exact hk
      rcases hs.outBind k hk hks v hbk with hn | ⟨x, hx, hτ⟩
      · exact absurd hvT hn
      · rw [hbo k hk (by rw [hyl]; exact hk) v hbk, hτ]
        simp only [Term.sub]
        rw [hat' k hks x hx]
  · rcases hw with ⟨hb, hw⟩ | ⟨hfn, hcv0, b', hfi, hbn, hτb⟩
    rotate_left
    · -- 受け取った述語: call[σf b', xs, ys] は call[σ' b, xs, ys]
      have hσb : σf b' = σ' b := by
        simp only [σf, updB, bl]
        rw [if_neg hbn, hτb]; simp [Term.sub]
      rw [hfi, hfn] at hder
      refine hder.of_strip ?_
      rw [hname, himpl]
      simp [Term.strip, hσb, xsf, hcv0]
    have hd2 : Derivable P (.node none (.sym f.name) (xsf ++ ys)) := by
      rcases hw with hi | hw
      · rw [hi] at hder; simpa using hder
      · refine wrapper_derivable (vs := f.impl.map σf) hw (by simp) (by rw [List.length_append, hlf, hyl])
          (fun x hx => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
            exact hσfc v)
          (fun x hx => by
            rcases List.mem_append.1 hx with h | h
            · exact hxfc x h
            · exact hyc x h) ?_
        simpa [List.append_assoc] using hder
    have h2 := Derivable.call (sp := none) (sp' := none) (as := cv) (more := xs ++ ys)
      (by simpa [xsf] using hd2)
    refine h2.of_strip ?_
    rw [hname, himpl]
    simp only [Term.strip, List.map_cons, List.map_append, List.map_nil, List.cons_append, List.nil_append]
    rw [hb]
    simp [Term.strip]

theorem implTyped_predSig {env : Env} {b : Nat} {pt : PredTy} : ImplTyped env (predSig b pt) := by
  intro σ _ hσ _ _ i hi _
  simp only [predSig, List.length_singleton] at hi
  have : i = 0 := by omega
  subst this
  simp only [predSig, List.getElem_cons_zero]
  exact .top (by simp [top, Term.sub, shape]) (hσ b)

/-- `κ` が決める外の変数は、外の変数を `ρ`、拡張の変数（述語の型に出てこない変数）を `η` で写すと、
`ρ` と同じ値になる。 -/
def KapOK (b : Nat) (pt : PredTy) (κ ρ η : Nat → Term) : Prop :=
  ∀ v, κ v ≠ .var v → v ∈ predOuter pt ∧ (∀ u ∈ (κ v).vars, u ∈ predOuter pt ∨ u ∉ predVars b pt) ∧
    ((κ v).sub (extS pt ρ η)).strip = (ρ v).strip

theorem extS_sub {pt : PredTy} {ρ η : Nat → Term} (θ : Nat → Term) :
    extS pt (fun v => (ρ v).sub θ) (fun u => (η u).sub θ) = fun u => (extS pt ρ η u).sub θ := by
  funext u; simp only [extS]; split <;> rfl

theorem KapOK.sub {b : Nat} {pt : PredTy} {κ ρ η : Nat → Term} (h : KapOK b pt κ ρ η) (θ : Nat → Term) :
    KapOK b pt κ (fun v => (ρ v).sub θ) (fun u => (η u).sub θ) := by
  intro v hv
  obtain ⟨h1, h2, h3⟩ := h v hv
  refine ⟨h1, h2, ?_⟩
  rw [extS_sub, ← sub_sub]
  exact strip_eq_sub θ h3

/-- 述語 `p` の意味が見る変数。 -/
def sigVarsOf (p : Sig) : List Nat :=
  p.impl ++ p.implTypes.flatMap Term.vars ++ (p.ins ++ p.outs).flatMap (fun a => a.binder.toList ++ a.ty.vars)

theorem ValidWith.congr {env : Env} {P : Prolog.Program} {p : Sig} {σ1 σ2 : Nat → Term} {xs : List Term}
    {E1 E2 : Prop} (hag : ∀ v ∈ sigVarsOf p, σ1 v = σ2 v) (hc : (∀ v, closed (σ2 v)) → ∀ v, closed (σ1 v))
    (hE : E2 → E1) (h : ValidWith env P p σ1 xs E1) : ValidWith env P p σ2 xs E2 := by
  intro hσc hxc hlen hbi hmi hmimpl hE2
  have mArg : ∀ a ∈ p.ins ++ p.outs, ∀ v, (a.binder = some v ∨ v ∈ a.ty.vars) → v ∈ sigVarsOf p := by
    intro a ha v hv
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
    rcases hv with hv | hv
    · exact List.mem_append_left _ (by simp [hv])
    · exact List.mem_append_right _ hv
  have mIn : ∀ i (h : i < p.ins.length) v, (p.ins[i].binder = some v ∨ v ∈ p.ins[i].ty.vars) →
      v ∈ sigVarsOf p := fun i h v hv => mArg _ (List.mem_append_left _ (List.getElem_mem h)) v hv
  have mOut : ∀ i (h : i < p.outs.length) v, (p.outs[i].binder = some v ∨ v ∈ p.outs[i].ty.vars) →
      v ∈ sigVarsOf p := fun i h v hv => mArg _ (List.mem_append_right _ (List.getElem_mem h)) v hv
  have mImpl : ∀ v ∈ p.impl, v ∈ sigVarsOf p :=
    fun v hv => List.mem_append_left _ (List.mem_append_left _ hv)
  have mImplT : ∀ i (h : i < p.implTypes.length), ∀ v ∈ p.implTypes[i].vars, v ∈ sigVarsOf p :=
    fun i h v hv => List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.getElem_mem h, hv⟩))
  obtain ⟨ys, σ'', hyl, hcl, hag'', hbo, hmo, hder⟩ := h (hc hσc) hxc hlen
    (fun i hi hi' b hb => by rw [hag b (mIn i hi b (.inl hb))]; exact hbi i hi hi' b hb)
    (fun i hi hi' => by
      rw [sub_congr _ fun v hv => hag v (mIn i hi v (.inr (semTy_vars _ v hv)))]
      exact hmi i hi hi')
    (fun i hi hi' => by
      rw [hag _ (mImpl _ (List.getElem_mem hi)), sub_congr _ fun v hv => hag v (mImplT i hi' v hv)]
      exact hmimpl i hi hi')
    (hE hE2)
  refine ⟨ys, fun v => if v ∈ sigVarsOf p then σ'' v else σ2 v, hyl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only; split
    · exact hcl v
    · exact hσc v
  · intro v hv
    dsimp only; split
    · rename_i hm; rw [hag'' v hv, hag v hm]
    · rfl
  · intro i hi hi' b hb
    simp only [if_pos (mOut i hi b (.inl hb))]
    exact hbo i hi hi' b hb
  · intro i hi hi'
    rw [sub_congr _ fun v hv => if_pos (mOut i hi v (.inr hv))]
    exact hmo i hi hi'
  · have : p.impl.map σ2 = p.impl.map σ1 := List.map_congr_left fun v hv => (hag v (mImpl v hv)).symm
    rw [this]; exact hder

theorem predOuter_sub {pt : PredTy} {v : Nat} (h : v ∈ predOuter pt) : v ∈ ptVars pt := by
  simp only [predOuter, List.mem_filter] at h
  simp only [ptVars, List.mem_eraseDups]
  exact h.1

theorem predVars_sig {b : Nat} {pt : PredTy} : ∀ v ∈ sigVarsOf (predSig b pt), v ∈ predVars b pt := by
  intro v hv
  simp only [sigVarsOf, predSig, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.flatMap_cons, List.flatMap_nil, top, Term.vars, List.mem_flatMap, List.mem_map,
    List.append_nil] at hv
  simp only [predVars, ptVars, List.mem_cons, List.mem_eraseDups, List.mem_flatMap, List.mem_append]
  rcases hv with (hv | hv) | ⟨_, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩, hv⟩
  · exact .inl hv
  · simp at hv
  all_goals
    obtain ⟨o, T⟩ := e
    right
    refine ⟨(o, T), by simp [he], ?_⟩
    rcases hv with hv | hv
    · left
      cases o with
      | none => simp at hv
      | some w =>
        cases w with
        | var x => simp at hv; subst hv; simp [Term.vars]
        | node _ _ _ => simp at hv
    · exact .inr hv

/-- 外の変数で `σ'` と `σ` が合うなら、拡張の変数を `η` で決めた写し `σe` で示せば足りる。 -/
theorem valid_ext {env : Env} {P : Prolog.Program} {b : Nat} {pt : PredTy} {κ σ η σ' : Nat → Term}
    {xs : List Term} (hηc : ∀ u, closed (η u)) (hκ : KapOK b pt κ σ η)
    (hag : ∀ v ∈ predOuter pt, (σ' v).strip = (σ v).strip)
    (h : ∀ σe : Nat → Term, (∀ v ∈ predVars b pt, σe v = σ' v) →
      (∀ u, u ∈ predOuter pt ∨ u ∉ predVars b pt → (σe u).strip = (extS pt σ η u).strip) →
      (∀ v, ((κ v).sub σe).strip = (σe v).strip) →
      ValidWith env P (predSig b pt) σe xs (PredsOK1 env P (predSig b pt) σe xs)) :
    ValidWith env P (predSig b pt) σ' xs (PredsOK1 env P (predSig b pt) σ' xs) := by
  let σe : Nat → Term := fun u => if u ∈ predVars b pt then σ' u else η u
  have h1 : ∀ v ∈ predVars b pt, σe v = σ' v := fun v hv => if_pos hv
  have h2 : ∀ u, u ∈ predOuter pt ∨ u ∉ predVars b pt → (σe u).strip = (extS pt σ η u).strip := by
    intro u hu
    rcases hu with hu | hu
    · rw [h1 u (List.mem_cons_of_mem _ (predOuter_sub hu))]
      simp only [extS, if_pos hu]
      exact hag u hu
    · have hno : u ∉ predOuter pt := fun hm => hu (List.mem_cons_of_mem _ (predOuter_sub hm))
      simp only [σe, extS, if_neg hu, if_neg hno]
  refine ValidWith.congr (σ1 := σe) (fun v hv => h1 v (predVars_sig v hv)) (fun hc u => ?_) ?_ (h σe h1 h2 ?_)
  rotate_left
  · -- 受け取る述語の型の変数は、述語の型に出てくる
    intro hp i hi hi' pt' b' hpt hfo hb'
    refine (hp i hi hi' pt' b' hpt hfo hb').congr fun v hv => ?_
    obtain ⟨c, hc, hvc⟩ := outer_vars hv
    obtain ⟨e1, e2⟩ := predTy_vars hpt c hc
    have hT : v ∈ (predSig b pt).ins[i].ty.vars := by
      rcases hvc with h | h
      · exact e2 v h
      · exact e1 v h
    have hi2 : i < pt.ins.length := by simpa [predSig] using hi
    simp only [predSig, List.getElem_map] at hT
    have : v ∈ predVars b pt := List.mem_cons_of_mem _ (by
      simp only [ptVars, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨pt.ins[i], List.mem_append_left _ (List.getElem_mem hi2), List.mem_append_right _ hT⟩)
    rw [h1 v this]
  · intro v
    by_cases hv : κ v = .var v
    · rw [hv]; simp [Term.sub]
    obtain ⟨ho, hvars, he⟩ := hκ v hv
    rw [h2 v (.inl ho)]
    simp only [extS, if_pos ho]
    rw [← he]
    exact sub_strip_congr _ fun u hu => h2 u (hvars u hu)
  · simp only [σe]; split
    · exact hc u
    · exact hηc u

/-- 名前で渡す述語は、述語の型の値として証明である。 -/
theorem predOK_of_simulates {env : Env} {P : Prolog.Program} {f : Sig} {b : Nat} {pt : PredTy}
    {τ κ : Nat → Term} {cv : List Term} (hwf : WF env) (hs : Simulates env f (predSig b pt) τ κ cv.length)
    (hf : ∀ σ xs, ValidWith env P f σ xs (PredsOK env P f σ xs))
    {t : Term} (ht : t.strip = (Term.node none (.sym f.name) cv).strip) (σ η : Nat → Term)
    (hηc : ∀ u, closed (η u)) (hκ : KapOK b pt κ σ η)
    (hcv : ∀ i (h : i < cv.length) (h' : i < f.ins.length),
      (∀ v ∈ (semTy f.ins[i]).vars, ∀ u ∈ (τ v).vars, u ∈ predOuter pt ∨ u ∉ predVars b pt) ∧
      Mem env cv[i] ((semTy f.ins[i]).sub (fun v => (τ v).sub (extS pt σ η))))
    (hcp : ∀ i (h : i < cv.length) (h' : i < f.ins.length) pt' b', predTy? f.ins[i].ty = some pt' →
      f.ins[i].binder = some b' →
        (∀ v ∈ predOuter pt', ∀ u ∈ (τ v).vars, u ∈ predOuter pt ∨ u ∉ predVars b pt) ∧
        PredOK env P cv[i] b' pt' (fun v => (τ v).sub (extS pt σ η)))
    (hit : ImplTyped env f) (hw : f.impl = [] ∨ Wrapper P f) :
    PredOK env P t b pt σ :=
  fun σ' hag hb xs => valid_ext hηc hκ hag fun σe h1 h2 hk =>
    simulates_valid hwf hs σe (fun σf xf _ => hf σf xf) rfl rfl xs
      (fun i h h' => (hcv i h h').2.of_stripT (sub_strip_congr _ fun v hv =>
        sub_strip_congr _ fun u hu => (h2 u ((hcv i h h').1 v hv u hu)).symm))
      (fun i h h' pt' b' hp hb' => (hcp i h h' pt' b' hp hb').2.congr fun v hv =>
        sub_strip_congr _ fun u hu => (h2 u ((hcp i h h' pt' b' hp hb').1 v hv u hu)).symm)
      hk hit (.inl ⟨by rw [h1 b (List.mem_cons_self ..)]; exact hb.trans ht, hw⟩)

/-- 述語の型 `(b, pt)` の値として渡す項 `t`（`ρ` は型の変数の、呼ぶ所の項）: 前に確かめた述語の名前
（`Simulates`。先に渡す入力は、値なら文脈 `Γ` で型に入り、述語なら同じ形でまた渡すもの）か、
頭で受け取った述語（`pars` のどれか。型は `Simulates` で重ねる。受け取った述語の型の外の変数は、
`τ` で `pt` の外の変数の項に写し、それを `ρ` で写すと頭と同じ）。 -/
inductive PassA (env : Env) (P : Prolog.Program) (others : List Sig) (pars : List (Nat × PredTy))
    (ρh : Nat → Term) (Γ : List (Nat × Term)) : Term → Nat → PredTy → (Nat → Term) → Prop
  | named {t b pt ρ} (f : Sig) (τ κ η : Nat → Term) (cs : List Term) :
      f ∈ others → Simulates env f (predSig b pt) τ κ cs.length → ImplTyped env f →
      (f.impl = [] ∨ Wrapper P f) → KapOK b pt κ ρ η →
      t.strip = (Term.node none (.sym f.name) cs).strip →
      (∀ j (h : j < cs.length) (h' : j < f.ins.length), predTy? f.ins[j].ty = none →
        (∀ v ∈ f.ins[j].ty.vars, ∀ u ∈ (τ v).vars, u ∈ predOuter pt ∨ u ∉ predVars b pt) ∧
        HasD env Γ cs[j] ((f.ins[j].ty.sub τ).sub (extS pt ρ η))) →
      (∀ j (h : j < cs.length) (h' : j < f.ins.length) ptj bj, predTy? f.ins[j].ty = some ptj →
        f.ins[j].binder = some bj →
        ∀ v ∈ predOuter ptj, ∀ u ∈ (τ v).vars, u ∈ predOuter pt ∨ u ∉ predVars b pt) →
      (∀ j (h : j < cs.length) (h' : j < f.ins.length) ptj bj, predTy? f.ins[j].ty = some ptj →
        f.ins[j].binder = some bj →
        PassA env P others pars ρh Γ cs[j] bj ptj (fun v => (τ v).sub (extS pt ρ η))) →
      PassA env P others pars ρh Γ t b pt ρ
  | par {t b pt ρ} (b' : Nat) (pt' : PredTy) (τ κ η : Nat → Term) :
      (b', pt') ∈ pars → t.strip = (ρh b').strip →
      Simulates env (predSig b' pt') (predSig b pt) τ κ 0 → τ b' = .var b →
      some b' ∉ (predSig b' pt').ins.map (·.binder) →
      (∀ v ∈ predOuter pt', some v ∉ (predSig b' pt').ins.map (·.binder) ∧
        (∀ u ∈ (τ v).vars, u ∈ predOuter pt ∨ u ∉ predVars b pt) ∧
        ((τ v).sub (extS pt ρ η)).strip = (ρh v).strip) →
      KapOK b pt κ ρ η → PassA env P others pars ρh Γ t b pt ρ

/-- 呼ぶ述語の、述語の型の入力に渡すもの: 頭で受け取った述語をそのまま渡す（型も名前も同じ。
自分を呼ぶ時に起きる。型の局所でない変数は、頭と同じ）か、`PassA`。 -/
def PassG (env : Env) (P : Prolog.Program) (others : List Sig) (pars : List (Nat × PredTy)) (ρh : Nat → Term) (q : Sig)
    (ins : List Term) (ρ : Nat → Term) (Γ : List (Nat × Term)) : Prop :=
  ∀ i (h : i < q.ins.length) (h' : i < ins.length) pt b, predTy? q.ins[i].ty = some pt →
    q.ins[i].binder = some b →
    ((b, pt) ∈ pars ∧ ins[i].strip = (ρh b).strip ∧ ∀ v ∈ predOuter pt, (ρ v).strip = (ρh v).strip) ∨
    PassA env P others pars ρh Γ ins[i] b pt ρ

/-- 群の中で呼んでよい、かつ渡す述語が正しい。 -/
def CallsP (env : Env) (P : Prolog.Program) (G : List (Sig × (List Term → Nat))) (others : List Sig) (pars : List (Nat × PredTy))
    (μ : List Term → Nat) (headIns : List Term) (ρh : Nat → Term) (q : Sig) (ins : List Term)
    (ρ : Nat → Term) (Γ : List (Nat × Term)) : Prop :=
  CallsG G others pars μ headIns ρh q ins ρ ∧ PassG env P others pars ρh q ins ρ Γ

theorem mem_sigPars {p : Sig} {b : Nat} {pt : PredTy} (h : (b, pt) ∈ sigPars p) :
    ∃ i, ∃ (hi : i < p.ins.length), predTy? p.ins[i].ty = some pt ∧ p.ins[i].binder = some b := by
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨i, hi, ?_⟩
  revert e
  cases hb : p.ins[i].binder <;> cases hp : predTy? p.ins[i].ty <;> simp
  intro h1 h2; subst h1; subst h2; exact ⟨rfl, rfl⟩

theorem sigPars_mem {p : Sig} {i : Nat} (hi : i < p.ins.length) {b : Nat} {pt : PredTy}
    (hpt : predTy? p.ins[i].ty = some pt) (hb : p.ins[i].binder = some b) : (b, pt) ∈ sigPars p :=
  List.mem_filterMap.2 ⟨_, List.getElem_mem hi, by simp [hpt, hb]⟩

theorem ValidWith.of_extra {env : Env} {P : Prolog.Program} {p : Sig} {σ : Nat → Term} {xs : List Term}
    {E : Prop} (h : ValidWith env P p σ xs E) (he : E) : ValidWith env P p σ xs True :=
  fun a b c d e f _ => h a b c d e f he

theorem ValidWith.weaken {env : Env} {P : Prolog.Program} {p : Sig} {σ : Nat → Term} {xs : List Term}
    {E : Prop} (h : ValidWith env P p σ xs True) : ValidWith env P p σ xs E :=
  fun a b c d e f _ => h a b c d e f trivial

/-- 群の述語 `p`（大きさ `μ`）は、どの入力にも、文脈を満たして頭が合う節を持つ
（網羅性と、頭の型の付け方の検査が保証すること）。`V` は述語の型の、出力でない変数。 -/
def Covered (env : Env) (P : Prolog.Program) (G : List (Sig × (List Term → Nat)))
    (others : List Sig) (p : Sig) (μ : List Term → Nat) : Prop :=
  ∃ V : List Nat, (∀ v ∈ V, (p.outs.all fun a => a.binder != some v) = true) ∧
    (∀ v ∈ p.impl, v ∈ V) ∧
    (∀ a ∈ p.outs, ∀ v ∈ a.ty.vars, v ∈ V ∨ (p.outs.all fun a => a.binder != some v) = false) ∧
    (∀ e ∈ sigPars p, e.1 ∈ V ∧ ∀ v ∈ predOuter e.2, v ∈ V) ∧
    ∀ (σ : Nat → Term) (xs : List Term),
      (∀ v, closed (σ v)) → (∀ x ∈ xs, closed x) → xs.length = p.ins.length →
      (∀ i (h : i < p.ins.length) (h' : i < xs.length), binds σ p.ins[i] xs[i]) →
      (∀ i (h : i < p.ins.length) (h' : i < xs.length), Mem env xs[i] ((semTy p.ins[i]).sub σ)) →
      (∀ i (h : i < p.impl.length) (h' : i < p.implTypes.length),
        Mem env (σ p.impl[i]) (p.implTypes[i].sub σ)) →
      ∃ c ∈ P, ∃ D0 Γ0 ρ ins outs, ∃ θ : Nat → Term,
        ClauseD env (G.map (·.1) ++ others ++ parSigs p) (CallsP env P G others (sigPars p) μ ins ρ) p c D0 Γ0
          ρ ins outs ∧
        (∀ v, closed (θ v)) ∧ WFC D0 Γ0 ∧ Sat env θ Γ0 ∧ (∀ t ∈ ins, Det D0 t) ∧
        (ins.map (·.sub θ)).map Term.strip = xs.map Term.strip ∧
        (∀ v ∈ V, Det D0 (ρ v) ∧ ((ρ v).sub θ).strip = (σ v).strip)

/-- 群の健全性: 群の外の述語が証明で、群のどの述語も `Covered` なら、群の述語はすべて証明である。
大きさについての同時の帰納法。 -/
theorem valid_of_group {env : Env} (hwf : WF env) {P : Prolog.Program}
    (G : List (Sig × (List Term → Nat))) (others : List Sig) (hothers : ∀ q ∈ others, Valid env P q)
    (hμ : ∀ pm ∈ G, ∀ a b : List Term, a.map Term.strip = b.map Term.strip → pm.2 a = pm.2 b)
    (hcov : ∀ pm ∈ G, Covered env P G others pm.1 pm.2) :
    ∀ pm ∈ G, Valid env P pm.1 := by
  suffices h : ∀ n, ∀ pm ∈ G, ∀ σ xs, pm.2 xs = n → ValidAt env P pm.1 σ xs from
    fun pm hpm σ xs => h _ pm hpm σ xs rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro pm hpm σ xs hn hσc hxc hlen hbi hmi hmimpl hpreds
  obtain ⟨p, μ⟩ := pm
  simp only at hn hσc hxc hlen hbi hmi hmimpl hpreds ⊢
  obtain ⟨V, hV, himplV, houtV, hparV, cover⟩ := hcov _ hpm
  obtain ⟨c, hcP, D0, Γ0, ρ, ins, outs, θ, hc, hθ, hwfc, hsat, hdins, hstrip, hρ⟩ :=
    cover σ xs hσc hxc hlen hbi hmi hmimpl
  have hcall : ∀ q ins' ρ' Γ1 (θ1 : Nat → Term), q ∈ G.map (·.1) ++ others ++ parSigs p →
      CallsP env P G others (sigPars p) μ ins ρ q ins' ρ' Γ1 →
      (∀ v ∈ D0, θ1 v = θ v) → (∀ v, closed (θ1 v)) → Sat env θ1 Γ1 →
      ValidWith env P q (fun v => (ρ' v).sub θ1) (ins'.map (·.sub θ1)) True := by
    intro q ins' ρ' Γ1 θ1 _ ⟨hq, hpass⟩ hag hθ1 hsat1
    -- 頭と同じ項（の変数を θ1 で閉じたもの）は、σ と同じ値
    have hsame : ∀ v ∈ V, ∀ t : Term, t.strip = (ρ v).strip → (t.sub θ1).strip = (σ v).strip := by
      intro v hvV t ht
      rw [strip_eq_sub θ1 ht, (hρ v hvV).1 θ1 θ hag]
      exact (hρ v hvV).2
    -- 渡す項は、述語の型の値として証明
    have hpa : ∀ t b pt ρq, PassA env P others (sigPars p) ρ Γ1 t b pt ρq →
        PredOK env P (t.sub θ1) b pt (fun v => (ρq v).sub θ1) := by
      intro t b pt ρq h
      induction h with
      | @named t b pt ρq f τ κ η cs hfo hsim hit hw hκ hname hcs hcpo _ ih =>
        have hsim' : Simulates env f (predSig b pt) τ κ (cs.map (·.sub θ1)).length := by simpa using hsim
        refine predOK_of_simulates hwf hsim' (hothers f hfo) ?_ _ _ (fun u => closed_sub hθ1 _) (hκ.sub θ1) ?_ ?_
          hit hw
        · rw [strip_eq_sub θ1 hname]; simp [Term.sub, Term.strip]
        · intro j hj hj'
          simp only [List.length_map] at hj
          rw [List.getElem_map]
          cases hp : predTy? f.ins[j].ty with
          | none =>
            rw [semTy_eq hp]
            obtain ⟨hv, hh⟩ := hcs j hj hj' hp
            refine ⟨hv, ?_⟩
            have := hasD_sound hwf hθ1 hsat1 hh
            rw [extS_sub]
            simp only [sub_sub] at this ⊢
            exact this
          | some _ =>
            simp only [semTy, hp, Option.isSome_some, ite_true]
            refine ⟨by simp [top, Term.vars], ?_⟩
            rw [sub_closed _ top_closed]
            exact .top (by simp [top, shape]) (closed_sub hθ1 _)
        · intro j hj hj' pt' b' hp hb'
          simp only [List.length_map] at hj
          refine ⟨hcpo j hj hj' pt' b' hp hb', ?_⟩
          rw [List.getElem_map]
          have := ih j hj hj' pt' b' hp hb'
          rw [extS_sub]
          simp only [sub_sub] at this
          exact this
      | @par t b pt ρq b' pt' τ κ η hmem' hin' hsim hτb hbn hout' hκ =>
        obtain ⟨hbV', hoV'⟩ := hparV _ hmem'
        obtain ⟨k, hk, hptk, hbk⟩ := mem_sigPars hmem'
        have hok := hpreds k hk (by omega) pt' b' hptk hbk
        intro σ' hag' hb' zs
        refine valid_ext (fun u => closed_sub hθ1 _) (hκ.sub θ1) hag' fun σe h1 h2 hke => ?_
        refine simulates_valid (cv := []) hwf hsim σe ?_ rfl rfl zs (fun i h => by simp at h)
          (fun i h => by simp at h) hke implTyped_predSig (.inr ⟨rfl, rfl, b', rfl, hbn, hτb⟩)
        intro σf xf hσf
        refine (hok σf (fun v hv => ?_) ?_ xf).mono PredsOK.toOK1
        · obtain ⟨hvb, hvars, hvρ⟩ := hout' v hv
          rw [hσf v hvb]
          have e1 : ((τ v).sub σe).strip =
              ((τ v).sub (extS pt (fun u => (ρq u).sub θ1) (fun u => (η u).sub θ1))).strip :=
            sub_strip_congr _ fun u hu => h2 u (hvars u hu)
          rw [e1, extS_sub, ← sub_sub]
          exact hsame v (hoV' v hv) _ hvρ
        · rw [hσf b' hbn, hτb]
          simp only [Term.sub]
          rw [h1 b (List.mem_cons_self ..), hb', hsame b' hbV' _ hin']
          exact hbi k hk (by omega) b' hbk
    -- 渡す述語は、頭で受け取った証明
    have hpok : PredsOK env P q (fun v => (ρ' v).sub θ1) (ins'.map (·.sub θ1)) := by
      intro i hi hi' pt b hpt hb
      simp only [List.length_map] at hi'
      rcases hpass i hi hi' pt b hpt hb with ⟨hmem, hin, hout⟩ | hpa'
      · obtain ⟨hbV, hoV⟩ := hparV _ hmem
        obtain ⟨k, hk, hptk, hbk⟩ := mem_sigPars hmem
        have hok := hpreds k hk (by omega) pt b hptk hbk
        intro σ' hag' hb' zs
        refine hok σ' (fun v hv => ?_) ?_ zs
        · rw [hag' v hv]; exact hsame v (hoV v hv) _ (hout v hv)
        · rw [hb', List.getElem_map, hsame b hbV _ hin]
          exact hbi k hk (by omega) b hbk
      · rw [List.getElem_map]
        exact hpa _ _ _ _ hpa'
    rcases hq with hq | ⟨μq, hqG, hdec⟩ | ⟨b, pt, hbp, rfl, hagr⟩
    · exact (hothers q hq _ _).of_extra hpok
    · have e1 : ins.map (·.sub θ1) = ins.map (·.sub θ) :=
        List.map_congr_left fun t ht => hdins t ht θ1 θ hag
      have h1 := hdec θ1
      have h2 := hμ _ hpm _ _ hstrip
      rw [e1] at h1
      simp only at h2
      exact (ih (μq (ins'.map (·.sub θ1))) (by omega) (q, μq) hqG _ _ rfl).of_extra hpok
    · -- 引数の述語を呼ぶ: 渡された値が証明であること（PredsOK）を使う
      obtain ⟨hbV, hoV⟩ := hparV _ hbp
      obtain ⟨i, hi, hti, hbi'⟩ := mem_sigPars hbp
      have hok := hpreds i hi (by omega) pt b hti hbi'
      have hv : ∀ v ∈ b :: predOuter pt, v ∈ V → ((ρ' v).sub θ1).strip = (σ v).strip := by
        intro v hv hvV
        rw [strip_eq_sub θ1 (hagr v hv), (hρ v hvV).1 θ1 θ hag]
        exact (hρ v hvV).2
      refine (hok _ (fun v hv' => hv v (.tail _ hv') (hoV v hv')) ?_ _).of_extra hpok.toOK1
      rw [hv b (.head _) hbV]
      exact hbi i hi (by omega) b hbi'
  obtain ⟨θ', hθ'c, hag, hder, hmem⟩ := clause_sound hwf hc hcP hθ hwfc hsat hcall
  have hρθ' : ∀ v ∈ V, ((ρ v).sub θ').strip = (σ v).strip :=
    fun v hv => by rw [(hρ v hv).1 θ' θ hag]; exact (hρ v hv).2
  let σ'' : Nat → Term := fun v =>
    if (p.outs.all fun a => a.binder != some v) = true then σ v else (ρ v).sub θ'
  have hσ'' : ∀ a ∈ p.outs, ∀ v ∈ a.ty.vars, ((ρ v).sub θ').strip = (σ'' v).strip := by
    intro a ha v hv
    simp only [σ'']
    rcases houtV a ha v hv with hv | hv
    · rw [if_pos (hV v hv)]; exact hρθ' v hv
    · rw [if_neg (by simp [hv])]
  refine ⟨outs.map (·.sub θ'), σ'', by simp [hc.outLen], ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [σ'']
    split
    · exact hσc v
    · exact closed_sub hθ'c _
  · intro v hv; simp only [σ'', hv, if_true]
  · intro i h h' b hb
    simp only [σ'', all_false_of_binder h hb, List.getElem_map]
    simpa using strip_eq_sub θ' (hc.outBinds i h (by simpa using h') b hb)
  · intro i h h'
    simp only [List.getElem_map]
    refine (hmem i (by simpa using h') h).of_stripT ?_
    rw [sub_sub]
    exact sub_strip_congr _ fun v hv => hσ'' _ (List.getElem_mem _) v hv
  · refine hder.of_strip ?_
    have hhead := hc.head
    have h1 : ((p.impl.map ρ).map (·.sub θ')).map Term.strip = (p.impl.map σ).map Term.strip := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro v hv
      exact hρθ' v (himplV v hv)
    have h2 : (ins.map (·.sub θ')).map Term.strip = xs.map Term.strip := by
      rw [← hstrip, List.map_congr_left fun t ht => hdins t ht θ' θ hag]
    rw [strip_eq_sub θ' hhead]
    simp only [Term.sub, Term.strip, List.map_append]
    rw [h1, h2]


/-- 述語の健全性（自分だけの群）: 呼ぶほかの述語が証明で、どの入力にも、文脈を満たして頭が合う節があれば
（網羅性と、頭の型の付け方の検査が保証すること）、述語 `p` は証明である。
再帰は、入力の大きさ `μ` が小さくなるものだけ。 -/
theorem valid_of_clauses {env : Env} (hwf : WF env) {P : Prolog.Program} (p : Sig)
    (others : List Sig) (hothers : ∀ q ∈ others, Valid env P q)
    (μ : List Term → Nat) (hμ : ∀ a b : List Term, a.map Term.strip = b.map Term.strip → μ a = μ b)
    (V : List Nat) (hV : ∀ v ∈ V, (p.outs.all fun a => a.binder != some v) = true)
    (himplV : ∀ v ∈ p.impl, v ∈ V)
    (houtV : ∀ a ∈ p.outs, ∀ v ∈ a.ty.vars, v ∈ V ∨ (p.outs.all fun a => a.binder != some v) = false)
    (hnop : ∀ a ∈ p.ins, predTy? a.ty = none)
    (cover : ∀ (σ : Nat → Term) (xs : List Term),
      (∀ v, closed (σ v)) → (∀ x ∈ xs, closed x) → xs.length = p.ins.length →
      (∀ i (h : i < p.ins.length) (h' : i < xs.length), binds σ p.ins[i] xs[i]) →
      (∀ i (h : i < p.ins.length) (h' : i < xs.length), Mem env xs[i] ((semTy p.ins[i]).sub σ)) →
      (∀ i (h : i < p.impl.length) (h' : i < p.implTypes.length),
        Mem env (σ p.impl[i]) (p.implTypes[i].sub σ)) →
      ∃ c ∈ P, ∃ D0 Γ0 ρ ins outs, ∃ θ : Nat → Term,
        ClauseD env (p :: others) (CallsOf p others μ ins) p c D0 Γ0 ρ ins outs ∧
        (∀ v, closed (θ v)) ∧ WFC D0 Γ0 ∧ Sat env θ Γ0 ∧ (∀ t ∈ ins, Det D0 t) ∧
        (ins.map (·.sub θ)).map Term.strip = xs.map Term.strip ∧
        (∀ v ∈ V, Det D0 (ρ v) ∧ ((ρ v).sub θ).strip = (σ v).strip)) :
    Valid env P p := by
  have hpar : ∀ e ∈ sigPars p, e.1 ∈ V ∧ ∀ v ∈ predOuter e.2, v ∈ V := by
    intro e he
    obtain ⟨i, hi, hpt, _⟩ := mem_sigPars he
    rw [hnop _ (List.getElem_mem hi)] at hpt
    cases hpt
  have hm : ∀ ins ρh q ins' ρ' Γ1, q ∈ p :: others → CallsOf p others μ ins q ins' ρ' Γ1 →
      q ∈ [(p, μ)].map (·.1) ++ others ++ parSigs p ∧
        CallsP env P [(p, μ)] others (sigPars p) μ ins ρh q ins' ρ' Γ1 := by
    intro ins ρh q ins' ρ' Γ1 _ hq
    rcases hq with ⟨hq, hn⟩ | ⟨rfl, hdec⟩
    · refine ⟨List.mem_append_left _ (List.mem_append_right _ hq), .inl hq, ?_⟩
      intro i hi _ pt _ hpt; rw [hn _ (List.getElem_mem hi)] at hpt; cases hpt
    · refine ⟨by simp, .inr (.inl ⟨μ, by simp, hdec⟩), ?_⟩
      intro i hi _ pt _ hpt; rw [hnop _ (List.getElem_mem hi)] at hpt; cases hpt
  refine valid_of_group hwf [(p, μ)] others hothers (by simpa using hμ) ?_ (p, μ) (by simp)
  intro pm hpm
  simp only [List.mem_singleton] at hpm
  subst hpm
  refine ⟨V, hV, himplV, houtV, hpar, fun σ xs a1 a2 a3 a4 a5 a6 => ?_⟩
  obtain ⟨c, hcP, D0, Γ0, ρ, ins, outs, θ, hc, rest⟩ := cover σ xs a1 a2 a3 a4 a5 a6
  exact ⟨c, hcP, D0, Γ0, ρ, ins, outs, θ, hc.mono (hm ins ρ), rest⟩

end UDep.Sem
