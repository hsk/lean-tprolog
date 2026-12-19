import UDepProofs.Clause

/-!
# 頭の型の付け方（パターンの逆転）

節の頭の入力（パターン）を、入力の型で型付けすると、パターンの変数の型（文脈 `Γ`）が分かる。
union の型では、どちらの選択肢で付けるかが値によって違うので、付け方は 1 つに決まらない
（検査器は、付け方のすべてで節を検査する）。

`PatD p T Γ`: パターン `p` を型 `T` で付けると、文脈 `Γ` になる（付け方の 1 つ）。
`pat_inv`: 値がパターンに合い、型に入るなら、その値が満たす付け方がある。

判断の型のパターン（証明の場合分け）は、頭を単一化した後の形なら読む（`famK`）。
-/
namespace UDep.Sem
open Prolog (Term)

/-- 規則の変数は暗黙の引数（結論と前提は `nimpl` 未満、暗黙の引数の型は `nall` 未満）。規則の名前は重ならない。 -/
def WFK (env : Env) : Prop :=
  (∀ k ∈ env.ktors, k.nimpl ≤ k.nall ∧ (∀ v ∈ k.result.vars, v < k.nimpl) ∧ (∀ a ∈ k.args, ∀ v ∈ a.vars, v < k.nimpl) ∧
    (∀ a ∈ k.implTypes, ∀ v ∈ a.vars, v < k.nall)) ∧
  (∀ k ∈ env.ktors, ∀ k' ∈ env.ktors, k.name = k'.name → k = k')

mutual
inductive PatD (env : Env) : Term → Term → List (Nat × Term) → Prop where
  | var : PatD env (.var x) T [(x, T)]
  | top : shape env T = .top → PatD env (.node sp l ps) T []
  /-- 型が分からない（型の変数）。 -/
  | opaque : shape env T = .var y → PatD env (.node sp l ps) T []
  /-- 判断の型。規則 `k` の結論を、パターンの暗黙の引数で写すと `T` と同じ形（頭を単一化した後の形）。
  前提と暗黙の引数のパターンを読む（型の引数のない規則）。 -/
  | famK : shape env T = .fam f us → k ∈ env.ktors →
      (k.result.sub (implσ k ps)).strip = T.strip → k.nall = k.nimpl →
      PatsD env (ps.drop k.nimpl) (k.args.map (·.sub (implσ k ps))) Γ1 →
      PatsD env (ps.take k.nimpl) (k.implTypes.map (·.sub (implσ k ps))) Γ2 →
      PatD env (.node sp (.sym k.name) ps) T (Γ1 ++ Γ2)
  /-- 型の引数のある規則。前提だけを読む。 -/
  | famKe : shape env T = .fam f us → k ∈ env.ktors →
      (k.result.sub (implσ k ps)).strip = T.strip → k.nall ≠ k.nimpl →
      PatsD env (ps.drop k.nimpl) (k.args.map (·.sub (implσ k ps))) Γ1 →
      PatD env (.node sp (.sym k.name) ps) T Γ1
  /-- 結論の形が合わない（検査器なら、頭を単一化して節を作り直す）。何も読まない。 -/
  | famNo : shape env T = .fam f us →
      (∀ k ∈ env.ktors, k.name = c → (k.result.sub (implσ k ps)).strip ≠ T.strip) →
      PatD env (.node sp (.sym c) ps) T []
  | unionL : shape env T = .union A B → PatD env (.node sp l ps) A Γ → PatD env (.node sp l ps) T Γ
  | unionR : shape env T = .union A B → PatD env (.node sp l ps) B Γ → PatD env (.node sp l ps) T Γ
  | inter : shape env T = .inter A B → PatD env (.node sp l ps) A Γ1 → PatD env (.node sp l ps) B Γ2 →
      PatD env (.node sp l ps) T (Γ1 ++ Γ2)
  | data : shape env T = .data d us → PatD env (.node sp l ps) (unfold d us) Γ →
      PatD env (.node sp l ps) T Γ
  | con : shape env T = .con l Ts → PatsD env ps Ts Γ → PatD env (.node sp l ps) T Γ

inductive PatsD (env : Env) : List Term → List Term → List (Nat × Term) → Prop where
  | nil : PatsD env [] [] []
  | cons : PatD env p T Γ1 → PatsD env ps Ts Γ2 → PatsD env (p :: ps) (T :: Ts) (Γ1 ++ Γ2)
end

theorem sat_append {env : Env} {θ : Nat → Term} {Γ1 Γ2 : List (Nat × Term)}
    (h1 : Sat env θ Γ1) (h2 : Sat env θ Γ2) : Sat env θ (Γ1 ++ Γ2) := by
  intro x A hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h1 x A hm
  · exact h2 x A hm

theorem shape_node_ne_var (env : Env) (sp : Option Mixfix.Span) (l : Mixfix.Label) (as : List Term)
    (x : Nat) : shape env (.node sp l as) ≠ .var x := by
  intro h
  unfold shape at h
  repeat' (split at h)
  all_goals simp_all

/-- パターンの逆転。値 `p.sub θ` が型 `T.sub θ` に入るなら、`θ` が満たす付け方がある。 -/
theorem pat_inv {env : Env} (hwf : WF env) (hwfk : WFK env) {θ : Nat → Term} :
    ∀ n (p T : Term), MemH env n (p.sub θ) (T.sub θ) → ∃ Γ, PatD env p T Γ ∧ Sat env θ Γ := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih p T h
  cases p with
  | var x =>
    refine ⟨[(x, T)], .var, ?_⟩
    intro y A hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simpa [Term.sub] using h.toMem
  | node sp l ps =>
    cases T with
    | var y =>
      exact ⟨[], .opaque (y := y) (by simp [shape]), fun _ _ hm => by simp at hm⟩
    | node spT lT Ts0 =>
      have hTn : ∀ x, shape env (.node spT lT Ts0) ≠ .var x := shape_node_ne_var env _ _ _
      generalize Term.node spT lT Ts0 = T at h hTn ⊢
      -- 引数ごとに付け方を選ぶ
      have key : ∀ (ps Ts : List Term), (ps.map (·.sub θ)).length = (Ts.map (·.sub θ)).length →
          (∀ i (h : i < ps.length) (h' : i < Ts.length),
            ∃ m, m < n ∧ MemH env m (ps[i].sub θ) (Ts[i].sub θ)) →
          ∃ Γ, PatsD env ps Ts Γ ∧ Sat env θ Γ := by
        intro ps Ts
        induction ps generalizing Ts with
        | nil =>
          intro hl _
          cases Ts with
          | nil => exact ⟨[], .nil, fun _ _ hm => by simp at hm⟩
          | cons => simp at hl
        | cons p ps ihps =>
          intro hl hm
          cases Ts with
          | nil => simp at hl
          | cons T Ts =>
            obtain ⟨m, hmn, hm0⟩ := hm 0 (by simp) (by simp)
            obtain ⟨Γ1, hp1, hs1⟩ := ih m hmn p T hm0
            obtain ⟨Γ2, hp2, hs2⟩ := ihps Ts (by simpa using hl)
              (fun i h h' => hm (i + 1) (by simpa using h) (by simpa using h'))
            exact ⟨Γ1 ++ Γ2, .cons hp1 hp2, sat_append hs1 hs2⟩
      generalize hs : shape env T = s at hTn
      have hsθ : shape env (T.sub θ) = s.subst θ := shape_subst_of hs hTn
      generalize hU : T.sub θ = U at h hsθ
      generalize ht : (Term.node sp l ps).sub θ = t at h
      cases h with
      | unionL hs' h1 =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        subst ht
        obtain ⟨Γ, hp, hsat⟩ := ih _ (by omega) _ _ h1
        exact ⟨Γ, .unionL hs hp, hsat⟩
      | unionR hs' h1 =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        subst ht
        obtain ⟨Γ, hp, hsat⟩ := ih _ (by omega) _ _ h1
        exact ⟨Γ, .unionR hs hp, hsat⟩
      | inter hs' h1 h2 =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        subst ht
        obtain ⟨Γ1, hp1, hsat1⟩ := ih _ (by omega) _ _ h1
        obtain ⟨Γ2, hp2, hsat2⟩ := ih _ (by omega) _ _ h2
        exact ⟨Γ1 ++ Γ2, .inter hs hp1 hp2, sat_append hsat1 hsat2⟩
      | top hs' _ =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        exact ⟨[], .top hs, fun _ _ hm => by simp at hm⟩
      | data hs' h1 =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        subst ht
        rename_i d us
        obtain ⟨hd, hlen⟩ := shape_data hs
        rw [unfold_sub θ hlen (hwf _ hd)] at h1
        obtain ⟨Γ, hp, hsat⟩ := ih _ (by omega) _ _ h1
        exact ⟨Γ, .data hs hp, hsat⟩
      | con hs' hlen hall =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rename_i Ts
        simp only [Term.sub, Term.node.injEq] at ht
        obtain ⟨-, rfl, rfl⟩ := ht
        obtain ⟨Γ, hp, hsat⟩ := key ps Ts hlen fun i h h' => by
          have := hall i (by simpa using h) (by simpa using h')
          simp only [List.getElem_map] at this
          exact ⟨_, by omega, this⟩
        exact ⟨Γ, .con hs hp, hsat⟩
      | @rule U' f' us' k σ args n' sp' hs' hk hf hlen hil hσ hres h1 h2 =>
        rw [hsθ] at hs'
        cases s <;> simp [Shape.subst] at hs'
        simp only [Term.sub, Term.node.injEq] at ht
        obtain ⟨-, rfl, rfl⟩ := ht
        simp only [List.length_map] at hlen
        have hσo : ∀ v, v < k.nimpl → ((implσ k ps v).sub θ).strip = (σ v).strip := by
          intro v hv
          have hvl : v < ps.length := by omega
          simp only [implσ, hv, if_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvl,
            Option.getD_some]
          have := hσ v hv (by simp; omega)
          simp only [List.getElem_map] at this
          exact this.symm
        obtain ⟨hkw, huniq⟩ := hwfk
        obtain ⟨_, _, hargs_v, himpl_v⟩ := hkw k hk
        obtain ⟨Γ1, hp1, hs1⟩ :
            ∃ Γ1, PatsD env (ps.drop k.nimpl) (k.args.map (·.sub (implσ k ps))) Γ1 ∧ Sat env θ Γ1 := by
          apply key
          · simp; omega
          · intro i h h'
            refine ⟨n', by omega, ?_⟩
            have := h1 i (by simpa using h') (by simp; simp at h; omega)
            simp only [List.getElem_map, List.getElem_drop] at this ⊢
            rw [sub_sub]
            refine this.of_stripT ?_
            apply sub_strip_congr
            intro v hv
            exact (hσo v (hargs_v _ (List.getElem_mem _) v hv)).symm
        by_cases heq : (k.result.sub (implσ k ps)).strip = T.strip
        · by_cases hn : k.nall = k.nimpl
          · obtain ⟨Γ2, hp2, hs2⟩ :
                ∃ Γ2, PatsD env (ps.take k.nimpl) (k.implTypes.map (·.sub (implσ k ps))) Γ2 ∧
                  Sat env θ Γ2 := by
              apply key
              · simp; omega
              · intro i h h'
                refine ⟨n', by omega, ?_⟩
                simp only [List.length_take, List.length_map] at h h'
                have := h2 i (by omega) (by simp; omega) (by omega)
                simp only [List.getElem_map, List.getElem_take] at this ⊢
                rw [sub_sub]
                refine this.of_stripT ?_
                apply sub_strip_congr
                intro v hv
                exact (hσo v (hn ▸ himpl_v _ (List.getElem_mem _) v hv)).symm
            exact ⟨Γ1 ++ Γ2, .famK hs hk heq hn hp1 hp2, sat_append hs1 hs2⟩
          · exact ⟨Γ1, .famKe hs hk heq hn hp1, hs1⟩
        · refine ⟨[], .famNo hs ?_, fun _ _ hm => by simp at hm⟩
          intro k' hk' hname
          rw [huniq k' hk' k hk hname]
          exact heq

/-! ## 位置を無視する -/

theorem ground_strip : (t : Term) → t.strip.ground = t.ground
  | .var _ => by simp [Term.strip]
  | .node sp l as => by
    simp only [Term.strip, Term.ground]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    constructor
    · intro h ⟨a, ha⟩ _
      have := h ⟨a.strip, List.mem_map_of_mem ha⟩ (List.mem_attach _ _)
      simp only at this
      rw [ground_strip a] at this
      exact this
    · intro h ⟨b, hb⟩ _
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      simp only
      rw [ground_strip a]
      exact h ⟨a, ha⟩ (List.mem_attach _ _)

/-- 型に入るかは、値の位置によらない。 -/
theorem Mem.of_strip {env : Env} {t T : Term} (h : Mem env t T) :
    ∀ {t' : Term}, t.strip = t'.strip → Mem env t' T := by
  induction h with
  | unionL hs _ ih => intro t' e; exact .unionL hs (ih e)
  | unionR hs _ ih => intro t' e; exact .unionR hs (ih e)
  | inter hs _ _ ih1 ih2 => intro t' e; exact .inter hs (ih1 e) (ih2 e)
  | top hs hc =>
    intro t' e
    refine .top hs ?_
    show t'.ground = true
    rw [← ground_strip, ← e, ground_strip]; exact hc
  | data hs _ ih => intro t' e; exact .data hs (ih e)
  | con hs hlen _ ih =>
    intro t' e
    cases t' with
    | var => simp [Term.strip] at e
    | node sp' l' ts' =>
      simp only [Term.strip, Term.node.injEq] at e
      obtain ⟨-, rfl, e⟩ := e
      obtain ⟨hl, hi⟩ := map_strip_getElem e
      exact .con hs (by omega) fun i h h' => ih i (by omega) h' (hi i (by omega) h)
  | rule hs hk hf hlen hil hσ hres _ _ ih1 ih2 =>
    intro t' e
    cases t' with
    | var => simp [Term.strip] at e
    | node sp' l' args' =>
      simp only [Term.strip, Term.node.injEq] at e
      obtain ⟨-, rfl, e⟩ := e
      obtain ⟨hl, hi⟩ := map_strip_getElem e
      exact .rule hs hk hf (by omega) hil
        (fun i h h' => (hσ i h (by omega)).trans (hi i (by omega) h'))
        hres
        (fun i h h' => ih1 i h (by omega) (hi _ (by omega) h'))
        (fun i h h' h'' => ih2 i h (by omega) h'' (hi _ (by omega) h'))

/-- 引数の列の逆転。 -/
theorem pats_inv {env : Env} (hwf : WF env) (hwfk : WFK env) {θ : Nat → Term} :
    ∀ (ps Ts : List Term), ps.length = Ts.length →
      (∀ i (h : i < ps.length) (h' : i < Ts.length), Mem env (ps[i].sub θ) (Ts[i].sub θ)) →
      ∃ Γ, PatsD env ps Ts Γ ∧ Sat env θ Γ
  | [], [], _, _ => ⟨[], .nil, fun _ _ hm => by simp at hm⟩
  | p :: ps, T :: Ts, hl, hm => by
    obtain ⟨n, hn⟩ := (hm 0 (by simp) (by simp)).toH
    obtain ⟨Γ1, hp1, hs1⟩ := pat_inv hwf hwfk n p T hn
    obtain ⟨Γ2, hp2, hs2⟩ := pats_inv hwf hwfk ps Ts (by simpa using hl)
      (fun i h h' => hm (i + 1) (by simpa using h) (by simpa using h'))
    exact ⟨Γ1 ++ Γ2, .cons hp1 hp2, sat_append hs1 hs2⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- 述語の健全性（頭の型の付け方まで）。仮定は、
1. 呼ぶほかの述語が証明で、自分を呼ぶのは入力が小さくなる時だけ
2. どの入力にも、頭の入力が合う節がある（**網羅性**。ここは仮定のまま）
3. その節は、頭の入力の型の付け方のすべて（`PatsD`）で `ClauseD` を満たす（検査器がしていること）
4. 入力の型は出力の名前を使わない（読み込みで確かめている）。述語の型の引数はない -/
theorem valid_of_patterns {env : Env} (hwf : WF env) (hwfk : WFK env) {P : Prolog.Program} (p : Sig)
    (others : List Sig) (hothers : ∀ q ∈ others, Valid env P q)
    (μ : List Term → Nat) (hμ : ∀ a b : List Term, a.map Term.strip = b.map Term.strip → μ a = μ b)
    (V : List Nat) (hV : ∀ v ∈ V, (p.outs.all fun a => a.binder != some v) = true)
    (himplV : ∀ v ∈ p.impl, v ∈ V)
    (houtV : ∀ a ∈ p.outs, ∀ v ∈ a.ty.vars, v ∈ V ∨ (p.outs.all fun a => a.binder != some v) = false)
    (hins : ∀ a ∈ p.ins, ∀ v ∈ a.ty.vars, v ∈ V)
    (hnop : ∀ a ∈ p.ins, predTy? a.ty = none)
    (cover : ∀ (σ : Nat → Term) (xs : List Term),
      (∀ v, closed (σ v)) → (∀ x ∈ xs, closed x) → xs.length = p.ins.length →
      (∀ i (h : i < p.ins.length) (h' : i < xs.length), binds σ p.ins[i] xs[i]) →
      (∀ i (h : i < p.ins.length) (h' : i < xs.length), Mem env xs[i] (p.ins[i].ty.sub σ)) →
      (∀ i (h : i < p.impl.length) (h' : i < p.implTypes.length),
        Mem env (σ p.impl[i]) (p.implTypes[i].sub σ)) →
      ∃ c ∈ P, ∃ D0 ρ ins outs, ∃ θ : Nat → Term,
        (∀ v, closed (θ v)) ∧ (∀ t ∈ ins, Det D0 t) ∧
        (ins.map (·.sub θ)).map Term.strip = xs.map Term.strip ∧
        (∀ v ∈ V, Det D0 (ρ v) ∧ ((ρ v).sub θ).strip = (σ v).strip) ∧
        ∀ Γ0, PatsD env ins (p.ins.map fun a => a.ty.sub ρ) Γ0 →
          WFC D0 Γ0 ∧ ClauseD env (p :: others) (CallsOf p others μ ins) p c D0 Γ0 ρ ins outs) :
    Valid env P p := by
  have hpar : ∀ e ∈ sigPars p, e.1 ∈ V ∧ ∀ v ∈ predOuter e.2, v ∈ V := by
    intro e he
    obtain ⟨i, hi, hpt, _⟩ := mem_sigPars he
    rw [hnop _ (List.getElem_mem hi)] at hpt
    cases hpt
  refine valid_of_clauses hwf p others hothers μ hμ V hV himplV houtV hpar ?_
  intro σ xs hσc hxc hlen hbi hmi0 hmimpl
  have hmi : ∀ i (h : i < p.ins.length) (h' : i < xs.length), Mem env xs[i] (p.ins[i].ty.sub σ) :=
    fun i h h' => by rw [← semTy_eq (hnop _ (List.getElem_mem h))]; exact hmi0 i h h'
  obtain ⟨c, hcP, D0, ρ, ins, outs, θ, hθ, hdins, hstrip, hρ, hall⟩ :=
    cover σ xs hσc hxc hlen hbi hmi hmimpl
  obtain ⟨hl, hi⟩ := map_strip_getElem hstrip
  simp only [List.length_map] at hl
  obtain ⟨Γ0, hpat, hsat⟩ := pats_inv hwf hwfk ins (p.ins.map fun a => a.ty.sub ρ) (by simp; omega)
    (fun i h h' => by
      simp only [List.getElem_map]
      rw [sub_sub]
      have e : (p.ins[i].ty.sub σ).strip = (p.ins[i].ty.sub (fun v => (ρ v).sub θ)).strip :=
        (sub_strip_congr _ fun v hv => (hρ v (hins _ (List.getElem_mem _) v hv)).2).symm
      refine ((hmi i (by simpa using h') (by omega)).of_stripT e).of_strip ?_
      have := hi i (by simpa using h) (by omega)
      simp only [List.getElem_map] at this
      exact this.symm)
  obtain ⟨hwfc, hc⟩ := hall Γ0 hpat
  exact ⟨c, hcP, D0, Γ0, ρ, ins, outs, θ, hc, hθ, hwfc, hsat, hdins, hstrip, hρ⟩

end UDep.Sem

namespace UDep.Sem
open Prolog (Term)

/-- テストで調べる `wfB` が `true` なら、証明の前提 `WF`、`WFK` が成り立つ。 -/
theorem wfB_sound {env : Env} (h : wfB env = true) : WF env ∧ WFK env := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hk⟩, hu⟩ := h
  refine ⟨fun d hdm v hv => hd d hdm v hv, fun k hkm => ?_, fun k hkm k' hk'm hn => ?_⟩
  · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hk k hkm
    exact ⟨h0, h1, h2, h3⟩
  · have hl := hu k hkm
    simp only [beq_iff_eq] at hl
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl
    have m1 : k ∈ env.ktors.filter (·.name == k.name) := List.mem_filter.2 ⟨hkm, by simp⟩
    have m2 : k' ∈ env.ktors.filter (·.name == k.name) := List.mem_filter.2 ⟨hk'm, by simp [hn]⟩
    rw [hx] at m1 m2
    simp only [List.mem_singleton] at m1 m2
    rw [m1, m2]

end UDep.Sem
