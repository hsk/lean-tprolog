import UDepProofs.Kernel
import UDep.Logic

/-!
# 述語の型は、論理式として真（Curry–Howard の対応）

`UDep/Logic.lean` の `formOf` は、述語の型を論理式に写す。ここでは、

- `holds_of_valid`: 述語が証明（`Valid`）なら、その型を写した論理式は真（`Holds`）
- `holds_of_progB`: 核が通したプログラムの、一階の述語の型は、論理式として真

を示す。`Holds` は Lean の普通の論理で定義してあるので、たとえば `leTotal` から
`∀ M N. M ∈ nat ∧ N ∈ nat → le[M, N] ∨ le[N, M]` が、Lean の命題として成り立つ。
-/
namespace UDep.Sem
open Prolog (Term)

/-! ## 型の `|`、`&`、`bot` の読み -/

theorem Mem.union_inv {env : Env} {t T A B : Term} (hs : shape env T = .union A B) (h : Mem env t T) :
    Mem env t A ∨ Mem env t B := by
  cases h <;> simp_all

theorem Mem.inter_inv {env : Env} {t T A B : Term} (hs : shape env T = .inter A B) (h : Mem env t T) :
    Mem env t A ∧ Mem env t B := by
  cases h <;> simp_all

theorem Mem.bot_inv {env : Env} {t T : Term} (hs : shape env T = .bot) (h : Mem env t T) : False := by
  cases h <;> simp_all

theorem memF_iff {env : Env} {σ : Nat → Term} (hσ : ∀ v, closed (σ v)) :
    ∀ n t T, Holds env (memF n t T) σ ↔ Mem env (t.sub σ) (T.sub σ)
  | 0, t, T => by simp [memF, Holds]
  | n + 1, t, T => by
    unfold memF
    split
    · rename_i sp a b
      have hs : shape env ((Term.node sp (.mix "_|_") [a, b]).sub σ) = .union (a.sub σ) (b.sub σ) := by
        simp [Term.sub, shape]
      simp only [Holds, memF_iff hσ n]
      exact ⟨fun h => h.elim (.unionL hs) (.unionR hs), Mem.union_inv hs⟩
    · rename_i sp a b
      have hs : shape env ((Term.node sp (.mix "_&_") [a, b]).sub σ) = .inter (a.sub σ) (b.sub σ) := by
        simp [Term.sub, shape]
      simp only [Holds, memF_iff hσ n]
      exact ⟨fun h => .inter hs h.1 h.2, Mem.inter_inv hs⟩
    · rename_i sp
      have hs : shape env ((Term.node sp (.sym "top") []).sub σ) = .top := by simp [Term.sub, shape]
      simp only [Holds, true_iff]
      exact .top hs (closed_sub hσ t)
    · rename_i sp
      have hs : shape env ((Term.node sp (.sym "bot") []).sub σ) = .bot := by simp [Term.sub, shape]
      simp only [Holds, false_iff]
      exact Mem.bot_inv hs
    · simp [Holds]

theorem inhF_iff {env : Env} {σ : Nat → Term} :
    ∀ n T, Holds env (inhF n T) σ ↔ ∃ d, Mem env d (T.sub σ)
  | 0, T => by simp [inhF, Holds]
  | n + 1, T => by
    unfold inhF
    split
    · rename_i sp a b
      have hs : shape env ((Term.node sp (.mix "_|_") [a, b]).sub σ) = .union (a.sub σ) (b.sub σ) := by
        simp [Term.sub, shape]
      simp only [Holds, inhF_iff n]
      constructor
      · rintro (⟨d, h⟩ | ⟨d, h⟩)
        · exact ⟨d, .unionL hs h⟩
        · exact ⟨d, .unionR hs h⟩
      · rintro ⟨d, h⟩
        rcases Mem.union_inv hs h with h | h
        · exact .inl ⟨d, h⟩
        · exact .inr ⟨d, h⟩
    · rename_i sp
      have hs : shape env ((Term.node sp (.sym "bot") []).sub σ) = .bot := by simp [Term.sub, shape]
      simp only [Holds, false_iff, not_exists]
      exact fun d h => Mem.bot_inv hs h
    · simp [Holds]

/-! ## 量化子と `conj` -/

theorem allN_of {env : Env} {F : Form} (h : ∀ σ : Nat → Term, (∀ v, closed (σ v)) → Holds env F σ) :
    ∀ (vs : List Nat) (σ : Nat → Term), (∀ v, closed (σ v)) → Holds env (allN vs F) σ
  | [], σ, hσ => h σ hσ
  | v :: vs, σ, hσ => by
    intro x hx
    refine allN_of h vs _ fun u => ?_
    simp only [update]; split
    · exact hx
    · exact hσ u

theorem exN_of {env : Env} {F : Form} {τ : Nat → Term} :
    ∀ (vs : List Nat) (σ : Nat → Term), (∀ v ∈ vs, closed (τ v)) →
      Holds env F (fun v => if v ∈ vs then τ v else σ v) → Holds env (exN vs F) σ
  | [], σ, _, h => by simpa [exN] using h
  | v :: vs, σ, hτ, h => by
    refine ⟨τ v, hτ v (List.mem_cons_self ..), ?_⟩
    refine exN_of vs _ (fun u hu => hτ u (List.mem_cons_of_mem _ hu)) ?_
    have e : (fun u => if u ∈ vs then τ u else update σ v (τ v) u) =
        (fun u => if u ∈ v :: vs then τ u else σ u) := by
      funext u
      by_cases h1 : u ∈ vs
      · simp [h1]
      · by_cases h2 : u = v
        · subst h2; simp [update]
        · simp [h1, h2, update]
    rw [e]; exact h

theorem conj_iff {env : Env} {σ : Nat → Term} : ∀ fs : List Form, Holds env (conj fs) σ ↔ ∀ f ∈ fs, Holds env f σ
  | [] => by simp [conj, Holds]
  | [a] => by simp [conj]
  | a :: b :: fs => by
    simp only [conj, Holds, conj_iff (b :: fs), List.mem_cons, forall_eq_or_imp]

/-! ## 主定理 -/

/-- 入力ごとに、仮定を満たす値を選ぶ。 -/
theorem choose_list {α β : Type} {Q : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ x, Q a x) → ∃ xs : List β, xs.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < xs.length), Q l[i] xs[i]
  | [], _ => ⟨[], rfl, fun i h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨x, hx⟩ := h a (List.mem_cons_self ..)
    obtain ⟨xs, hl, hq⟩ := choose_list l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨x :: xs, by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact hx
    | succ k => exact hq k (by simpa using hi) (by simpa using hi')

theorem mem_sigTyVars_in {p : Sig} {i : Nat} (hi : i < p.ins.length) {v : Nat} (hv : v ∈ p.ins[i].ty.vars) :
    v ∈ sigTyVars p :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_append_left _ (List.getElem_mem hi), hv⟩)

theorem mem_sigTyVars_out {p : Sig} {i : Nat} (hi : i < p.outs.length) {v : Nat} (hv : v ∈ p.outs[i].ty.vars) :
    v ∈ sigTyVars p :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.getElem_mem hi), hv⟩)

theorem mem_sigTyVars_impl {p : Sig} {i : Nat} (hi : i < p.implTypes.length) {v : Nat}
    (hv : v ∈ p.implTypes[i].vars) : v ∈ sigTyVars p :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hv⟩)

theorem used_of_mem {p : Sig} {v : Nat} (h : v ∈ sigTyVars p ∨ v ∈ p.impl) : unusedB p v = false := by
  simp only [unusedB, Bool.and_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem]
  exact h

/-- 述語が証明なら、その型を写した論理式は真。 -/
theorem holds_of_valid {env : Env} {P : Prolog.Program} {p : Sig} (hv : Valid env P p)
    (hfo : foSigB p = true) (σ0 : Nat → Term) (hσ0 : ∀ v, closed (σ0 v)) : Holds env (formOf p) σ0 := by
  simp only [foSigB, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hfo
  obtain ⟨hfo, hnd⟩ := hfo
  refine allN_of (fun σ hσ => ?_) _ σ0 hσ0
  intro hH
  rw [conj_iff] at hH
  -- 入力の値を選ぶ（名前が型に出てくる入力は σ の値、出てこない入力は仮定から）
  let Q : Arg → Term → Prop := fun a x => closed x ∧ Mem env x (a.ty.sub σ) ∧
    ∀ b, a.binder = some b → unusedB p b = false → x = σ b
  obtain ⟨xs, hxl, hq⟩ := choose_list (Q := Q) p.ins fun a ha => by
    have h := hH (inHyp p a) (List.mem_append_right _ (List.mem_map_of_mem ha))
    unfold inHyp at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hu
        obtain ⟨d, hd⟩ := (inhF_iff _ _).1 h
        exact ⟨d, hd.closed, hd, fun b' hb' hu' => by
          rw [hb] at hb'; cases hb'; rw [hu] at hu'; cases hu'⟩
      · rename_i hu
        have hd := (memF_iff hσ _ _ _).1 h
        simp only [Term.sub] at hd
        exact ⟨σ b, hd.closed, hd, fun b' hb' _ => by rw [hb] at hb'; cases hb'; rfl⟩
    · rename_i hb
      obtain ⟨d, hd⟩ := (inhF_iff _ _).1 h
      exact ⟨d, hd.closed, hd, fun b' hb' => by rw [hb] at hb'; cases hb'⟩
  let bl := p.ins.map (·.binder)
  let σ' := updB σ bl xs
  have hat : ∀ i (hi : i < p.ins.length) b, p.ins[i].binder = some b → σ' b = xs[i]'(by omega) := by
    intro i hi b hb
    exact updB_at hnd (by simpa [bl] using hi) (by omega) (by simpa [bl] using hb)
  -- 型に出てくる変数と暗黙の引数では、σ' は σ と同じ
  have hagree : ∀ v, (v ∈ sigTyVars p ∨ v ∈ p.impl) → σ' v = σ v := by
    intro v hv
    by_cases hm : some v ∈ bl
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
      simp only [bl, List.length_map, List.getElem_map] at hi he
      rw [hat i hi v he]
      exact (hq i hi (by omega)).2.2 v he (used_of_mem hv)
    · simp [σ', updB, hm]
  have hcl' : ∀ v, closed (σ' v) := updB_closed hσ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hq i (by omega) hi).1
  obtain ⟨ys, σ'', hyl, hcl, hag, hbo, hmo, _⟩ := hv σ' xs hcl'
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (hq i (by omega) hi).1)
    hxl
    (fun i hi hi' b hb => by rw [hat i hi b hb])
    (fun i hi hi' => by
      rw [semTy_eq (hfo _ (List.getElem_mem hi)),
        sub_congr _ fun v hv => hagree v (.inl (mem_sigTyVars_in hi hv))]
      exact (hq i hi hi').2.1)
    (fun i hi hi' => by
      have hz : (p.impl[i], p.implTypes[i]) ∈ p.impl.zip p.implTypes := by
        have : i < (p.impl.zip p.implTypes).length := by simp; omega
        have e := List.getElem_mem this
        simpa using e
      have h := hH _ (List.mem_append_left _ (List.mem_map_of_mem hz))
      have hd := (memF_iff hσ _ _ _).1 h
      simp only [Term.sub] at hd
      rw [hagree _ (.inr (List.getElem_mem hi)),
        sub_congr _ fun v hv => hagree v (.inl (mem_sigTyVars_impl hi' hv))]
      exact hd)
    (fun i hi _ pt b hpt => by rw [hfo _ (List.getElem_mem hi)] at hpt; cases hpt)
  -- 出力: 型に出てくる名前は σ'' の値で「ある」を満たす
  let σf : Nat → Term := fun v => if v ∈ outEx p then σ'' v else σ v
  have hf : ∀ v ∈ sigTyVars p, σf v = σ'' v := by
    intro v hv
    simp only [σf]
    split
    · rfl
    · rename_i hno
      have hnb : (p.outs.all fun a => a.binder != some v) = true := by
        rw [List.all_eq_true]
        intro a ha
        simp only [bne_iff_ne, ne_eq]
        intro hb
        apply hno
        simp only [outEx, List.mem_filterMap]
        refine ⟨a, ha, ?_⟩
        rw [hb]
        simp [used_of_mem (.inl hv)]
      rw [hag v hnb, hagree v (.inl hv)]
  refine exN_of (τ := σ'') _ σ (fun v _ => hcl v) ?_
  rw [conj_iff]
  intro f hfm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hfm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hj' : j < ys.length := by omega
  have hB : p.outs[j].ty.sub σf = p.outs[j].ty.sub σ'' :=
    sub_congr _ fun v hv => hf v (mem_sigTyVars_out hj hv)
  have hinh : Holds env (inhF formFuel p.outs[j].ty) σf := by
    rw [inhF_iff, hB]
    exact ⟨_, hmo j hj hj'⟩
  unfold outConc
  split
  · rename_i y hy
    split
    · exact hinh
    · rename_i hu
      have hσf : ∀ v, closed (σf v) := by
        intro v; simp only [σf]; split
        · exact hcl v
        · exact hσ v
      rw [memF_iff hσf, hB]
      have hye : y ∈ outEx p := by
        simp only [outEx, List.mem_filterMap]
        exact ⟨_, List.getElem_mem hj, by rw [hy]; simp [hu]⟩
      simp only [Term.sub, σf, if_pos hye]
      exact (hmo j hj hj').of_strip (hbo j hj hj' y hy).symm
  · exact hinh

/-- 核が通したプログラムの、一階の述語の型は、論理式として真。 -/
theorem holds_of_progB {env : Env} {P : Prolog.Program} {K : KParam} {gs : List GroupCert}
    (h : progB env P K gs = true) {p : Sig} (hp : p ∈ env.sigs) (hfo : foSigB p = true)
    (σ0 : Nat → Term) (hσ0 : ∀ v, closed (σ0 v)) : Holds env (formOf p) σ0 :=
  holds_of_valid (all_valid gs h p hp) hfo σ0 hσ0

end UDep.Sem
