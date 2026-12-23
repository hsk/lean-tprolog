import Fp.Reader
import FpProofs.Meaning
import UDepProofs

/-! # 翻訳の検証器の正しさ

検証器 `checkB` を通った節の集まりから導ける答えは、等式の値である（`check_sound`）。 -/
namespace Fp.Core
open Prolog (Term)
open UDep.Sem (Derivable strip_sub strip_strip strip_eq_sub sub_sub)

/-! ## 項 -/

theorem instT_node (θ : Nat → Term) (sp l) (ts : List Term) :
    instT θ (.node sp l ts) = .node none l (ts.map (instT θ)) := by
  simp [instT, Term.sub, Term.strip, List.map_map, Function.comp_def]

theorem instT_congr {θ : Nat → Term} {a b : Term} (h : a.same b = true) : instT θ a = instT θ b :=
  strip_eq_sub θ (UDep.Sem.same_strip a b h)

theorem same_refl : ∀ t : Term, t.same t = true
  | .var _ => by simp [Term.same]
  | .node _ _ as => by simp [Term.same, sameL as]
where
  sameL : ∀ as : List Term, Term.same.sameList as as = true
    | [] => rfl
    | a :: as => by simp [Term.same.sameList, same_refl a, sameL as]

theorem sameL_inst {θ : Nat → Term} : ∀ {as bs : List Term}, Term.same.sameList as bs = true →
    as.map (instT θ) = bs.map (instT θ)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.same.sameList] at h
  | _ :: _, [], h => by simp [Term.same.sameList] at h
  | a :: as, b :: bs, h => by
    simp only [Term.same.sameList, Bool.and_eq_true] at h
    simp only [List.map_cons, instT_congr h.1, sameL_inst h.2]

theorem instT_tup (θ : Nat → Term) (ts : List Term) : instT θ (tupT ts) = tupT (ts.map (instT θ)) := by
  match ts with
  | [] => simp [tupT, instT_node]
  | [t] => simp [tupT]
  | a :: b :: ts => simp [tupT, instT_node]

/-- 2 度の置き換えを 1 つにする。 -/
def comp (m ρ : Nat → Term) (v : Nat) : Term := (m v).sub ρ

theorem instT_comp (m ρ : Nat → Term) (t : Term) : instT ρ (instT m t) = instT (comp m ρ) t := by
  simp only [instT, ← strip_sub, sub_sub]; rfl

theorem instT_sub (m ρ : Nat → Term) (t : Term) : instT ρ (t.sub m) = instT (comp m ρ) t := by
  simp only [instT, sub_sub]; rfl

theorem instT_agree {θ θ' : Nat → Term} : ∀ (t : Term), instT θ t = instT θ' t →
    ∀ v ∈ t.vars, (θ v).strip = (θ' v).strip
  | .var x, h, v, hv => by
    simp only [Term.vars, List.mem_singleton] at hv; subst hv; simpa [instT, Term.sub] using h
  | .node sp l as, h, v, hv => by
    rw [instT_node, instT_node] at h
    simp only [Term.node.injEq, true_and, List.map_inj_left] at h
    obtain ⟨a, ha, hv⟩ := UDep.Sem.mem_vars_node.1 hv
    exact instT_agree a (h a ha) v hv

theorem instT_ext {θ θ' : Nat → Term} : ∀ (t : Term), (∀ v ∈ t.vars, (θ v).strip = (θ' v).strip) →
    instT θ t = instT θ' t
  | .var x, h => by simpa [instT, Term.sub] using h x (by simp [Term.vars])
  | .node sp l as, h => by
    rw [instT_node, instT_node]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact instT_ext a fun v hv => h v (UDep.Sem.mem_vars_node.2 ⟨a, ha, hv⟩)

/-! ## 形と、変数を含む値 -/

def instE (θ : Nat → Term) (ρ : Env) : Env := ρ.map fun e => (e.1, instT θ e.2)

theorem lookup_inst (θ : Nat → Term) (x : String) : ∀ ρ : Env, (instE θ ρ).lookup x = (ρ.lookup x).map (instT θ)
  | [] => rfl
  | (y, t) :: ρ => by
    simp only [instE, List.map_cons, List.lookup_cons]
    cases h : x == y with
    | true => simp
    | false => simpa [instE] using lookup_inst θ x ρ

theorem hide_inst (θ : Nat → Term) (ρ : Env) (p : Pat) : (instE θ ρ).hide p = instE θ (ρ.hide p) := by
  simp [Env.hide, instE, List.filter_map, Function.comp_def]

mutual
theorem mtch_inst (θ : Nat → Term) : ∀ (p : Pat) (t : Term) (ρ ρ' : Env), mtch ρ p t = some ρ' →
    mtch (instE θ ρ) p (instT θ t) = some (instE θ ρ')
  | .wild, t, ρ, ρ', h => by
    simp only [mtch, Option.some.injEq] at h ⊢; rw [h]
  | .var x, t, ρ, ρ', h => by
    simp only [mtch] at h ⊢
    rw [lookup_inst]
    cases hl : ρ.lookup x with
    | none => simp only [hl, Option.some.injEq] at h; subst h; simp [instE]
    | some u =>
      simp only [hl] at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h; subst h
        simp [instT_congr hs, same_refl]
      · simp at h
  | .con l ps, .var n, ρ, ρ', h => by simp [mtch] at h
  | .con l ps, .node sp l' ts, ρ, ρ', h => by
    rw [instT_node]
    simp only [mtch] at h ⊢
    split at h
    · rename_i hl; simp only [hl, if_true]; exact mtchs_inst θ ps ts ρ ρ' h
    · simp at h
theorem mtchs_inst (θ : Nat → Term) : ∀ (ps : List Pat) (ts : List Term) (ρ ρ' : Env), mtchs ρ ps ts = some ρ' →
    mtchs (instE θ ρ) ps (ts.map (instT θ)) = some (instE θ ρ')
  | [], [], ρ, ρ', h => by simp only [mtchs, Option.some.injEq] at h; simp [mtchs, h]
  | [], _ :: _, ρ, ρ', h => by simp [mtchs] at h
  | _ :: _, [], ρ, ρ', h => by simp [mtchs] at h
  | p :: ps, t :: ts, ρ, ρ', h => by
    simp only [mtchs, List.map_cons] at h ⊢
    cases h1 : mtch ρ p t with
    | none => simp [h1] at h
    | some ρ1 =>
      simp only [h1] at h
      rw [mtch_inst θ p t ρ ρ1 h1]
      exact mtchs_inst θ ps ts ρ1 ρ' h
end

mutual
theorem clash_inst (θ : Nat → Term) : ∀ (p : Pat) (t : Term) (ρ : Env), clash p t = true → mtch ρ p (instT θ t) = none
  | .wild, t, ρ, h => by simp [clash] at h
  | .var x, t, ρ, h => by simp [clash] at h
  | .con l ps, .var n, ρ, h => by simp [clash] at h
  | .con l ps, .node sp l' ts, ρ, h => by
    rw [instT_node]
    simp only [mtch]
    split
    · rename_i hl
      simp only [clash, Bool.or_eq_true, decide_eq_true_eq] at h
      exact clashs_inst θ ps ts ρ (h.resolve_left fun hn => hn hl)
    · rfl
theorem clashs_inst (θ : Nat → Term) : ∀ (ps : List Pat) (ts : List Term) (ρ : Env), clashs ps ts = true →
    mtchs ρ ps (ts.map (instT θ)) = none
  | [], [], ρ, h => by simp [clashs] at h
  | [], _ :: _, ρ, h => by simp [mtchs]
  | _ :: _, [], ρ, h => by simp [mtchs]
  | p :: ps, t :: ts, ρ, h => by
    simp only [mtchs, List.map_cons]
    simp only [clashs, Bool.or_eq_true] at h
    cases h1 : mtch ρ p (instT θ t) with
    | none => rfl
    | some ρ1 =>
      rcases h with h | h
      · rw [clash_inst θ p t ρ h] at h1; simp at h1
      · exact clashs_inst θ ps ts ρ1 h
end

mutual
theorem sub_inst (θ : Nat → Term) : ∀ (e : CExp) (ρ : Env), (e.sub ρ).inst θ = (e.inst θ).sub (instE θ ρ)
  | .var x, ρ => by
    simp only [CExp.sub, CExp.inst, lookup_inst]
    cases ρ.lookup x <;> simp [CExp.inst]
  | .val t, ρ => by simp [CExp.sub, CExp.inst]
  | .con l es, ρ => by simp [CExp.sub, CExp.inst, subs_inst θ es ρ]
  | .call f es, ρ => by simp [CExp.sub, CExp.inst, subs_inst θ es ρ]
  | .case e as, ρ => by simp [CExp.sub, CExp.inst, sub_inst θ e ρ, arms_inst θ as ρ]
theorem subs_inst (θ : Nat → Term) : ∀ (es : Exps) (ρ : Env), (es.sub ρ).inst θ = (es.inst θ).sub (instE θ ρ)
  | .nil, ρ => by simp [Exps.sub, Exps.inst]
  | .cons e es, ρ => by simp [Exps.sub, Exps.inst, sub_inst θ e ρ, subs_inst θ es ρ]
theorem arms_inst (θ : Nat → Term) : ∀ (as : Arms) (ρ : Env), (as.sub ρ).inst θ = (as.inst θ).sub (instE θ ρ)
  | .nil, ρ => by simp [Arms.sub, Arms.inst]
  | .cons p e as, ρ => by simp [Arms.sub, Arms.inst, sub_inst θ e, hide_inst, arms_inst θ as ρ]
end

/-- 変数を残して選んだ場合は、変数がどんな値でも、初めに合う場合。 -/
theorem sfirst_inst (θ : Nat → Term) : ∀ (as : Arms) (t : Term) (b : CExp), as.sfirst t = some b →
    (as.inst θ).first (instT θ t) = some (b.inst θ)
  | .nil, t, b, h => by simp [Arms.sfirst] at h
  | .cons p e as, t, b, h => by
    simp only [Arms.sfirst] at h
    simp only [Arms.inst, Arms.first]
    cases h1 : mtch [] p t with
    | some ρ =>
      simp only [h1, Option.some.injEq] at h
      subst h
      have := mtch_inst θ p t [] ρ h1
      rw [show instE θ [] = [] from rfl] at this
      simp only [this, sub_inst]
    | none =>
      simp only [h1] at h
      split at h
      · rename_i hc
        simp only [clash_inst θ p t [] hc]
        exact sfirst_inst θ as t b h
      · simp at h

mutual
theorem plain_inst (θ : Nat → Term) : ∀ e : CExp, e.plain = true → e.inst θ = e
  | .var _, _ => rfl
  | .val _, h => by simp [CExp.plain] at h
  | .con _ es, h => by simp only [CExp.plain] at h; simp [CExp.inst, plains_inst θ es h]
  | .call _ es, h => by simp only [CExp.plain] at h; simp [CExp.inst, plains_inst θ es h]
  | .case e as, h => by
    simp only [CExp.plain, Bool.and_eq_true] at h
    simp [CExp.inst, plain_inst θ e h.1, plainA_inst θ as h.2]
theorem plains_inst (θ : Nat → Term) : ∀ es : Exps, es.plain = true → es.inst θ = es
  | .nil, _ => rfl
  | .cons e es, h => by
    simp only [Exps.plain, Bool.and_eq_true] at h
    simp [Exps.inst, plain_inst θ e h.1, plains_inst θ es h.2]
theorem plainA_inst (θ : Nat → Term) : ∀ as : Arms, as.plain = true → as.inst θ = as
  | .nil, _ => rfl
  | .cons p e as, h => by
    simp only [Arms.plain, Bool.and_eq_true] at h
    simp [Arms.inst, plain_inst θ e h.1, plainA_inst θ as h.2]
end

/-! ## 計算を進めても値は変わらない -/

theorem vals?_inst (θ : Nat → Term) : ∀ (es : Exps) (ts : List Term), es.vals? = some ts →
    es.inst θ = vals (ts.map (instT θ))
  | .nil, ts, h => by simp only [Exps.vals?, Option.some.injEq] at h; subst h; rfl
  | .cons (.val t) es, ts, h => by
    simp only [Exps.vals?, Option.map_eq_some_iff] at h
    obtain ⟨us, h, rfl⟩ := h
    simp [Exps.inst, CExp.inst, vals, vals?_inst θ es us h]
  | .cons (.var _) es, ts, h => by simp [Exps.vals?] at h
  | .cons (.con ..) es, ts, h => by simp [Exps.vals?] at h
  | .cons (.call ..) es, ts, h => by simp [Exps.vals?] at h
  | .cons (.case ..) es, ts, h => by simp [Exps.vals?] at h

/-- ゴールの中の関数の値は正しい。 -/
def FactOK (E : Eqs) (θ : Nat → Term) (g : Fact) : Prop := App E g.fn (g.ins.map (instT θ)) (instT θ g.out)

theorem map_sound {E : Eqs} {θ : Nat → Term} {g : CExp → CExp}
    (hg : ∀ e v, Ev E ((g e).inst θ) v → Ev E (e.inst θ) v) :
    ∀ (es : Exps) ts, Evs E ((es.map g).inst θ) ts → Evs E (es.inst θ) ts
  | .nil, ts, h => by simpa [Exps.map] using h
  | .cons e es, ts, h => by
    simp only [Exps.map, Exps.inst, evs_cons] at h ⊢
    obtain ⟨t, us, rfl, h1, h2⟩ := h
    exact ⟨t, us, rfl, hg e t h1, map_sound hg es us h2⟩

theorem red_sound {E : Eqs} {θ : Nat → Term} {G : List Fact} (hG : ∀ g ∈ G, FactOK E θ g) :
    ∀ n e v, Ev E ((red G n e).inst θ) v → Ev E (e.inst θ) v := by
  intro n
  induction n with
  | zero => intro e v h; simpa [red] using h
  | succ n ih =>
    intro e v h
    cases e with
    | var x => simpa [red] using h
    | val t => simpa [red] using h
    | con l es =>
      simp only [red] at h
      split at h
      · rename_i ts hts
        simp only [CExp.inst, instT_node, ev_val] at h
        simp only [CExp.inst, ev_con]
        refine ⟨_, map_sound ih es _ ?_, h⟩
        rw [vals?_inst θ _ ts hts, evs_vals]
      · simp only [CExp.inst, ev_con] at h ⊢
        obtain ⟨ts, h1, h2⟩ := h
        exact ⟨ts, map_sound ih es ts h1, h2⟩
    | call f es =>
      simp only [red] at h
      split at h
      · rename_i ts hts
        have hes : Evs E (es.inst θ) (ts.map (instT θ)) := by
          refine map_sound ih es _ ?_
          rw [vals?_inst θ _ ts hts, evs_vals]
        split at h
        · rename_i g hg
          have hmem := List.mem_of_find?_eq_some hg
          have hp := List.find?_some hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
          have hf := hG g hmem
          simp only [CExp.inst, ev_val] at h
          subst h
          rw [FactOK, app_iff, hp.1, sameL_inst hp.2] at hf
          obtain ⟨d, b, hd, hb, hv⟩ := hf
          simp only [CExp.inst, ev_call]
          exact ⟨_, d, b, hes, hd, hb, hv⟩
        · simp only [CExp.inst, ev_call] at h ⊢
          obtain ⟨us, d, b, h1, h2⟩ := h
          exact ⟨us, d, b, map_sound ih es us h1, h2⟩
      · simp only [CExp.inst, ev_call] at h ⊢
        obtain ⟨us, d, b, h1, h2⟩ := h
        exact ⟨us, d, b, map_sound ih es us h1, h2⟩
    | case e as =>
      have key : ∀ e', red G n e = e' → Ev E ((CExp.case e' as).inst θ) v → Ev E ((CExp.case e as).inst θ) v := by
        rintro _ rfl h
        simp only [CExp.inst, ev_case] at h ⊢
        obtain ⟨t, b, h1, h2⟩ := h
        exact ⟨t, b, ih e t h1, h2⟩
      simp only [red] at h
      split at h
      · rename_i t ht
        split at h
        · rename_i b hb
          refine key _ ht ?_
          simp only [CExp.inst, ev_case, ev_val]
          exact ⟨_, _, rfl, sfirst_inst θ as t b hb, ih b v h⟩
        · exact key _ ht h
      · exact key _ rfl h

/-! ## 残りの式を比べる -/

mutual
theorem pat_same : ∀ p q : Pat, p.same q = true → p = q
  | .wild, .wild, _ => rfl
  | .var x, .var y, h => by simp only [Pat.same, decide_eq_true_eq] at h; rw [h]
  | .con l ps, .con l' qs, h => by
    simp only [Pat.same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, pats_same ps qs h.2]
  | .wild, .var _, h | .wild, .con .., h | .var _, .wild, h | .var _, .con .., h
  | .con .., .wild, h | .con .., .var _, h => by simp [Pat.same] at h
theorem pats_same : ∀ ps qs : List Pat, patsSame ps qs = true → ps = qs
  | [], [], _ => rfl
  | p :: ps, q :: qs, h => by
    simp only [patsSame, Bool.and_eq_true] at h
    rw [pat_same p q h.1, pats_same ps qs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [patsSame] at h
end

mutual
theorem same_inst (θ : Nat → Term) : ∀ e e' : CExp, e.same e' = true → e.inst θ = e'.inst θ
  | .var x, e', h => by
    cases e' <;> simp only [CExp.same, decide_eq_true_eq, reduceCtorEq] at h
    rw [h]
  | .val t, e', h => by
    cases e' <;> simp only [CExp.same, reduceCtorEq] at h
    simp only [CExp.inst, instT_congr h]
  | .con l es, e', h => by
    cases e' <;> simp only [CExp.same, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    simp only [CExp.inst, h.1, sames_inst θ _ _ h.2]
  | .call l es, e', h => by
    cases e' <;> simp only [CExp.same, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    simp only [CExp.inst, h.1, sames_inst θ _ _ h.2]
  | .case e as, e', h => by
    cases e' <;> simp only [CExp.same, Bool.and_eq_true, reduceCtorEq] at h
    simp only [CExp.inst, same_inst θ _ _ h.1, sameA_inst θ _ _ h.2]
theorem sames_inst (θ : Nat → Term) : ∀ e e' : Exps, e.same e' = true → e.inst θ = e'.inst θ
  | .nil, .nil, _ => rfl
  | .cons e es, .cons e' es', h => by
    simp only [Exps.same, Bool.and_eq_true] at h
    simp only [Exps.inst, same_inst θ _ _ h.1, sames_inst θ _ _ h.2]
  | .nil, .cons .., h | .cons .., .nil, h => by simp [Exps.same] at h
theorem sameA_inst (θ : Nat → Term) : ∀ e e' : Arms, e.same e' = true → e.inst θ = e'.inst θ
  | .nil, .nil, _ => rfl
  | .cons p e es, .cons p' e' es', h => by
    simp only [Arms.same, Bool.and_eq_true] at h
    simp only [Arms.inst, pat_same _ _ h.1.1, same_inst θ _ _ h.1.2, sameA_inst θ _ _ h.2]
  | .nil, .cons .., h | .cons .., .nil, h => by simp [Arms.same] at h
end

mutual
theorem inst_comp (m ρ : Nat → Term) : ∀ e : CExp, (e.inst m).inst ρ = e.inst (comp m ρ)
  | .var _ => rfl
  | .val t => by simp [CExp.inst, instT_comp]
  | .con _ es => by simp [CExp.inst, insts_comp m ρ es]
  | .call _ es => by simp [CExp.inst, insts_comp m ρ es]
  | .case e as => by simp [CExp.inst, inst_comp m ρ e, instA_comp m ρ as]
theorem insts_comp (m ρ : Nat → Term) : ∀ e : Exps, (e.inst m).inst ρ = e.inst (comp m ρ)
  | .nil => rfl
  | .cons e es => by simp [Exps.inst, inst_comp m ρ e, insts_comp m ρ es]
theorem instA_comp (m ρ : Nat → Term) : ∀ e : Arms, (e.inst m).inst ρ = e.inst (comp m ρ)
  | .nil => rfl
  | .cons _ e es => by simp [Arms.inst, inst_comp m ρ e, instA_comp m ρ es]
end

mutual
theorem inst_ext {θ θ' : Nat → Term} : ∀ e : CExp, (∀ v ∈ e.tvars, (θ v).strip = (θ' v).strip) → e.inst θ = e.inst θ'
  | .var _, _ => rfl
  | .val t, h => by simp only [CExp.inst, instT_ext t h]
  | .con _ es, h => by simp only [CExp.inst, insts_ext es h]
  | .call _ es, h => by simp only [CExp.inst, insts_ext es h]
  | .case e as, h => by
    simp only [CExp.tvars, List.mem_append] at h
    simp only [CExp.inst, inst_ext e fun v hv => h v (.inl hv), instA_ext as fun v hv => h v (.inr hv)]
theorem insts_ext {θ θ' : Nat → Term} : ∀ e : Exps, (∀ v ∈ e.tvars, (θ v).strip = (θ' v).strip) → e.inst θ = e.inst θ'
  | .nil, _ => rfl
  | .cons e es, h => by
    simp only [Exps.tvars, List.mem_append] at h
    simp only [Exps.inst, inst_ext e fun v hv => h v (.inl hv), insts_ext es fun v hv => h v (.inr hv)]
theorem instA_ext {θ θ' : Nat → Term} : ∀ e : Arms, (∀ v ∈ e.tvars, (θ v).strip = (θ' v).strip) → e.inst θ = e.inst θ'
  | .nil, _ => rfl
  | .cons _ e es, h => by
    simp only [Arms.tvars, List.mem_append] at h
    simp only [Arms.inst, inst_ext e fun v hv => h v (.inl hv), instA_ext es fun v hv => h v (.inr hv)]
end

/-! ## 節と、プログラム -/

/-- `Aux.at` の結果は、入力を合わせる写し `m` での意味の式。 -/
theorem at_eq {a : Aux} {x : Nat → Term} {ts : List Term} {e : CExp} (h : a.at x ts = some e) :
    ∃ m : Nat → Term, e = a.res.inst m ∧ (∀ v, a.has v = false → m v = x v) ∧ ∀ θ, a.args.map (instT (comp m θ)) = ts.map (instT θ) := by
  simp only [Aux.at] at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    refine ⟨_, h.symm, fun v hv => by simp [hv], fun θ => ?_⟩
    rw [← sameL_inst hs, List.map_map]
    apply List.map_congr_left
    intro t _
    exact (instT_sub _ θ t).symm
  · simp at h

/-- ゴール `g` の意味: 関数なら、出力は等式の値。補助の関数なら、残りの式の値。 -/
def Good (E : Eqs) (A : List Aux) (g : Term) : Prop :=
  ∀ f as, g.strip = .node none (.sym f) as →
    (∀ d, E.fn? f = some d → App E f (as.take d.arity) (tupT (as.drop d.arity))) ∧
    (∀ a, aux? A f = some a → ∀ θ : Nat → Term, a.args.map (instT θ) = as.take a.args.length →
      Ev E (a.res.inst θ) (tupT (as.drop a.args.length)))

theorem strip_sub_node {θ : Nat → Term} {sp l} {as : List Term} :
    ((Term.node sp l as).sub θ).strip = .node none l (as.map (instT θ)) := instT_node θ sp l as

theorem facts_ok {E : Eqs} {A : List Aux} {θ : Nat → Term} {body : List Term}
    (h : ∀ b ∈ body, Good E A (b.sub θ)) : ∀ g ∈ body.filterMap (factOf E), FactOK E θ g := by
  intro g hg
  obtain ⟨b, hb, hg⟩ := List.mem_filterMap.1 hg
  unfold factOf at hg
  split at hg
  · rename_i sp f as
    split at hg
    · rename_i d hd
      split at hg
      · simp only [Option.some.injEq] at hg
        subst hg
        have := (h _ hb f _ strip_sub_node).1 d hd
        simpa [FactOK, instT_tup, List.map_take, List.map_drop] using this
      · simp at hg
    · simp at hg
  · simp at hg

theorem end_ok {E : Eqs} {A : List Aux} {θ : Nat → Term} {body : List Term}
    (h : ∀ b ∈ body, Good E A (b.sub θ)) {r : CExp} {os : List Term} (he : endB A body r os = true) :
    Ev E (r.inst θ) (tupT (os.map (instT θ))) := by
  simp only [endB, Bool.or_eq_true, List.any_eq_true] at he
  rcases he with he | ⟨b, hb, he⟩
  · split at he
    · rename_i t
      simp only [CExp.inst, ev_val]
      rw [instT_congr he, instT_tup]
    · simp at he
  · split at he
    · rename_i sp f as
      split at he
      · rename_i a ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨⟨_, ho⟩, he⟩ := he
        split at he
        · rename_i e hat
          obtain ⟨m, rfl, _, hm⟩ := at_eq hat
          have := (h _ hb f _ strip_sub_node).2 a ha (comp m θ) (by rw [hm θ, List.map_take])
          rw [← same_inst θ _ _ he, inst_comp, ← instT_tup, ← instT_congr ho, instT_tup, List.map_drop]
          exact this
        · simp at he
      · simp at he
    · simp at he

/-- 検証器を通った節から導けるゴールは、意味どおり。 -/
theorem check_good {P : Prolog.Program} {E : Eqs} {A : List Aux} (h : checkB P E A = true) {g : Term}
    (hd : Derivable P g) : Good E A g := by
  simp only [checkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hcall, hplain⟩, hA⟩, hP⟩ := h
  simp only [known, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hcall
  induction hd with
  | @step c θ g hc _ hh _ ih =>
    intro f as hg
    have hcl := hP c hc
    rw [← hh] at hg
    unfold clauseB at hcl
    split at hcl
    · rename_i sp f0 as0 heq
      rw [heq, strip_sub_node] at hg
      simp only [Term.node.injEq, Mixfix.Label.sym.injEq, true_and] at hg
      obtain ⟨rfl, rfl⟩ := hg
      -- 節の変数でない番号の値は、何でもよい
      have main : ∀ e os, start E A f0 as0 = some (e, os) → known E A f0 = true →
          ∀ θ' : Nat → Term, (∀ v, v < base → θ' v = θ v) →
          (∀ t ∈ as0, instT θ' t = instT θ t) ∧ Ev E (e.inst θ') (tupT (os.map (instT θ'))) := by
        intro e os hs hk θ' hθ
        simp only [hk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hcl
        obtain ⟨hvars, hcl⟩ := hcl
        have ih' : ∀ b ∈ c.body, Good E A (b.sub θ') := by
          intro b hb
          rw [UDep.Sem.sub_congr b fun v hv => hθ v (hvars b (List.mem_cons_of_mem _ hb) v hv)]
          exact ih b hb
        refine ⟨fun t ht => ?_, red_sound (facts_ok ih') _ e _ (end_ok ih' hcl)⟩
        refine instT_ext t fun v hv => ?_
        have hmem : v ∈ c.head.vars := by rw [heq]; exact UDep.Sem.mem_vars_node.2 ⟨t, ht, hv⟩
        rw [hθ v (hvars c.head (List.mem_cons_self ..) v hmem)]
      have hsome : known E A f0 = true → ∃ e os, start E A f0 as0 = some (e, os) := by
        intro hk
        cases hs : start E A f0 as0 with
        | none => simp [hk, hs] at hcl
        | some r => exact ⟨r.1, r.2, rfl⟩
      constructor
      · intro d hd
        have hk : known E A f0 = true := by simp [known, hd]
        obtain ⟨e, os, hs⟩ := hsome hk
        have hv := (main e os hs hk θ fun _ _ => rfl).2
        simp only [start, hd] at hs
        split at hs
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
          obtain ⟨b, hb, rfl, rfl⟩ := hs
          rw [app_iff]
          refine ⟨d, _, hd, ?_, by rw [← List.map_drop]; exact hv⟩
          have := sfirst_inst θ _ _ _ hb
          rw [plainA_inst θ _ (hplain d (List.mem_of_find?_eq_some hd))] at this
          simpa [inT, instT_node, List.map_take] using this
        · simp at hs
      · intro a ha θ0 hargs
        have hk : known E A f0 = true := by simp [known, ha]
        obtain ⟨e, os, hs⟩ := hsome hk
        -- 落とした変数には、`θ0` の値を入れる
        let θ' : Nat → Term := fun v => if v < base then θ v else θ0 (v - base)
        obtain ⟨hsame, hv⟩ := main e os hs hk θ' fun v hv => by simp [θ', hv]
        have haux := hA a (List.mem_of_find?_eq_some ha)
        simp only [decide_eq_true_eq] at haux
        have hname : a.name = f0 := by simpa using List.find?_some ha
        have hn : E.fn? f0 = none := by
          rw [Eqs.fn?, List.find?_eq_none]
          intro d hd hcon
          apply haux
          rw [hname]
          exact List.mem_map.2 ⟨d, hd, by simpa using hcon⟩
        simp only [start, hn, ha] at hs
        split at hs
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
          obtain ⟨b, hb, rfl, rfl⟩ := hs
          obtain ⟨m, rfl, hx, hm⟩ := at_eq hb
          rw [inst_comp] at hv
          have hd : (as0.drop a.args.length).map (instT θ) = (as0.drop a.args.length).map (instT θ') :=
            List.map_congr_left fun t ht => (hsame t (List.mem_of_mem_drop ht)).symm
          have ht : (as0.take a.args.length).map (instT θ) = (as0.take a.args.length).map (instT θ') :=
            List.map_congr_left fun t ht => (hsame t (List.mem_of_mem_take ht)).symm
          rw [← List.map_drop, hd]
          rw [← List.map_take, ht, ← hm θ', List.map_inj_left] at hargs
          rw [inst_ext a.res (θ' := comp m θ') ?_]
          · exact hv
          · intro v _
            cases hh : a.has v with
            | true =>
              simp only [Aux.has, List.any_eq_true, List.contains_iff_mem] at hh
              obtain ⟨t, ht, hvt⟩ := hh
              exact instT_agree t (hargs t ht) v hvt
            | false =>
              have hb : ¬ v + base < base := by omega
              simp [comp, hx v hh, Term.sub, θ', hb]
        · simp at hs
    · rename_i sp' l as' hne heq
      rw [heq, strip_sub_node] at hg
      simp only [Term.node.injEq, true_and] at hg
      exact absurd hg.1 (hne f)
    · simp at hcl
  | call _ _ =>
    intro f as hg
    simp only [Term.strip, Term.node.injEq, Mixfix.Label.sym.injEq, true_and] at hg
    obtain ⟨rfl, _⟩ := hg
    exact ⟨fun d hd => by simp [hcall.1] at hd, fun a ha => by simp [hcall.2] at ha⟩

/-- 健全性: 節から `f[入力.., 出力..]` が導ければ、出力は、等式で書いた関数 `f` の値である。 -/
theorem check_sound {P : Prolog.Program} {E : Eqs} {A : List Aux} (h : checkB P E A = true)
    {d : FnDef} (hd : E.fn? d.name = some d) {xs ys : List Term} (hx : xs.length = d.arity)
    (hP : Derivable P (.node none (.sym d.name) (xs ++ ys))) :
    App E d.name (xs.map Term.strip) (tupT (ys.map Term.strip)) := by
  have := (check_good h hP d.name _ (by simp [Term.strip]; rfl)).1 d hd
  simpa [List.map_append, List.take_append, List.drop_append, hx] using this

/-! ## 逆向き

検証器だけでは「導ける答えは正しい」までしか言えない（節が足りなくても通る）。型に合う入力に出力があることは、核が
確かめている（`all_valid`）。値は 1 つに決まるので、合わせると、等式の値はいつも導ける。 -/

theorem tupT_inj {as bs : List Term} (hl : as.length = bs.length) (h : tupT as = tupT bs) : as = bs := by
  match as, bs, hl with
  | [], [], _ => rfl
  | [a], [b], _ => simpa [tupT] using h
  | a :: a' :: as, b :: b' :: bs, _ => simpa [tupT] using h

/-- 入力 `xs` が、述語の型 `p` に合う（型の変数の値は `σ`）。入力に関数も、暗黙の引数もない範囲。 -/
structure Typed (env : UDep.Env) (p : UDep.Sig) (σ : Nat → Term) (xs : List Term) : Prop where
  closedσ : ∀ v, UDep.Sem.closed (σ v)
  closed : ∀ x ∈ xs, UDep.Sem.closed x
  length : xs.length = p.ins.length
  binds : ∀ i (h : i < p.ins.length) (h' : i < xs.length), UDep.Sem.binds σ p.ins[i] xs[i]
  mem : ∀ i (h : i < p.ins.length) (h' : i < xs.length), UDep.Sem.Mem env xs[i] (p.ins[i].ty.sub σ)

/-- 翻訳の正しさ: 核と検証器を通った 1 階の関数は、型に合う入力について、
「述語が出力 `ys` を導く」ことと「等式の値が `ys` である」ことが同じ。 -/
theorem value_iff {env : UDep.Env} {P : Prolog.Program} {K : UDep.Sem.KParam} {gs : List UDep.Sem.GroupCert}
    {E : Eqs} {A : List Aux} (hk : UDep.Sem.progB env P K gs = true) (hc : checkB P E A = true)
    {d : FnDef} (hd : E.fn? d.name = some d) {p : UDep.Sig} (hp : p ∈ env.sigs) (hn : p.name = d.name)
    (hi : p.ins.length = d.arity) (ho : p.outs.length = d.outs) (hf : firstOrder p = true)
    {σ : Nat → Term} {xs ys : List Term} (ht : Typed env p σ xs) (hy : ys.length = d.outs) :
    Derivable P (.node none (.sym d.name) (xs ++ ys)) ↔
      App E d.name (xs.map Term.strip) (tupT (ys.map Term.strip)) := by
  constructor
  · exact check_sound hc hd (ht.length.trans hi)
  · intro hv
    simp only [firstOrder, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Option.isNone_iff_eq_none] at hf
    obtain ⟨himpl, hpred⟩ := hf
    have hsem : ∀ i (h : i < p.ins.length), UDep.Sem.semTy p.ins[i] = p.ins[i].ty := by
      intro i h; simp [UDep.Sem.semTy, hpred _ (List.getElem_mem h)]
    obtain ⟨zs, _, hz, _, _, _, _, hD⟩ := UDep.Sem.all_valid gs hk p hp σ xs ht.closedσ ht.closed ht.length ht.binds
      (fun i h h' => by rw [hsem i h]; exact ht.mem i h h') (fun i h => by simp [himpl] at h)
      (fun i h _ pt b hpt => by simp [hpred _ (List.getElem_mem h)] at hpt)
    simp only [himpl, List.map_nil, List.nil_append, hn] at hD
    have := Ev.det hv (check_sound hc hd (ht.length.trans hi) hD)
    have := tupT_inj (by simp [hz, ho, hy]) this
    exact hD.of_strip (by simp [Term.strip, List.map_append, this])

/-- `lfp` が確かめたことから言えること: 核（`progB`）と検証（`Checked.ok`）が通れば、検証した関数 `d` には型 `p` があり、
型に合う入力について、実行する節から導ける出力と、等式の値が一致する。 -/
theorem checked_correct {env : UDep.Env} {P : Prolog.Program} {K : UDep.Sem.KParam} {gs : List UDep.Sem.GroupCert}
    {r : Checked} (hk : UDep.Sem.progB env P K gs = true) (hr : r.ok env P = true)
    {d : FnDef} (hd : r.E.fn? d.name = some d) :
    ∃ p ∈ env.sigs, p.name = d.name ∧ ∀ σ xs ys, Typed env p σ xs → ys.length = d.outs →
      (Derivable P (.node none (.sym d.name) (xs ++ ys)) ↔
        App r.E d.name (xs.map Term.strip) (tupT (ys.map Term.strip))) := by
  simp only [Checked.ok, Bool.and_eq_true, List.all_eq_true] at hr
  have hs := hr.2 d (List.mem_of_find?_eq_some hd)
  simp only [sigB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨p, hp, ⟨⟨hn, hi⟩, ho⟩, hf⟩ := hs
  exact ⟨p, hp, hn, fun σ xs ys ht hy => value_iff hk hr.1 hd hp hn hi ho hf ht hy⟩

/-- 答えは 1 つに決まる（核だけでは言えない）。 -/
theorem answer_unique {P : Prolog.Program} {E : Eqs} {A : List Aux} (hc : checkB P E A = true)
    {d : FnDef} (hd : E.fn? d.name = some d) {xs ys zs : List Term} (hx : xs.length = d.arity)
    (hl : ys.length = zs.length) (hy : Derivable P (.node none (.sym d.name) (xs ++ ys)))
    (hz : Derivable P (.node none (.sym d.name) (xs ++ zs))) : ys.map Term.strip = zs.map Term.strip :=
  tupT_inj (by simp [hl]) (Ev.det (check_sound hc hd hx hy) (check_sound hc hd hx hz))

/-- info: 'Fp.Core.value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_iff

/-- info: 'Fp.Core.checked_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked_correct

end Fp.Core
