import MercuryProofs.Unify

/-!
# 照合と本体の健全性

`wellFormed` な節（レジスタは 1 度だけ置かれ、置かれた後に読まれる）が答えを出したら、終わった時のレジスタの値の下で、
頭の形は入力の値に等しく、本体の命令はどれも成り立つ。
-/
namespace PrologMercury
open Sem

theorem evalE_congr {σ τ : Env} {K} (h : ∀ r ∈ K, τ r = σ r) : (e : Exp) → readsE K e = true → evalE τ e = evalE σ e
  | .reg r, e => by simp [readsE] at e; simpa [evalE] using h r e
  | .const v, _ => by simp [evalE]
  | .fn f es, e => by
    simp only [readsE, Array.all_eq_true_iff_forall_mem] at e
    simp only [evalE, V.mk.injEq, true_and]
    exact Array.map_congr_left fun a ha => evalE_congr h a (e ⟨a, ha⟩ (Array.mem_attach _ _))
termination_by e => sizeOf e
decreasing_by have := Array.sizeOf_lt_of_mem ha; simp only [Exp.fn.sizeOf_spec]; omega

theorem evalA_congr {σ τ : Env} {K} (h : ∀ r ∈ K, τ r = σ r) : (a : AExp) → readsA K a = true → evalA τ a = evalA σ a
  | .num _, _ => rfl
  | .reg r, e => by simp [readsA] at e; simp only [evalA, h r e]
  | .neg a, e => by simp only [evalA, evalA_congr h a (by simpa [readsA] using e)]
  | .bin _ a b, e => by
    simp [readsA] at e
    simp only [evalA, evalA_congr h a e.1, evalA_congr h b e.2]

/-- 値の並びの `k` 番目。 -/
abbrev nth (vs : List V) (k : Nat) : V := vs.getD k default

mutual
theorem matchP_sound : (p : Pat) → ∀ {σ v τ K K'}, knownP K p = some K' → matchP σ v p = some τ →
    (∀ r ∈ K, r ∈ K') ∧ (∀ r ∈ K, τ r = σ r) ∧ ∀ τ' : Env, (∀ r ∈ K', τ' r = τ r) → evalP τ' p = v
  | .bind r, σ, v, τ, K, K', k, m => by
    simp only [knownP] at k; split at k
    · cases k
    · rename_i nk; cases k; simp only [matchP] at m; cases m
      refine ⟨fun x hx => by simp [hx], fun x hx => ?_, fun τ' h => ?_⟩
      · simp only [Env.set]; split
        · rename_i e; subst e; exact absurd hx nk
        · rfl
      · simp [evalP, h r (by simp), Env.set]
  | .test r, σ, v, τ, K, K', k, m => by
    simp only [knownP] at k; split at k
    · rename_i hk; cases k; simp only [matchP] at m; split at m
      · rename_i e; cases m; exact ⟨fun _ h => h, fun _ _ => rfl, fun τ' h => by simp [evalP, h r hk, e]⟩
      · cases m
    · cases k
  | .int n, σ, v, τ, K, K', k, m => by
    simp only [knownP] at k; cases k; simp only [matchP] at m; split at m
    · rename_i e; cases m; exact ⟨fun _ h => h, fun _ _ => rfl, fun τ' _ => by simp [evalP, e]⟩
    · cases m
  | .fn f ⟨ps⟩, σ, .int _, τ, K, K', k, m => by simp [matchP] at m
  | .fn f ⟨ps⟩, σ, .mk g as, τ, K, K', k, m => by
    simp only [knownP] at k; simp only [matchP] at m; split at m
    · rename_i e
      obtain ⟨h1, h2, h3⟩ := matchPs_sound ps k m
      refine ⟨h1, h2, fun τ' h => ?_⟩
      simp only [evalP, e.1, V.mk.injEq, true_and]
      apply Array.ext'
      simp only [List.map_toArray]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map]
      cases hp : ps[i]? with
      | none =>
        have : ps.length ≤ i := List.getElem?_eq_none_iff.1 hp
        have : as.toList.length ≤ i := by simp only [Array.length_toList]; omega
        simp [List.getElem?_eq_none this]
      | some p =>
        have hi : i < ps.length := (List.getElem?_eq_some_iff.1 hp).1
        have hi' : i < as.toList.length := by simp only [Array.length_toList]; omega
        have := h3 τ' h i p hp
        simp only [Option.map_some, this, nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    · cases m
theorem matchPs_sound : (ps : List Pat) → ∀ {σ vs τ K K'}, knownPs K ps = some K' → matchPs σ vs ps = some τ →
    (∀ r ∈ K, r ∈ K') ∧ (∀ r ∈ K, τ r = σ r) ∧ ∀ τ' : Env, (∀ r ∈ K', τ' r = τ r) →
      ∀ k p, ps[k]? = some p → evalP τ' p = nth vs k
  | [], σ, vs, τ, K, K', k, m => by
    simp only [knownPs] at k; cases k; simp only [matchPs] at m; cases m
    exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ i p h => by simp at h⟩
  | p :: ps, σ, vs, τ, K, K', k, m => by
    simp only [knownPs] at k; simp only [matchPs] at m
    obtain ⟨K1, k1, k2⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨σ1, m1, m2⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨a1, a2, a3⟩ := matchP_sound p k1 m1
    obtain ⟨b1, b2, b3⟩ := matchPs_sound ps k2 m2
    refine ⟨fun r h => b1 r (a1 r h), fun r h => (b2 r (a1 r h)).trans (a2 r h), fun τ' h i q hq => ?_⟩
    cases i with
    | zero =>
      simp at hq; subst hq
      rw [a3 τ' fun r hr => (h r (b1 r hr)).trans (b2 r hr)]
      cases vs <;> simp [nth]
    | succ i =>
      rw [b3 τ' h i q (by simpa using hq)]
      cases vs <;> simp [nth]
end

/-- 値の並び `chain` の答えは、どれかの続きの答え。 -/
theorem chain_mem {f : α → Res β} : ∀ {as st x}, x ∈ (chain f as st).ans → ∃ a ∈ as, x ∈ (f a).ans
  | [], st, x, h => by simp [chain] at h
  | a :: as, st, x, h => by
    simp only [chain] at h
    split at h
    · simp only [List.mem_append] at h
      rcases h with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨b, hb, h⟩ := chain_mem h; exact ⟨b, by simp [hb], h⟩
    · exact ⟨a, by simp, h⟩

/-- 命令が、レジスタの値 `τ` の下で成り立つ。使うものだけを述べる。 -/
def HoldsI (callee : Callee) (τ : Env) : Instr → Prop
  | .call p is os => ∃ ans ∈ (callee p (is.toList.map (evalE τ))).ans,
      ∀ k o, os.toList[k]? = some o → evalP τ o = nth ans k
  | .eq e p => evalE τ e = evalP τ p
  | .cmp o a b => ∃ x y, evalA τ a = some x ∧ evalA τ b = some y ∧ o.run x y = true
  | .fail => False
  | _ => True

theorem ofOption_ok {o : Option Env} {τ} (h : Step.ofOption o = .ok τ) : o = some τ := by
  cases o <;> simp [Step.ofOption] at h; rw [h]

/-- 呼び出しでも `!` でもない命令の 1 歩。 -/
theorem step_sound {callee σ σ1 K K1} : ∀ {i : Instr}, knownI K i = some K1 → step σ i = .ok σ1 →
    (∀ r ∈ K, r ∈ K1) ∧ (∀ r ∈ K, σ1 r = σ r) ∧ ∀ τ : Env, (∀ r ∈ K1, τ r = σ1 r) → HoldsI callee τ i
  | .call .., _, s => by simp [step] at s
  | .cut, _, s => by simp [step] at s
  | .fail, _, s => by simp [step] at s
  | .eq e p, k, s => by
    simp only [knownI] at k; split at k
    · rename_i re
      obtain ⟨h1, h2, h3⟩ := matchP_sound p k (ofOption_ok s)
      refine ⟨h1, h2, fun τ h => ?_⟩
      simp only [HoldsI]
      rw [h3 τ h, evalE_congr (fun r hr => (h r (h1 r hr)).trans (h2 r hr)) e re]
    · cases k
  | .arith a p, k, s => by
    simp only [knownI] at k; split at k
    · simp only [step] at s; split at s
      · obtain ⟨h1, h2, _⟩ := matchP_sound p k (ofOption_ok s); exact ⟨h1, h2, fun _ _ => trivial⟩
      · cases s
    · cases k
  | .cmp o a b, k, s => by
    simp only [knownI] at k; split at k
    · rename_i r; cases k; simp at r
      simp only [step] at s; split at s
      · rename_i x y hx hy; split at s
        · rename_i hr; cases s
          refine ⟨fun _ h => h, fun _ _ => rfl, fun τ h => ⟨x, y, ?_, ?_, hr⟩⟩
          · rw [evalA_congr h a r.1, hx]
          · rw [evalA_congr h b r.2, hy]
        · cases s
      · cases s
    · cases k
  | .neq a b, k, s => by
    simp only [knownI] at k; split at k
    · cases k; simp only [step] at s; split at s <;> cases s
      exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ => trivial⟩
    · cases k
  | .isInt e, k, s => by
    simp only [knownI] at k; split at k
    · cases k; simp only [step] at s; split at s <;> cases s
      exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ => trivial⟩
    · cases k
  | .isAtom e, k, s => by
    simp only [knownI] at k; split at k
    · cases k; simp only [step] at s; split at s <;> cases s
      exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ => trivial⟩
    · cases k

theorem body_sound {callee} : ∀ {is σ τ K K'}, knownIs K is = some K' → τ ∈ (body callee is σ).ans →
    (∀ r ∈ K, τ r = σ r) ∧ ∀ i ∈ is, HoldsI callee τ i
  | [], σ, τ, K, K', _, h => by simp [body] at h; subst h; simp
  | i :: is, σ, τ, K, K', k, h => by
    simp only [knownIs] at k
    obtain ⟨K1, k1, k2⟩ := Option.bind_eq_some_iff.1 k
    -- 次の様子 `σ1` から続きが答えを出し、`σ1` で決まったことから命令が成り立つ
    have next : ∀ σ1, (∀ r ∈ K, r ∈ K1) → (∀ r ∈ K, σ1 r = σ r) →
        (∀ τ : Env, (∀ r ∈ K1, τ r = σ1 r) → HoldsI callee τ i) → τ ∈ (body callee is σ1).ans →
        (∀ r ∈ K, τ r = σ r) ∧ ∀ j ∈ i :: is, HoldsI callee τ j := by
      intro σ1 h1 h2 h3 h4
      obtain ⟨g1, g2⟩ := body_sound k2 h4
      refine ⟨fun r hr => (g1 r (h1 r hr)).trans (h2 r hr), fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with e | hj
      · subst e; exact h3 τ g1
      · exact g2 j hj
    simp only [body] at h
    split at h
    · rename_i p ins outs
      simp only [knownI] at k1; split at k1
      · rename_i re
        obtain ⟨os, hos, hx⟩ := chain_mem h
        split at hx
        · rename_i σ1 hm
          obtain ⟨h1, h2, h3⟩ := matchPs_sound _ k1 hm
          refine next σ1 h1 h2 (fun τ hτ => ⟨os, ?_, h3 τ hτ⟩) hx
          have : ins.toList.map (evalE τ) = ins.toList.map (evalE σ) :=
            List.map_congr_left fun e he =>
              evalE_congr (fun r hr => (hτ r (h1 r hr)).trans (h2 r hr)) e (List.all_eq_true.1 re e he)
          rw [this]; exact hos
        · simp at hx
      · cases k1
    · simp only [knownI] at k1; cases k1
      exact next σ (fun _ h => h) (fun _ _ => rfl) (fun _ _ => trivial) h
    · split at h
      · rename_i σ1 hs
        obtain ⟨h1, h2, h3⟩ := step_sound (callee := callee) k1 hs
        exact next σ1 h1 h2 h3 h
      · simp at h
      · simp at h

theorem head_sound {args} : ∀ {hs : List (Nat × Pat)} {σ τ K K'}, knownPs K (hs.map (·.2)) = some K' →
    headMatch args hs σ = some τ → (∀ r ∈ K, r ∈ K') ∧ (∀ r ∈ K, τ r = σ r) ∧
      ∀ τ' : Env, (∀ r ∈ K', τ' r = τ r) → ∀ jp ∈ hs, args[jp.1]? = some (evalP τ' jp.2)
  | [], σ, τ, K, K', k, m => by
    simp [knownPs] at k; subst k; simp [headMatch] at m; subst m
    exact ⟨fun _ h => h, fun _ _ => rfl, by simp⟩
  | (j, p) :: hs, σ, τ, K, K', k, m => by
    simp only [List.map_cons, knownPs] at k; simp only [headMatch] at m
    obtain ⟨K1, k1, k2⟩ := Option.bind_eq_some_iff.1 k
    split at m
    · rename_i v hv
      obtain ⟨σ1, m1, m2⟩ := Option.bind_eq_some_iff.1 m
      obtain ⟨a1, a2, a3⟩ := matchP_sound p k1 m1
      obtain ⟨b1, b2, b3⟩ := head_sound k2 m2
      refine ⟨fun r h => b1 r (a1 r h), fun r h => (b2 r (a1 r h)).trans (a2 r h), fun τ' h jp hjp => ?_⟩
      rcases List.mem_cons.1 hjp with e | hjp
      · subst e; rw [hv, a3 τ' fun r hr => (h r (b1 r hr)).trans (b2 r hr)]
      · exact b3 τ' h jp hjp
    · cases m

/-- 節の頭が入力 `args` に合い、本体がどれも成り立つ。 -/
structure Fires (callee : Callee) (args : List V) (c : Code) (τ : Env) : Prop where
  head : ∀ jp ∈ c.head.toList, args[jp.1]? = some (evalP τ jp.2)
  body : ∀ i ∈ c.body.toList, HoldsI callee τ i

theorem clause_sound {callee args c} (wf : wellFormed c = true) (h : (clause callee args c).ans ≠ []) :
    ∃ τ, Fires callee args c τ := by
  simp only [wellFormed, Option.isSome_iff_exists] at wf
  obtain ⟨K, wf⟩ := wf
  obtain ⟨K1, k1, k2⟩ := Option.bind_eq_some_iff.1 wf
  simp only [clause] at h
  split at h
  · exact absurd rfl h
  · rename_i σ hσ
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    simp only [List.mem_map] at hx
    obtain ⟨τ, hτ, _⟩ := hx
    obtain ⟨_, _, a3⟩ := head_sound k1 hσ
    obtain ⟨b1, b2⟩ := body_sound k2 hτ
    exact ⟨τ, a3 τ b1, b2⟩

end PrologMercury
