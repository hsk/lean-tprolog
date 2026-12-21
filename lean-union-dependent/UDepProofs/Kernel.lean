import UDepProofs.Cover
import UDepProofs.Measure

/-!
# 証明書の検査器の健全性

`UDep/Kernel.lean` の Bool の検査器が `true` なら、宣言的な規則が成り立つ。
-/
namespace UDep.Sem
open Prolog (Term)

theorem subB_sound (env : Env) : ∀ fuel H A B, subB env fuel H A B = true → SubD env H A B
  | 0, _, _, _, h => by simp [subB] at h
  | fuel + 1, H, A, B, h => by
    simp only [subB, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact .refl (same_strip _ _ h)
    · obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true] at hpe
      exact .hyp hp (same_strip _ _ hpe.1) (same_strip _ _ hpe.2)
    · split at h
      · rename_i heq; exact .bot heq
      · rename_i heq
        simp only [Bool.and_eq_true] at h
        exact .unionL heq (subB_sound env fuel _ _ _ h.1) (subB_sound env fuel _ _ _ h.2)
      · rename_i heq
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .interL1 heq (subB_sound env fuel _ _ _ h)
        · exact .interL2 heq (subB_sound env fuel _ _ _ h)
      · rename_i heq; exact .dataL heq (subB_sound env fuel _ _ _ h)
      · simp at h
    · split at h
      · rename_i heq; exact .top heq
      · rename_i heq
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .unionR1 heq (subB_sound env fuel _ _ _ h)
        · exact .unionR2 heq (subB_sound env fuel _ _ _ h)
      · rename_i heq
        simp only [Bool.and_eq_true] at h
        exact .interR heq (subB_sound env fuel _ _ _ h.1) (subB_sound env fuel _ _ _ h.2)
      · rename_i heq
        split at h
        · rename_i heq'; exact .dataR heq' heq (subB_sound env fuel _ _ _ h)
        · simp at h
      · simp at h
    · split at h
      · rename_i l as l' bs heqA heqB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
        exact .con heqA heqB hlen fun i h1 h2 =>
          subB_sound env fuel _ _ _ (all_zip hall i h1 h2)
      · simp at h

theorem hasB_sound (env : Env) : ∀ fuel Δ t T, hasB env fuel Δ t T = true → HasD env Δ t T
  | 0, _, _, _, h => by simp [hasB] at h
  | fuel + 1, Δ, t, T, h => by
    simp only [hasB, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i x
        obtain ⟨e, he, hee⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at hee
        obtain ⟨rfl, hs⟩ := hee
        exact .sub (.var he) (subB_sound env fuel _ _ _ hs)
      · simp at h
    · split at h
      · rename_i heq
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .unionL heq (hasB_sound env fuel _ _ _ h)
        · exact .unionR heq (hasB_sound env fuel _ _ _ h)
      · rename_i heq
        simp only [Bool.and_eq_true] at h
        exact .inter heq (hasB_sound env fuel _ _ _ h.1) (hasB_sound env fuel _ _ _ h.2)
      · rename_i heq; exact .top heq
      · rename_i heq; exact .data heq (hasB_sound env fuel _ _ _ h)
      · rename_i heq
        split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
          exact .con heq hlen fun i h1 h2 => hasB_sound env fuel _ _ _ (all_zip hall i h1 h2)
        · simp at h
      · rename_i f us heq
        split at h
        · rename_i sp c args
          split at h
          · rename_i k hk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨hf, hlen⟩, hil⟩, hres⟩, hexp⟩, himp⟩ := h
            have hkm : k ∈ env.ktors := List.mem_of_find?_eq_some hk
            have hkn : k.name = c := by
              have := List.find?_some hk
              simpa using this
            subst hkn
            refine .rule (σ := implσ k args) heq hkm hf hlen hil ?_ (same_strip _ _ hres) ?_ ?_
            · intro i hi hi'
              simp [implσ, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            · intro i hi hi'
              have := all_zip hexp i (by simp; omega) (by simp; omega)
              simpa [List.getElem_drop, List.getElem_map] using hasB_sound env fuel _ _ _ this
            · intro i hi hi' hi''
              have := all_zip himp i (by simp; omega) (by simp; omega)
              simpa [List.getElem_take, List.getElem_map] using hasB_sound env fuel _ _ _ this
          · simp at h
        · simp at h
      · simp at h

theorem unifyB_sound : ∀ fuel eqs,
    (∀ s, unifyB fuel eqs = .ok s → MGU eqs s) ∧ (unifyB fuel eqs = .clash → Clash eqs)
  | 0, _ => by simp [unifyB]
  | _ + 1, [] => by
    refine ⟨fun s h => ?_, fun h => ?_⟩
    · simp only [unifyB, URes.ok.injEq] at h; subst h; exact .nil
    · simp [unifyB] at h
  | fuel + 1, (a, b) :: eqs => by
    have ihd := unifyB_sound fuel eqs
    by_cases hab : a.same b = true
    · simp only [unifyB, hab, if_true]
      exact ⟨fun s h => .delete (same_strip _ _ hab) (ihd.1 s h), fun h => .skip (ihd.2 h)⟩
    · have elimCase : ∀ (x : Nat) (t : Term) (r : URes),
          r = (match unifyB fuel (mapEqs (sing x t) eqs) with
            | .ok s => .ok fun v => (sing x t v).sub s
            | r => r) →
          (∀ s, r = .ok s → MGU ((.var x, t) :: eqs) s) ∧ (r = .clash → Clash ((.var x, t) :: eqs)) := by
        intro x t r hr
        have ih := unifyB_sound fuel (mapEqs (sing x t) eqs)
        subst hr
        cases hu : unifyB fuel (mapEqs (sing x t) eqs) with
        | ok s' =>
          refine ⟨fun s h => ?_, fun h => by simp at h⟩
          simp only [URes.ok.injEq] at h
          subst h
          exact .elim (ih.1 s' hu)
        | clash => exact ⟨fun s h => by simp at h, fun _ => .elim (ih.2 hu)⟩
        | fail => simp
      cases a with
      | var x =>
        have := elimCase x b _ rfl
        cases b <;> (rw [unifyB, if_neg hab]; exact this)
      | node sp l as =>
        cases b with
        | var x =>
          have := elimCase x (.node sp l as) _ rfl
          simp only [unifyB, hab, Bool.false_eq_true, if_false]
          exact ⟨fun s h => .swap (this.1 s h), fun h => .swap (this.2 h)⟩
        | node sp' l' bs =>
          have ih := unifyB_sound fuel (as.zip bs ++ eqs)
          simp only [unifyB, hab, Bool.false_eq_true, if_false]
          split
          · rename_i hc
            obtain ⟨rfl, hlen⟩ := hc
            exact ⟨fun s h => .decompose hlen (ih.1 s h), fun h => .decompose hlen (ih.2 h)⟩
          · rename_i hc
            refine ⟨fun s h => by simp at h, fun _ => .label ?_⟩
            by_cases hl : l = l'
            · exact .inr fun hlen => hc ⟨hl, hlen⟩
            · exact .inl hl

theorem detB_sound {D : List Nat} {t : Term} (h : detB D t = true) : Det D t :=
  det_of_vars fun v hv => by
    simp only [detB, List.all_eq_true] at h
    simpa using h v hv

theorem wfcB_sound {D : List Nat} {Γ : List (Nat × Term)} (h : wfcB D Γ = true) : WFC D Γ := by
  intro x A hm
  simp only [wfcB, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h _ hm
  exact ⟨by simpa using h1, detB_sound h2⟩

theorem all_zip' {α β : Type} {xs : List α} {ys : List β} {p : α × β → Bool}
    (h : (xs.zip ys).all p = true) (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length) :
    p (xs[i], ys[i]) = true := by
  rw [List.all_eq_true] at h
  have hi : i < (xs.zip ys).length := by simp [List.length_zip]; omega
  have := h _ (List.getElem_mem hi)
  simpa [List.getElem_zip] using this

theorem lookup_mem {β : Type} {l : List (Nat × β)} {v : Nat} {t : β} (h : l.lookup v = some t) :
    (v, t) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.lookup] at h
    by_cases hv : v = a
    · subst hv; simp at h; subst h; exact .head _
    · have : (v == a) = false := by simpa using hv
      rw [this] at h
      exact .tail _ (ih h)

theorem binds_of_bindsAll {ρ : Nat → Term} {as : List Arg} {ts : List Term}
    (h : bindsAll ρ as ts = true) :
    ∀ i (h1 : i < as.length) (h2 : i < ts.length), binds ρ as[i] ts[i] := by
  intro i h1 h2 b hb
  have := all_zip' h i h1 h2
  simp only [hb] at this
  exact same_strip _ _ this

/-! ## 網羅の木 -/

theorem covBrs_spec {env : Env} {hs K f x A} :
    ∀ (brs : List CovCert) D qs Δ, covB.covBrs env hs K f x A brs D qs Δ = true →
    ∀ b ∈ brs, ∃ n zs ws c, b = .branch n zs ws c ∧ ∃ k, env.ktor? n = some k ∧
      symName k.result = some f ∧ zs.length = k.nall ∧ ws.length = k.args.length ∧
      (zs ++ ws).Nodup ∧ (∀ y ∈ zs ++ ws, y ∉ D) ∧
      (unifyB K.ufuel (famEq k zs A) = .clash ∨ ∃ s, unifyB K.ufuel (famEq k zs A) = .ok s ∧
        (refutedB env K.fuel s (famCtx k zs ws Δ) = true ∨
        covB env hs K c (zs ++ ws ++ D) ((qs.map (·.sub (sing x (famNode k zs ws)))).map (·.sub s))
          (mapCtxR s (famCtx k zs ws Δ)) = true))
  | [], _, _, _, _ => by simp
  | .branch n zs ws c :: rest, D, qs, Δ, h => by
    simp only [covB.covBrs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · refine ⟨n, zs, ws, c, rfl, ?_⟩
      split at h1
      · rename_i k hk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h1
        obtain ⟨⟨⟨⟨⟨hf, hzl⟩, hwl⟩, hnd⟩, hfr⟩, hu⟩ := h1
        refine ⟨k, hk, hf, hzl, hwl, hnd, fun y hy => ?_, ?_⟩
        · have := hfr y hy
          simpa using this
        · split at hu
          · rename_i hcl; exact .inl hcl
          · rename_i s hs; exact .inr ⟨s, hs, by simpa only [Bool.or_eq_true] using hu⟩
          · simp at hu
      · simp at h1
    · exact covBrs_spec rest D qs Δ h2 b hb
  | .leaf .. :: _, _, _, _, h => by simp [covB.covBrs] at h
  | .union .. :: _, _, _, _, h => by simp [covB.covBrs] at h
  | .inter .. :: _, _, _, _, h => by simp [covB.covBrs] at h
  | .data .. :: _, _, _, _, h => by simp [covB.covBrs] at h
  | .bot .. :: _, _, _, _, h => by simp [covB.covBrs] at h
  | .con .. :: _, _, _, _, h => by simp [covB.covBrs] at h
  | .fam .. :: _, _, _, _, h => by simp [covB.covBrs] at h

theorem covB_sound {env : Env} (hwfk : WFK env) {hs K} :
    (c : CovCert) → ∀ D qs Δ, covB env hs K c D qs Δ = true → CovD env hs D qs Δ
  | .leaf ci sl, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i hΓ0 hget
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      exact .leaf (s := ofListVar sl) (List.mem_of_getElem? hget) (sameList_strip _ _ h1)
        fun y B hy => hasB_sound env _ _ _ _ (h2 (y, B) hy)
    · simp at h
  | .union i c1 c2, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i x A hget
      split at h
      · rename_i A1 A2 hsA
        simp only [Bool.and_eq_true] at h
        exact .union (List.mem_of_getElem? hget) hsA (covB_sound hwfk c1 _ _ _ h.1)
          (covB_sound hwfk c2 _ _ _ h.2)
      · simp at h
    · simp at h
  | .inter i c, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i x A hget
      split at h
      · rename_i A1 A2 hsA
        exact .inter (List.mem_of_getElem? hget) hsA (covB_sound hwfk c _ _ _ h)
      · simp at h
    · simp at h
  | .data i c, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i x A hget
      split at h
      · rename_i d us hsA
        exact .data (List.mem_of_getElem? hget) hsA (covB_sound hwfk c _ _ _ h)
      · simp at h
    · simp at h
  | .bot i, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i x A hget
      split at h
      · rename_i hsA
        exact .bot (List.mem_of_getElem? hget) hsA
      · simp at h
    · simp at h
  | .con i ys c, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i x A hget
      split at h
      · rename_i l Ts hsA
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨hlen, hnd⟩, hfr⟩, hc⟩ := h
        exact .con (List.mem_of_getElem? hget) hsA hlen hnd (fun y hy => by simpa using hfr y hy)
          (covB_sound hwfk c _ _ _ hc)
      · simp at h
    · simp at h
  | .fam i brs, D, qs, Δ, h => by
    simp only [covB] at h
    split at h
    · rename_i x A hget
      split at h
      · rename_i f us hsA
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
          List.any_eq_true, beq_iff_eq] at h
        obtain ⟨hcov, hbrs⟩ := h
        have spec := covBrs_spec brs D qs Δ hbrs
        let br : Ktor → Option CovCert := fun k => brs.find? (·.name? == some k.name)
        let zsF : Ktor → List Nat := fun k => match br k with | some (.branch _ zs _ _) => zs | _ => []
        let wsF : Ktor → List Nat := fun k => match br k with | some (.branch _ _ ws _) => ws | _ => []
        let sF : Ktor → Nat → Term := fun k =>
          match unifyB K.ufuel (famEq k (zsF k) A) with | .ok s => s | _ => .var
        -- 規則 k の枝
        have hbr : ∀ k ∈ env.ktors, symName k.result = some f →
            ∃ zs ws c, br k = some (.branch k.name zs ws c) ∧ .branch k.name zs ws c ∈ brs ∧
              zs.length = k.nall ∧ ws.length = k.args.length ∧ (zs ++ ws).Nodup ∧
              (∀ y ∈ zs ++ ws, y ∉ D) ∧
              (unifyB K.ufuel (famEq k zs A) = .clash ∨ ∃ s, unifyB K.ufuel (famEq k zs A) = .ok s ∧
                (refutedB env K.fuel s (famCtx k zs ws Δ) = true ∨
                covB env hs K c (zs ++ ws ++ D)
                  ((qs.map (·.sub (sing x (famNode k zs ws)))).map (·.sub s))
                  (mapCtxR s (famCtx k zs ws Δ)) = true)) := by
          intro k hk hf
          rcases hcov k hk with hne | hany
          · exact absurd hf hne
          obtain ⟨b0, hb0, hn0⟩ := hany
          cases hfind : br k with
          | none =>
            have := List.find?_eq_none.1 hfind b0 hb0
            simp [hn0] at this
          | some b =>
            have hbm : b ∈ brs := List.mem_of_find?_eq_some hfind
            have hbn : b.name? = some k.name := by
              have := List.find?_some hfind
              simpa using this
            obtain ⟨n, zs, ws, c, rfl, k', hk', hf', hzl, hwl, hnd, hfr, hu⟩ := spec b hbm
            simp only [CovCert.name?, Option.some.injEq] at hbn
            subst hbn
            have hk'm : k' ∈ env.ktors := List.mem_of_find?_eq_some hk'
            have hk'n : k'.name = k.name := by
              have := List.find?_some hk'
              simpa using this
            have := hwfk.2 k' hk'm k hk hk'n
            subst this
            exact ⟨zs, ws, c, rfl, hbm, hzl, hwl, hnd, hfr, hu⟩
        refine .fam zsF wsF sF (List.mem_of_getElem? hget) hsA ?_ ?_
        · intro k hk hf
          obtain ⟨zs, ws, c, hb, _, hzl, hwl, hnd, hfr, hu⟩ := hbr k hk hf
          have ez : zsF k = zs := by simp only [zsF, hb]
          have ew : wsF k = ws := by simp only [wsF, hb]
          rw [ez, ew]
          refine ⟨hzl, hwl, hnd, hfr, ?_⟩
          rcases hu with hu | ⟨s, hu, _⟩
          · exact .inl ((unifyB_sound _ _).2 hu)
          · refine .inr ?_
            have es : sF k = s := by simp only [sF, ez, hu]
            rw [es]
            exact (unifyB_sound _ _).1 s hu
        · intro k hk hf hnc hnr
          obtain ⟨zs, ws, c, hb, hbm, hzl, hwl, hnd, hfr, hu⟩ := hbr k hk hf
          have ez : zsF k = zs := by simp only [zsF, hb]
          have ew : wsF k = ws := by simp only [wsF, hb]
          rw [ez] at hnc
          rw [ez, ew]
          rcases hu with hu | ⟨s, hu, hc⟩
          · exact absurd ((unifyB_sound _ _).2 hu) hnc
          · have es : sF k = s := by simp only [sF, ez, hu]
            rw [es] at hnr ⊢
            rw [ez, ew] at hnr
            rcases hc with hr | hc
            · exact absurd ⟨K.fuel, hr⟩ hnr
            have : sizeOf c < sizeOf (CovCert.fam i brs) := by
              have h1 := List.sizeOf_lt_of_mem hbm
              simp only [CovCert.branch.sizeOf_spec] at h1
              simp only [CovCert.fam.sizeOf_spec]
              omega
            exact covB_sound hwfk c _ _ _ hc
      · simp at h
    · simp at h
  | .branch .., _, _, _, h => by simp [covB] at h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [CovCert.fam.sizeOf_spec, CovCert.union.sizeOf_spec, CovCert.inter.sizeOf_spec, CovCert.data.sizeOf_spec, CovCert.con.sizeOf_spec] at *)
  all_goals omega

/-! ## 本体と節 -/

theorem det_ofListTop {D : List Nat} {l : List (Nat × Term)} {outs : List Arg}
    (h : l.all (fun e => !nonOut outs e.1 || detB D e.2) = true) :
    ∀ v, (outs.all fun a => a.binder != some v) = true → Det D (ofListTop l v) := by
  intro v hv
  simp only [ofListTop]
  cases hl : l.lookup v with
  | none => exact Det.top
  | some t =>
    have hm := lookup_mem hl
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h _ hm with h | h
    · simp only [nonOut] at h; rw [hv] at h; simp at h
    · exact detB_sound h

theorem bindOkB_sound {f : Sig} {τ : Nat → Term} {fa sa : Arg} (h : bindOkB f τ fa sa = true) :
    ∀ v, fa.binder = some v → v ∉ fTyVars f ∨ ∃ x, sa.binder = some x ∧ τ v = .var x := by
  intro v hv
  simp only [bindOkB, hv, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · left
    intro hm
    have : (tyVarsB f).contains v = true := List.contains_iff_mem.2 (by simpa [fTyVars, tyVarsB] using hm)
    rw [this] at h; cases h
  · right
    cases hsa : sa.binder with
    | none => simp [hsa] at h
    | some x =>
      simp only [hsa] at h
      exact ⟨x, rfl, strip_eq_var (same_strip _ _ h)⟩

theorem ofListVar_cases (l : List (Nat × Term)) (v : Nat) :
    ofListVar l v = .var v ∨ (v, ofListVar l v) ∈ l := by
  simp only [ofListVar]
  cases hl : l.lookup v with
  | none => left; rfl
  | some t => right; exact lookup_mem hl

theorem predMatchB_sound {pf ps : PredTy} {τ κ : Nat → Term} (h : predMatchB pf ps τ κ = true) :
    PredMatch pf ps τ κ := by
  simp only [predMatchB, foB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hff, hfs⟩, hlf⟩, hls⟩, hbf⟩, hbs⟩, hil⟩, hol⟩, hti⟩, hto⟩ := h
  refine ⟨hff, hfs, hlf, hls, hbf, hbs, hil, hol, fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
  · exact same_strip _ _ (all_zip' (p := fun (c, d) => (c.2.sub τ).same (d.2.sub κ))
      (List.all_eq_true.2 hti) j h1 h2)
  · exact same_strip _ _ (all_zip' (p := fun (c, d) => (c.2.sub τ).same (d.2.sub κ))
      (List.all_eq_true.2 hto) j h1 h2)

theorem simB_sound {env : Env} {fuel : Nat} {f s : Sig} {τ : Nat → Term} {κl : List (Nat × Term)} {k : Nat}
    (h : simB env fuel f s τ κl k = true) : Simulates env f s τ (ofListVar κl) k := by
  simp only [simB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hil, hol⟩, hcap⟩, hin⟩, hout⟩, hκl⟩, hind⟩, hond⟩, hfr⟩ := h
  have hcap' : ∀ i (h1 : i < k) (h2 : i < f.ins.length), (match predTy? f.ins[i].ty with
      | some pt => (predOuter pt).all fun v => !(f.ins.map (·.binder)).contains (some v)
      | none => true) = true ∧
      (match f.ins[i].binder with
        | some v => !(tyVarsB f).contains v
        | none => true) = true := by
    intro i h1 h2
    have := List.all_eq_true.1 hcap f.ins[i] (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    rw [Bool.and_eq_true] at this
    exact this
  have hin' := fun i (h1 : k + i < f.ins.length) h2 => by
    have := all_zip' hin i (by simp; omega) h2
    simpa only [List.getElem_drop] using this
  have hout' := fun i h1 h2 => all_zip' hout i h1 h2
  simp only [Bool.and_eq_true] at hin' hout'
  refine {
    inLen := hil, outLen := hol
    capPred := fun i h1 h2 pt hp v hv hm => by
      have := (hcap' i h1 h2).1
      rw [hp, List.all_eq_true] at this
      have := this v hv
      rw [List.contains_iff_mem.2 hm] at this
      cases this
    capBind := fun i h1 h2 v hv => by
      have := (hcap' i h1 h2).2
      rw [hv] at this
      simp only [Bool.not_eq_true'] at this
      intro hm
      have : (tyVarsB f).contains v = true := List.contains_iff_mem.2 (by simpa [fTyVars, tyVarsB] using hm)
      simp_all
    inTy := fun i h1 h2 hpf => by
      have := (hin' i h1 h2).1
      unfold inOkB at this
      rw [hpf] at this
      cases hps : predTy? s.ins[i].ty with
      | none => rw [hps] at this; exact ⟨rfl, subB_sound env _ _ _ _ this⟩
      | some _ => rw [hps] at this; cases this
    inPred := fun i h1 h2 pf hpf => by
      have := (hin' i h1 h2).1
      unfold inOkB at this
      rw [hpf] at this
      cases hps : predTy? s.ins[i].ty with
      | none => rw [hps] at this; cases this
      | some ps =>
        rw [hps, Bool.and_eq_true] at this
        obtain ⟨hu, hm⟩ := this
        cases hb : s.ins[i].binder with
        | none => rw [hb] at hu; cases hu
        | some u =>
          simp only [hb] at hu
          refine ⟨ps, u, rfl, rfl, fun hm' => ?_, predMatchB_sound hm⟩
          simp only [List.contains_iff_mem.2 hm'] at hu; cases hu
    outTy := fun i h1 h2 => subB_sound env _ _ _ _ (hout' i h1 h2).1
    inBind := fun i h1 h2 => bindOkB_sound (hin' i h1 h2).2
    outBind := fun i h1 h2 => bindOkB_sound (hout' i h1 h2).2
    inNd := hind, outNd := hond
    kap := ?_
    fresh := ?_ }
  · intro v
    rcases ofListVar_cases κl v with he | hm
    · exact .inl he
    · simp only [List.all_eq_true, Bool.and_eq_true] at hκl
      obtain ⟨h1, h2⟩ := hκl _ hm
      exact .inr ⟨List.all_eq_true.2 h1, fun u hu => List.all_eq_true.2 (h2 u hu)⟩
  intro v hv ho x hx
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfr
  rcases hfr v (by simpa [fTyVars, tyVarsB] using hv) with h | h
  · rw [ho] at h; cases h
  · exact List.all_eq_true.2 (h x hx)

/-- 判断の型に入る値の索引は、規則の結論の索引の型に入る。 -/
theorem mem_index {env : Env} (hwf : WF env) (hwfk : WFK env) {x : Term} {sp : Option Mixfix.Span}
    {fm : String} {us : List Term}
    (hm : Mem env x (.node sp (.sym fm) us)) (hnd : env.datas.find? (·.name == fm) = none)
    (hfam : env.fams.any (·.name == fm) = true) {j : Nat} (hj : j < us.length) {A : Term} (hA : closed A)
    (hI : ∀ kt ∈ env.ktors, symName kt.result = some fm → kt.nall = kt.nimpl ∧
      ∃ sp' rs r, kt.result = .node sp' (.sym fm) rs ∧ rs[j]? = some r ∧ HasD env (implCtx kt) r A) :
    Mem env us[j] A := by
  have hs : shape env (.node sp (.sym fm) us) = .fam fm us := by
    cases us with
    | nil => simp at hj
    | cons u us' => simp [shape, hnd, hfam]
  obtain ⟨k, σ, sp1, args, rfl, hk, hf, hlen, hil, hσ, hres, _, himpl⟩ := mem_fam_inv hm hs
  obtain ⟨hna, sp', rs, r, hr, hrj, hd⟩ := hI k hk hf
  obtain ⟨_, hresv, _, himplv⟩ := hwfk.1 k hk
  let σ' : Nat → Term := fun v => if v < k.nimpl then args.getD v top else top
  have hargm : ∀ v (hv : v < k.nimpl), Mem env (args[v]'(by omega)) (k.implTypes[v]'(by omega) |>.sub σ) :=
    fun v hv => himpl v hv (by omega) (by omega)
  have hσ'v : ∀ v (hv : v < k.nimpl), σ' v = args[v]'(by omega) := by
    intro v hv
    simp [σ', hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : v < args.length)]
  have hσ'c : ∀ v, closed (σ' v) := by
    intro v
    by_cases hv : v < k.nimpl
    · rw [hσ'v v hv]; exact (hargm v hv).closed
    · simp only [σ', hv, if_false]; exact top_closed
  have hag : ∀ v, v < k.nimpl → (σ v).strip = (σ' v).strip := by
    intro v hv
    rw [hσ'v v hv]; exact hσ v hv (by omega)
  have hsat : Sat env σ' (implCtx k) := by
    intro y B hyB
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hyB
    simp only [implCtx, List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [implCtx, List.length_zip, List.length_range] at hi
    have hi1 : i < k.nimpl := by omega
    rw [hσ'v i hi1]
    refine (hargm i hi1).of_stripT ?_
    apply sub_strip_congr
    intro v hv
    exact hag v (by have := himplv _ (List.getElem_mem _) v hv; omega)
  have h1 := hasD_sound hwf hσ'c hsat hd
  rw [sub_closed _ hA] at h1
  have hrv : ∀ v ∈ r.vars, v < k.nimpl := by
    intro v hv
    apply hresv
    rw [hr]
    simp only [Term.vars, List.mem_flatMap]
    exact ⟨⟨r, List.mem_of_getElem? hrj⟩, by simp, hv⟩
  have hr1 : (r.sub σ).strip = (r.sub σ').strip := sub_strip_congr r fun v hv => hag v (hrv v hv)
  rw [hr] at hres
  simp only [Term.sub, Term.strip, Term.node.injEq, List.map_map, true_and] at hres
  have hl := congrArg (fun l => l[j]?) hres
  simp only [List.getElem?_map, hrj, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq,
    Function.comp_apply] at hl
  exact h1.of_strip (by rw [← hr1, hl])

theorem implTypedB_sound {env : Env} (hwf : WF env) (hwfk : WFK env) {fuel : Nat} {f : Sig}
    (h : implTypedB env fuel f = true) : ImplTyped env f := by
  intro σ xs hσc hlen hmem i hi hi'
  have := all_zip' h i hi hi'
  simp only [Bool.and_eq_true, List.any_eq_true] at this
  obtain ⟨hA, a, ha, hnp, hm⟩ := this
  obtain ⟨i', hi'', rfl⟩ := List.getElem_of_mem ha
  split at hm
  · rename_i sp fm us hty
    obtain ⟨j, hjr, hj⟩ := List.any_eq_true.1 hm
    simp only [Bool.and_eq_true] at hj
    obtain ⟨hw, hidx⟩ := hj
    have hjl : j < us.length := by simpa using hjr
    have huj : us[j] = .var f.impl[i] := by
      rw [List.getElem?_eq_getElem hjl] at hw
      split at hw
      · rename_i w hw'
        simp only [Option.some.injEq] at hw'
        simp only [beq_iff_eq] at hw
        rw [hw', hw]
      · simp at hw
    have hm1 := hmem i' hi'' (by omega)
    rw [semTy_eq (Option.isNone_iff_eq_none.1 hnp), hty] at hm1
    simp only [Term.sub] at hm1
    simp only [idxTypedB, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at hidx
    obtain ⟨⟨hnd, hfam⟩, hkt⟩ := hidx
    have := mem_index hwf hwfk hm1 hnd hfam (j := j) (by simpa using hjl) hA ?_
    · simp only [List.getElem_map, huj, Term.sub] at this
      rwa [sub_closed _ hA]
    intro kt hkt' hsym
    rcases hkt kt hkt' with h | h
    · exact absurd hsym h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hna, hres⟩ := h
    refine ⟨hna, ?_⟩
    split at hres
    · rename_i sp' fm' rs hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hres
      obtain ⟨rfl, hres⟩ := hres
      split at hres
      · rename_i r hrj
        exact ⟨sp', rs, r, hr, hrj, hasB_sound env _ _ _ _ hres⟩
      · simp at hres
    · simp at hres
  · simp at hm

theorem wrapperB_sound {P : Prolog.Program} {f : Sig} (h : wrapperB P f = true) : Wrapper P f := by
  simp only [wrapperB, List.any_eq_true] at h
  obtain ⟨c, hc, hm⟩ := h
  split at hm
  · rename_i g hb
    simp only [Bool.and_eq_true] at hm
    exact ⟨c, hc, same_strip _ _ hm.1, by rw [hb]; simp [same_strip _ _ hm.2]⟩
  · simp at hm

theorem vars_closed : (t : Term) → closed t → ∀ u, u ∉ t.vars
  | .var x, h, _ => by simp [closed, Term.ground] at h
  | .node sp l as, h, u => by
    simp only [closed, Term.ground, List.all_eq_true] at h
    simp only [Term.vars, List.mem_flatMap, not_exists, not_and]
    intro ⟨a, ha⟩ _
    exact vars_closed a (h ⟨a, ha⟩ (by simp)) u

theorem kapOkB_sound {b : Nat} {pt : PredTy} {κl : List (Nat × Term)} {ρ : Nat → Term}
    (h : kapOkB b pt κl ρ = true) : KapOK b pt (ofListVar κl) ρ extη := by
  intro v hne
  rcases ofListVar_cases κl v with he | hm
  · exact absurd he hne
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, fun u hu => ?_, same_strip _ _ h3⟩
  rcases h2 u hu with h | h
  · exact .inl h
  · right; intro hm'
    have : (predVars b pt).contains u = true := List.contains_iff_mem.2 hm'
    rw [this] at h; cases h

theorem passParB_sound {env : Env} {P : Prolog.Program} {others : List Sig} {Γ : List (Nat × Term)}
    {pars : List (Nat × PredTy)} {ρh ρ : Nat → Term} {b : Nat} {pt : PredTy} {t : Term}
    {τ : Nat → Term} {fuel : Nat} (h : passParB env fuel pars ρh ρ b pt t τ = true) :
    PassA env P others pars ρh Γ t b pt ρ := by
  simp only [passParB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨b', pt'⟩, hm, ⟨⟨⟨⟨⟨hs, hsim⟩, hk⟩, hτ⟩, hnb⟩, hall⟩⟩ := h
  have notin : ∀ {x : Option Nat} {l : List (Option Nat)}, l.contains x = false → x ∉ l := by
    intro x l h hm
    rw [List.contains_iff_mem.2 hm] at h; cases h
  refine .par b' pt' τ _ _ hm (same_strip _ _ hs) (simB_sound hsim) (strip_eq_var (same_strip _ _ hτ))
    (notin hnb) (fun v hv => ?_) (kapOkB_sound hk)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hall v hv
  refine ⟨notin h1, fun u hu => ?_, same_strip _ _ h3⟩
  have := h2 u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
  rcases this with h | h
  · exact .inl h
  · right; intro hm'
    have : (predVars b pt).contains u = true := List.contains_iff_mem.2 hm'
    rw [this] at h; cases h

theorem passArgB_sound {env : Env} (hwf : WF env) (hwfk : WFK env) {P : Prolog.Program} {K : KParam}
    {others : List Sig} {pars : List (Nat × PredTy)} {ρh : Nat → Term} {Γ : List (Nat × Term)} :
    ∀ n t b pt ρ w, passArgB env P K others pars ρh Γ n t b pt ρ w = true →
      PassA env P others pars ρh Γ t b pt ρ
  | 0, _, _, _, _, _, h => by simp [passArgB] at h
  | n + 1, t, b, pt, ρ, w, h => by
    simp only [passArgB, Bool.or_eq_true] at h
    rcases h with hnm | hpp
    · split at hnm
      · rename_i sp nm cs
        split at hnm
        · rename_i f hf
          have hfm := List.mem_of_find?_eq_some hf
          have hfn : f.name = nm := by simpa using List.find?_some hf
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hnm
          obtain ⟨⟨⟨⟨hsim, hk⟩, hit⟩, hw⟩, hcs⟩ := hnm
          refine .named f _ _ _ cs hfm (simB_sound hsim) (implTypedB_sound hwf hwfk hit)
            (hw.imp id wrapperB_sound) (kapOkB_sound hk) (by simp [Term.strip, hfn]) ?_ ?_ ?_
          · intro j h1 h2 hp
            have := all_zip' hcs j h1 h2
            simp only [hp, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              List.contains_iff_mem] at this
            refine ⟨fun v hv u hu => ?_, hasB_sound env _ _ _ _ this.2⟩
            rcases this.1 v hv u hu with h | h
            · exact .inl h
            · right; intro hm'
              have : (predVars b pt).contains u = true := List.contains_iff_mem.2 hm'
              rw [this] at h; cases h
          · intro j h1 h2 ptj bj hp hb v hv u hu
            have := all_zip' hcs j h1 h2
            simp only [hp, hb, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              List.contains_iff_mem] at this
            rcases this.1 v hv u hu with h | h
            · exact .inl h
            · right; intro hm'
              have : (predVars b pt).contains u = true := List.contains_iff_mem.2 hm'
              rw [this] at h; cases h
          · intro j h1 h2 ptj bj hp hb
            have := all_zip' hcs j h1 h2
            simp only [hp, hb, Bool.and_eq_true] at this
            exact passArgB_sound hwf hwfk n _ _ _ _ _ this.2
        · simp at hnm
      · simp at hnm
    · exact passParB_sound hpp

theorem bodyB_sound {env : Env} {sigs : List Sig}
    {callOk : Nat → List Term → (Nat → Term) → List (Nat × PassW) → List (Nat × Term) → Bool}
    {K : KParam} {sigs' : List Sig} {Calls : Sig → List Term → (Nat → Term) → List (Nat × Term) → Prop}
    (hcall : ∀ qi q ins ρ w Γ, sigs[qi]? = some q → callOk qi ins ρ w Γ = true →
      q ∈ sigs' ∧ Calls q ins ρ Γ) :
    ∀ D Γ gs gcs D' Γ', bodyB env sigs callOk K D Γ gs gcs = some (D', Γ') →
      BodyD env sigs' Calls D Γ gs D' Γ'
  | D, Γ, [], [], D', Γ', h => by
    simp only [bodyB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | D, Γ, g :: gs, gc :: gcs, D', Γ', h => by
    simp only [bodyB] at h
    split at h
    · rename_i q sp l args hq
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hsame⟩, hil⟩, hol⟩, hbi⟩, hbo⟩, hti⟩, htimpl⟩, hdi⟩, hdimpl⟩, hdρ⟩,
          hnd⟩, hfr⟩ := hc
        obtain ⟨hq', hc'⟩ := hcall _ _ _ _ _ _ hq hok
        refine .call hq' hc' hil hol (binds_of_bindsAll hbi) ?_ ?_ ?_ (fun t ht => detB_sound (hdi t ht))
          (fun v hv => detB_sound (hdimpl v hv)) (det_ofListTop (by simpa using hdρ)) hnd
          (fun y hy => by simpa using hfr y hy) (bodyB_sound hcall _ _ gs gcs D' Γ' h)
          (same_strip _ _ hsame)
        · intro i h1 h2
          have := binds_of_bindsAll hbo i h1 (by simp; omega)
          simpa using this
        · intro i h1 h2
          have := all_zip' (List.all_eq_true.2 hti) i h1 h2
          exact hasB_sound env _ _ _ _ this
        · intro i h1 h2
          have := all_zip' (List.all_eq_true.2 htimpl) i h1 h2
          exact hasB_sound env _ _ _ _ this
      · simp at h
    · simp at h
  | _, _, [], _ :: _, _, _, h => by simp [bodyB] at h
  | _, _, _ :: _, [], _, _, h => by simp [bodyB] at h

/-- 証明書から作る、節の場合。 -/
def toCase (P : Prolog.Program) (p : Sig) (cc : CaseCert) : CaseOf :=
  let c := P[cc.ci]?.getD default
  { c, D0 := cc.D0, ρ := ofListTop cc.ρ, ins := headIns p c, outs := headOuts p c, Γ0 := cc.Γ0 }

theorem headIns_strip {p : Sig} {c : Prolog.Clause} {ρ : Nat → Term} :
    c.head.same (.node none (.sym p.name) (p.impl.map ρ ++ headIns p c ++ headOuts p c)) = true →
    c.head.strip = (Term.node none (.sym p.name) (p.impl.map ρ ++ headIns p c ++ headOuts p c)).strip :=
  same_strip _ _

/-- 群 `grp`（述語の番号と測る位置と順位）の、述語と測り方の組。 -/
def grpG (sigs : List Sig) (grp : List (Nat × Nat × Nat)) : List (Sig × (List Term → Nat)) :=
  grp.filterMap fun e => sigs[e.1]?.map fun q => (q, rankAt grp.length e.2.1 e.2.2)

/-- 前の群の述語。 -/
def doneSigs (sigs : List Sig) (done : List Nat) : List Sig := done.filterMap (sigs[·]?)

theorem caseB_sound {env : Env} {P : Prolog.Program} {sigs : List Sig} {done : List Nat}
    {grp : List (Nat × Nat × Nat)} {self j r : Nat} {V : List Nat}
    {K : KParam} {cc : CaseCert} {p : Sig} (hwf : WF env) (hwfk : WFK env) (hp : sigs[self]? = some p)
    (h : caseB env P sigs done grp self j r V K cc = true) :
    let cl := toCase P p cc
    cl.c ∈ P ∧ (∀ t ∈ cl.ins, Det cl.D0 t) ∧ (∀ v ∈ V, Det cl.D0 (cl.ρ v)) ∧
      cl.ins.length = p.ins.length ∧
      (∀ i (h : i < p.ins.length) (h' : i < cl.ins.length), binds cl.ρ p.ins[i] cl.ins[i]) ∧
      WFC cl.D0 cl.Γ0 ∧
      ClauseD env ((grpG sigs grp).map (·.1) ++ doneSigs sigs done ++ parSigs p)
        (CallsP env P (grpG sigs grp) (doneSigs sigs done) (sigPars p) (rankAt grp.length j r) cl.ins cl.ρ) p cl.c cl.D0
        cl.Γ0 cl.ρ cl.ins cl.outs := by
  cases hc : P[cc.ci]? with
  | none => simp [caseB, hp, hc] at h
  | some c =>
    simp only [caseB, hp, hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsame, hil⟩, hol⟩, hbi⟩, hbo⟩, hdi⟩, hdv⟩, hwfc⟩, hbody⟩ := h
    have hcc : P[cc.ci]?.getD default = c := by rw [hc]; rfl
    simp only [toCase, hcc]
    split at hbody
    · rename_i D' Γ' hb
      have hcall0 : ∀ qi q ins ρ', (sigs ++ parSigs p)[qi]? = some q →
          callOkB done grp j r (headIns p c) (ofListTop cc.ρ) sigs.length (sigPars p) qi ins ρ' = true →
          q ∈ (grpG sigs grp).map (·.1) ++ doneSigs sigs done ++ parSigs p ∧
            CallsG (grpG sigs grp) (doneSigs sigs done) (sigPars p) (rankAt grp.length j r) (headIns p c)
              (ofListTop cc.ρ) q ins ρ' := by
        intro qi q ins ρ' hq hok
        simp only [callOkB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem] at hok
        rcases hok with ⟨hlt, hok⟩ | ⟨hge, hpar⟩
        · rw [List.getElem?_append_left hlt] at hq
          rcases hok with hd | hg
          · have hm : q ∈ doneSigs sigs done := List.mem_filterMap.2 ⟨qi, hd, hq⟩
            exact ⟨List.mem_append_left _ (List.mem_append_right _ hm), .inl hm⟩
          · split at hg
            · rename_i jq rq hl
              have hG : (q, rankAt grp.length jq rq) ∈ grpG sigs grp :=
                List.mem_filterMap.2 ⟨(qi, jq, rq), lookup_mem hl, by simp [hq]⟩
              refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hG, rfl⟩)), ?_⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
              obtain ⟨hR, hg⟩ := hg
              split at hg
              · rename_i a hh ha hh'
                obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha
                obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hh'
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
                exact callsG_of_rank hG hj hj' hR hg
              · simp at hg
            · simp at hg
        · rw [List.getElem?_append_right hge] at hq
          split at hpar
          · rename_i b pt he
            have hmem : (b, pt) ∈ sigPars p := List.mem_of_getElem? he
            have hq' : q = predSig b pt := by
              simp only [parSigs, List.getElem?_map, he, Option.map_some, Option.some.injEq] at hq
              exact hq.symm
            subst hq'
            refine ⟨List.mem_append_right _ (List.mem_map.2 ⟨_, hmem, rfl⟩), .inr (.inr ⟨b, pt, hmem, rfl, ?_⟩)⟩
            intro v hv
            simp only [List.all_eq_true] at hpar
            exact same_strip _ _ (hpar v hv)
          · simp at hpar
      have hcall : ∀ qi q ins ρ' w Γ1, (sigs ++ parSigs p)[qi]? = some q →
          (callOkB done grp j r (headIns p c) (ofListTop cc.ρ) sigs.length (sigPars p) qi ins ρ' &&
            passB env P K (sigs ++ parSigs p) (doneSigs sigs done) (sigPars p) self (ofListTop cc.ρ) qi ins ρ' w
              Γ1) = true →
          q ∈ (grpG sigs grp).map (·.1) ++ doneSigs sigs done ++ parSigs p ∧
            CallsP env P (grpG sigs grp) (doneSigs sigs done) (sigPars p) (rankAt grp.length j r) (headIns p c)
              (ofListTop cc.ρ) q ins ρ' Γ1 := by
        intro qi q ins ρ' w Γ1 hq hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hm, hcg⟩ := hcall0 qi q ins ρ' hq hok.1
        refine ⟨hm, hcg, ?_⟩
        have hpb := hok.2
        simp only [passB, hq] at hpb
        intro i hi hi' pt b hpt hb
        have := all_zip' hpb i hi hi'
        simp only [hpt, hb, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
        rcases this with ⟨⟨rfl, hs⟩, ho⟩ | hpa
        rotate_left
        · right
          exact passArgB_sound hwf hwfk _ _ _ _ _ _ hpa
        left
        have hself : qi < sigs.length := (List.getElem?_eq_some_iff.1 hp).1
        rw [List.getElem?_append_left hself, hp, Option.some.injEq] at hq
        subst hq
        exact ⟨sigPars_mem hi hpt hb, same_strip _ _ hs, fun v hv => same_strip _ _ (ho v hv)⟩
      refine ⟨List.mem_of_getElem? hc, fun t ht => detB_sound (hdi t ht),
        fun v hv => detB_sound (hdv v hv), hil, binds_of_bindsAll hbi, wfcB_sound hwfc, ?_⟩
      exact {
        head := same_strip _ _ hsame
        body := ⟨D', Γ', bodyB_sound hcall _ _ _ _ _ _ hb, fun i h1 h2 => by
          have := all_zip' hbody i h1 h2
          exact hasB_sound env _ _ _ _ this⟩
        outLen := hol
        outBinds := fun i h1 h2 => binds_of_bindsAll hbo i h1 h2 }
    · simp at hbody

/-! ## 述語 -/

/-- 証明書の検査器が通せば、述語は群の中で `Covered` である。 -/
theorem predB_sound {env : Env} (hwf : WF env) (hwfk : WFK env) {P : Prolog.Program}
    {sigs : List Sig} {done : List Nat} {grp : List (Nat × Nat × Nat)} {self : Nat} {K : KParam}
    {pc : PredCert} {p : Sig}
    (hp : sigs[self]? = some p) (h : predB env P sigs done grp self K pc = true) :
    Covered env P (grpG sigs grp) (doneSigs sigs done) p (rankAt grp.length pc.j pc.r) := by
  simp only [predB, hp, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hV, himplV⟩, houtV⟩, hins⟩, hinb⟩, himplT⟩, hpar⟩, hcases⟩, hcov⟩ := h
  refine covered_of_cover hwf hwfk p (grpG sigs grp) (doneSigs sigs done) (rankAt grp.length pc.j pc.r) pc.V
    (fun v hv => by simpa [nonOut] using hV v hv)
    (fun v hv => by simpa using himplV v hv)
    (fun a ha v hv => by
      have := houtV a ha v hv
      simp only [Bool.or_eq_true, Bool.not_eq_true', nonOut] at this
      rcases this with h | h
      · exact .inl (by simpa using h)
      · exact .inr h)
    (fun a ha v hv => by simpa using hins a ha v hv)
    (fun i hi => by
      have := hinb _ (List.getElem_mem hi)
      split at this
      · rename_i b hb; exact ⟨b, hb, by simpa using this⟩
      · simp at this)
    (fun a ha v hv => by simpa using himplT a ha v hv)
    (fun e he => by
      have := hpar e he
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at this
      exact ⟨this.1, this.2⟩)
    (pc.cases.map (toCase P p))
    (fun cl hcl => by
      obtain ⟨cc, hcc, rfl⟩ := List.mem_map.1 hcl
      exact caseB_sound hwf hwfk hp (hcases cc hcc))
    ?_
  have e : ((pc.cases.map (toCase P p)).map fun cl => (pc.V.map cl.ρ, cl.Γ0)) =
      pc.cases.map fun cc => (pc.V.map (ofListTop cc.ρ), cc.Γ0) := by
    simp [List.map_map, toCase]
  rw [e]
  exact covB_sound hwfk _ _ _ _ hcov

/-- 群を前から順に: 前の群の述語が証明なら、この群とその後の群の述語も証明である。 -/
theorem go_valid {env : Env} (hwf : WF env) (hwfk : WFK env) {P : Prolog.Program} {K : KParam} :
    ∀ (gs : List GroupCert) (done : List Nat),
      (∀ i ∈ done, ∀ q, env.sigs[i]? = some q → Valid env P q) →
      progB.go env P K done gs = true →
      ∀ g ∈ gs, ∀ e ∈ g, ∀ q, env.sigs[e.1]? = some q → Valid env P q
  | [], _, _, _ => by simp
  | g :: rest, done, hdone, h => by
    simp only [progB.go, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hg, hrest⟩ := h
    have hG : ∀ pm ∈ grpG env.sigs g.grp, Valid env P pm.1 := by
      refine valid_of_group hwf _ (doneSigs env.sigs done) ?_ ?_ ?_
      · intro q hq
        obtain ⟨i, hi, hq⟩ := List.mem_filterMap.1 hq
        exact hdone i hi q hq
      · intro pm hpm
        obtain ⟨e, _, he⟩ := List.mem_filterMap.1 hpm
        cases hs : env.sigs[e.1]? with
        | none => simp [hs] at he
        | some q =>
          simp only [hs, Option.map_some, Option.some.injEq] at he
          subst he
          exact rankAt_strip _ e.2.1 e.2.2
      · intro pm hpm
        obtain ⟨e, he, hpe⟩ := List.mem_filterMap.1 hpm
        obtain ⟨⟨i, pc⟩, hipc, rfl⟩ := List.mem_map.1 he
        cases hs : env.sigs[i]? with
        | none => simp [hs] at hpe
        | some q =>
          simp only [hs, Option.map_some, Option.some.injEq] at hpe
          subst hpe
          exact predB_sound hwf hwfk hs (hg _ hipc)
    have hnew : ∀ e ∈ g, ∀ q, env.sigs[e.1]? = some q → Valid env P q := by
      intro ⟨i, pc⟩ he q hq
      refine hG (q, rankAt g.grp.length pc.j pc.r)
        (List.mem_filterMap.2 ⟨(i, pc.j, pc.r), List.mem_map.2 ⟨_, he, rfl⟩, ?_⟩)
      simp [hq]
    intro g' hg' e he q hq
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact hnew e he q hq
    · refine go_valid hwf hwfk rest _ ?_ hrest g' hg' e he q hq
      intro i hi q hq
      rcases List.mem_append.1 hi with hi | hi
      · exact hdone i hi q hq
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
        exact hnew e he q hq

/-- プログラム全体: 環境の検査と、群の列の証明書が通れば、すべての述語は証明である。 -/
theorem all_valid {env : Env} {P : Prolog.Program} {K : KParam} (gs : List GroupCert)
    (h : progB env P K gs = true) : ∀ p ∈ env.sigs, Valid env P p := by
  simp only [progB, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hwfB, hgo⟩, hcover⟩ := h
  obtain ⟨hwf, hwfk⟩ := wfB_sound hwfB
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨g, hg, e, he, rfl⟩ := hcover i hi
  exact go_valid hwf hwfk gs [] (by simp) hgo g hg e he _ (List.getElem?_eq_getElem hi)

/-- info: 'UDep.Sem.all_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all_valid

end UDep.Sem
