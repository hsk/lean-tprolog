import UDep.Answer
import UDepProofs.Pattern
import UDepProofs.Clause
import UDepProofs.MemB

/-! # 再検査を通った答えは正しい

実行系については何も仮定しない。 -/
namespace UDep.Sem
open Prolog (Term)

theorem isFam_iff {env : Env} {T : Term} : isFam env T = true ↔ ∃ f us, shape env T = .fam f us := by
  unfold isFam
  cases shape env T <;> simp

/-- 判断の形は、変数の置き換えで変わらない。 -/
theorem isFam_sub {env : Env} {T : Term} (σ : Nat → Term) (h : isFam env T = true) :
    isFam env (T.sub σ) = true := by
  obtain ⟨f, us, hs⟩ := isFam_iff.1 h
  exact isFam_iff.2 ⟨f, us.map (·.sub σ), by rw [shape_subst_of hs (by simp)]; rfl⟩

theorem addArg_sub {env : Env} {T : Term} (σ : Nat → Term) (h : isFam env T = true) (d : Term) :
    (addArg T d).sub σ = addArg (T.sub σ) (d.sub σ) := by
  cases T with
  | var x => simp [isFam, shape] at h
  | node sp l as => simp [addArg, Term.sub]

theorem addArg_strip {T T' d d' : Term} (h : T.strip = T'.strip) (hd : d.strip = d'.strip) :
    (addArg T d).strip = (addArg T' d').strip := by
  cases T <;> cases T' <;> simp_all [addArg, Term.strip]

/-- 規則の節を写す値: 暗黙の引数と導出は項から、型の引数は `top`。 -/
def ruleθ (k : Ktor) (args : List Term) (v : Nat) : Term :=
  if v < k.nimpl then args.getD v top
  else if v < k.nall then top
  else args.getD (k.nimpl + (v - k.nall)) top

theorem ruleθ_d (k : Ktor) (args : List Term) (j : Nat) (h : k.nimpl ≤ k.nall) :
    ruleθ k args (k.nall + j) = args.getD (k.nimpl + j) top := by
  have n1 : ¬ k.nall + j < k.nimpl := by omega
  have n2 : ¬ k.nall + j < k.nall := by omega
  have n3 : k.nall + j - k.nall = j := by omega
  rw [ruleθ, if_neg n1, if_neg n2, n3]

theorem ruleClause_eq (k : Ktor) : ruleClause k =
    { name := k.name,
      head := addArg k.result (.node none (.sym k.name)
        ((List.range k.nimpl).map Term.var ++ (List.range k.args.length).map fun j => Term.var (k.nall + j))),
      body := (k.args.zip ((List.range k.args.length).map fun j => Term.var (k.nall + j))).map
        fun (a, d) => addArg a d,
      nvars := k.nall + k.args.length } := by
  unfold ruleClause
  rfl

/-- `memB` が通した導出 `d` の判断 `J` は、規則の節だけから導ける。 -/
theorem memB_derivable {env : Env} {P : Prolog.Program} (hwf : wfB env = true) (hr : rulesB env = true)
    (hP : ∀ k ∈ env.ktors, ruleClause k ∈ P) :
    ∀ fuel d J, memB env fuel d J = true → isFam env J = true → Derivable P (addArg J d) := by
  intro fuel
  induction fuel with
  | zero => intro d J h; simp [memB] at h
  | succ fuel ih =>
    intro d J h hJ
    have hcl : closed d := (memB_sound env _ _ _ h).closed
    obtain ⟨f, us, hs⟩ := isFam_iff.1 hJ
    unfold memB at h
    simp only [hs] at h
    split at h
    · rename_i sp c args
      split at h
      · simp at h
      · rename_i k hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨hf, hlen⟩, hil⟩, hres⟩, hargs⟩, himpl⟩ := h
        have hmem : k ∈ env.ktors := List.mem_of_find?_eq_some hk
        have hname : k.name = c := by simpa using List.find?_some hk
        subst hname
        obtain ⟨h0, h1, h2, h3⟩ := (wfB_sound hwf).2.1 k hmem
        have hac : ∀ x ∈ args, closed x := by
          simpa [closed, Term.ground] using hcl
        have hget : ∀ i, closed (args.getD i top) := by
          intro i
          rw [List.getD_eq_getElem?_getD]
          rcases hi : args[i]? with _ | x
          · exact top_closed
          · exact hac x (List.mem_of_getElem? hi)
        have hfam : ∀ a ∈ k.args, isFam env a = true := by
          have := hr
          simp only [rulesB, List.all_eq_true] at this
          exact this k hmem
        have hθ : ∀ t : Term, (∀ v ∈ t.vars, v < k.nimpl) →
            t.sub (ruleθ k args) = t.sub (fun i => if i < k.nimpl then args.getD i top else top) := by
          intro t ht
          apply sub_congr
          intro v hv
          simp [ruleθ, ht v hv]
        refine .step (θ := ruleθ k args) (hP k hmem) ?_ ?_ ?_
        · intro v
          unfold ruleθ
          split
          · exact hget _
          · split
            · exact top_closed
            · exact hget _
        · rw [ruleClause_eq]
          have hsub : ∀ d, (addArg k.result d).sub (ruleθ k args) =
              addArg (k.result.sub (ruleθ k args)) (d.sub (ruleθ k args)) := by
            intro d
            cases hkr : k.result with
            | var x => simp [hkr, symName] at hf
            | node sp l as => simp [addArg, Term.sub]
          simp only [hsub]
          apply addArg_strip
          · rw [hθ _ h1]; exact same_strip _ _ hres
          · simp only [Term.sub, Term.strip]
            congr 1
            apply List.ext_getElem
            · simp [hlen]
            · intro i i1 i2
              simp only [List.length_map, List.length_append, List.length_range] at i1 i2
              simp only [List.getElem_map]
              congr 1
              by_cases hi : i < k.nimpl
              · rw [List.getElem_append_left (by simpa using hi)]
                simp [Term.sub, ruleθ, hi, List.getD_eq_getElem?_getD, i2]
              · rw [List.getElem_append_right (by simpa using hi)]
                have e : k.nimpl + (i - k.nimpl) = i := by omega
                simp [Term.sub, ruleθ_d k args _ h0, e, List.getD_eq_getElem?_getD, i2]
        · rw [ruleClause_eq]
          intro b hb
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
          simp only [List.length_map, List.length_zip, List.length_range, Nat.min_self] at hi
          simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
          have hai : k.args[i] ∈ k.args := List.getElem_mem hi
          rw [addArg_sub _ (hfam _ hai)]
          have hv : (Term.var (k.nall + i)).sub (ruleθ k args) = args[k.nimpl + i]'(by omega) := by
            have n2 : k.nimpl + i < args.length := by omega
            simp [Term.sub, ruleθ_d k args _ h0, List.getD_eq_getElem?_getD, n2]
          rw [hv, hθ _ (h2 _ hai)]
          refine ih _ _ ?_ (isFam_sub _ (hfam _ hai))
          have := all_zip hargs i (by simp; omega) (by simp; omega)
          simpa [List.getElem_drop] using this
    · simp at h

theorem Claim.ok_of_verdict {env : Env} {c : Claim} {lim : Nat} (h : c.verdict env lim = .ok) :
    ∃ fuel, c.ok env fuel = true := by
  unfold Claim.verdict at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i h'; exact ⟨_, h'⟩
      · simp at h

/-- 再検査を通った答えの項は、型に入る（導出なら、その判断の導出の木である）。 -/
theorem verdict_sound {env : Env} {c : Claim} {lim : Nat} (h : c.verdict env lim = .ok) :
    Mem env c.term c.type := by
  obtain ⟨fuel, h⟩ := Claim.ok_of_verdict h
  simp only [Claim.ok, Bool.and_eq_true] at h
  exact memB_sound env fuel _ _ h.1

/-- 再検査を通った判断は、プログラムの規則から導ける。どの実行系が出した答えかによらない。 -/
theorem verdict_derivable {env : Env} {P : Prolog.Program} {c : Claim} {lim : Nat}
    (hwf : wfB env = true) (hr : rulesB env = true) (hP : ∀ k ∈ env.ktors, ruleClause k ∈ P)
    (hj : c.judg = true) (h : c.verdict env lim = .ok) : Derivable P (addArg c.type c.term) := by
  obtain ⟨fuel, h⟩ := Claim.ok_of_verdict h
  simp only [Claim.ok, hj, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact memB_derivable hwf hr hP fuel _ _ h.1 h.2

/-- info: 'UDep.Sem.verdict_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verdict_sound

/-- info: 'UDep.Sem.verdict_derivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verdict_derivable

end UDep.Sem
