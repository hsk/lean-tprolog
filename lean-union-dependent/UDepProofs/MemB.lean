import UDep.Sem

/-! # `memB` は `Mem` に対して正しい

`memB env fuel t T = true` なら `Mem env t T`。テストで使う近似が、物差しの定義より広くないこと。 -/
namespace UDep.Sem
open Prolog (Term)

mutual
theorem same_strip : (a b : Term) → a.same b = true → a.strip = b.strip
  | .var n, .var m, h => by
    simp [Term.same] at h; subst h; rfl
  | .node _ l as, .node _ l' bs, h => by
    simp only [Term.same, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.strip, h.1, sameList_strip as bs h.2]
  | .var _, .node .., h => by simp [Term.same] at h
  | .node .., .var _, h => by simp [Term.same] at h

theorem sameList_strip : (as bs : List Term) → Term.same.sameList as bs = true →
    as.map Term.strip = bs.map Term.strip
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Term.same.sameList, Bool.and_eq_true] at h
    simp only [List.map_cons, same_strip a b h.1, sameList_strip as bs h.2]
  | [], _ :: _, h => by simp [Term.same.sameList] at h
  | _ :: _, [], h => by simp [Term.same.sameList] at h
end

/-- `zip` した組のすべてで成り立つなら、添字ごとに成り立つ。 -/
theorem all_zip {xs ys : List Term} {p : Term × Term → Bool}
    (h : (xs.zip ys).all p = true) (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length) :
    p (xs[i], ys[i]) = true := by
  rw [List.all_eq_true] at h
  have hi : i < (xs.zip ys).length := by simp [List.length_zip]; omega
  have := h _ (List.getElem_mem hi)
  simpa [List.getElem_zip] using this

theorem memB_sound (env : Env) : ∀ fuel t T, memB env fuel t T = true → Mem env t T := by
  intro fuel
  induction fuel with
  | zero => intro t T h; simp [memB] at h
  | succ fuel ih =>
    intro t T h
    unfold memB at h
    split at h
    · rename_i a b hs
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .unionL hs (ih _ _ h)
      · exact .unionR hs (ih _ _ h)
    · rename_i a b hs
      simp only [Bool.and_eq_true] at h
      exact .inter hs (ih _ _ h.1) (ih _ _ h.2)
    · rename_i hs
      exact .top hs h
    · simp at h
    · simp at h
    · rename_i d us hs
      exact .data hs (ih _ _ h)
    · rename_i l Ts hs
      split at h
      · rename_i sp l' ts
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hl, hlen⟩, hall⟩ := h
        subst hl
        refine .con hs hlen fun i h1 h2 => ih _ _ ?_
        exact all_zip hall i h1 h2
      · simp at h
    · rename_i f us hs
      split at h
      · rename_i sp c args
        split at h
        · simp at h
        · rename_i k hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨hf, hlen⟩, hil⟩, hres⟩, hargs⟩, himpl⟩ := h
          have hmem : k ∈ env.ktors := List.mem_of_find?_eq_some hk
          have hname : k.name = c := by
            have := List.find?_some hk
            simpa using this
          subst hname
          refine .rule (σ := fun i => if i < k.nimpl then args.getD i top else top)
            hs hmem hf hlen hil ?_ ?_ ?_ ?_
          · intro i h1 h2
            simp [h1, h2]
          · have := same_strip _ _ hres
            exact this
          · intro i h1 h2
            have := all_zip hargs i (by simp; omega) (by simp; omega)
            simpa [List.getElem_drop] using ih _ _ this
          · intro i h1 h2 h3
            have := all_zip himpl i (by simp; omega) (by simp; omega)
            simpa [List.getElem_take] using ih _ _ this
      · simp at h

/-- info: 'UDep.Sem.memB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB_sound

end UDep.Sem
