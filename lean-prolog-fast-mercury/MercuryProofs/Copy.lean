import MercuryProofs.Disjoint

/-!
# 見込みの版の正しさ

表 `ps'` が `ps` の写し（`copyB`）なら、`ps'` で実行した結果は、打ち切らない限り `ps` で実行した結果と同じ。
違いは `uniq`（2 つ目の成功があれば打ち切る）だけなので、違う答えになるのは打ち切った時だけ。
-/
namespace PrologMercury
open Sem

/-- `r'` は、打ち切っていなければ `r` と同じ。打ち切っていれば、`r` の答えの途中まで。 -/
def Upto (r' r : Res α) : Prop := (r'.st ≠ .stop ∧ r' = r) ∨ (r'.st = .stop ∧ r'.ans <+: r.ans)

theorem Upto.refl (r : Res α) : Upto r r := by
  by_cases h : r.st = .stop
  · exact .inr ⟨h, List.prefix_refl _⟩
  · exact .inl ⟨h, rfl⟩

theorem upto_nil (r : Res α) : Upto ⟨[], .stop⟩ r := .inr ⟨rfl, List.nil_prefix⟩

theorem Upto.map {r' r : Res α} (h : Upto r' r) (g : α → β) : Upto ⟨r'.ans.map g, r'.st⟩ ⟨r.ans.map g, r.st⟩ := by
  rcases h with ⟨h, rfl⟩ | ⟨h, p⟩
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨h, p.map g⟩

theorem prefix_chain (f : α → Res β) (a as st) : (f a).ans <+: (chain f (a :: as) st).ans := by
  simp only [chain]; split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem chain_upto {f' f : α → Res β} (hf : ∀ a, Upto (f' a) (f a)) :
    ∀ {as' as : List α} {st' st}, Upto ⟨as', st'⟩ ⟨as, st⟩ → Upto (chain f' as' st') (chain f as st)
  | [], as, st', st, h => by
    rcases h with ⟨h, e⟩ | ⟨h, _⟩
    · cases e; exact .inl ⟨h, rfl⟩
    · simp only at h; subst h; exact upto_nil _
  | a :: as', as, st', st, h => by
    obtain ⟨as1, rfl, h1⟩ : ∃ as1, as = a :: as1 ∧ Upto ⟨as', st'⟩ ⟨as1, st⟩ := by
      rcases h with ⟨h, e⟩ | ⟨h, p⟩
      · cases e; exact ⟨as', rfl, .inl ⟨h, rfl⟩⟩
      · simp only at p
        obtain ⟨t, ht⟩ := p
        exact ⟨as' ++ t, by simpa using ht.symm, .inr ⟨h, List.prefix_append _ _⟩⟩
    rcases hf a with ⟨n, e⟩ | ⟨s, p⟩
    · simp only [chain, ← e]
      split
      · rcases chain_upto hf h1 with ⟨n2, e2⟩ | ⟨s2, p2⟩
        · rw [← e2]; exact .inl ⟨n2, rfl⟩
        · exact .inr ⟨s2, (List.prefix_append_right_inj _).2 p2⟩
      · exact .inl ⟨n, rfl⟩
    · refine .inr ?_
      have : chain f' (a :: as') st' = ⟨(f' a).ans, .stop⟩ := by simp only [chain, s]
      rw [this]
      exact ⟨rfl, p.trans (prefix_chain f a as1 st)⟩

theorem copyI_other {to : Nat → Nat} {a b : Instr} (h : copyI to a b = true) :
    (∃ q' is os, a = .call q' is os ∧ b = .call (to q') is os) ∨ (a = b ∧ ∀ q is os, a ≠ .call q is os) := by
  unfold copyI at h
  split at h
  · simp at h; exact .inl ⟨_, _, _, rfl, by rw [h.1.1, h.1.2, h.2]⟩
  · rename_i n
    simp at h; subst h
    exact .inr ⟨rfl, fun q is os e => n q is os q is os e e⟩

theorem body_upto {callee' callee : Callee} {to : Nat → Nat} (hc : ∀ q v, Upto (callee' q v) (callee (to q) v)) :
    ∀ {is' is σ}, copyBody to is' is = true → Upto (body callee' is' σ) (body callee is σ)
  | [], [], σ, _ => by simp only [body]; exact Upto.refl _
  | [], _ :: _, σ, h => by simp [copyBody] at h
  | _ :: _, [], σ, h => by simp [copyBody] at h
  | a :: is', b :: is, σ, h => by
    simp only [copyBody, Bool.and_eq_true] at h
    obtain ⟨hi, hr⟩ := h
    rcases copyI_other hi with ⟨q', ins, os, rfl, rfl⟩ | ⟨rfl, nc⟩
    · simp only [body]
      refine chain_upto (fun v => ?_) (hc q' _)
      split
      · exact body_upto hc hr
      · exact Upto.refl _
    · simp only [body]
      split
      · rename_i q is os; exact absurd rfl (nc q is os)
      · rcases body_upto (σ := σ) hc hr with ⟨n, e⟩ | ⟨s, p⟩
        · rw [← e]; exact Upto.refl _
        · simp only [s]; exact .inr ⟨rfl, p⟩
      · split
        · exact body_upto hc hr
        · exact Upto.refl _
        · exact Upto.refl _

theorem clause_upto {callee' callee : Callee} {to : Nat → Nat} (hc : ∀ q v, Upto (callee' q v) (callee (to q) v))
    {c' c : Code} (h : copyC to c' c = true) (args) : Upto (clause callee' args c') (clause callee args c) := by
  simp only [copyC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [clause, h1, h2]
  split
  · exact Upto.refl _
  · exact (body_upto hc h3).map _

theorem clauses_upto {callee' callee : Callee} {to : Nat → Nat} (hc : ∀ q v, Upto (callee' q v) (callee (to q) v)) (args) :
    ∀ {cs' cs : List Code}, copyCs to cs' cs = true →
      Upto (chain (clause callee' args) cs' .done) (chain (clause callee args) cs .done)
  | [], [], _ => Upto.refl _
  | [], _ :: _, h => by simp [copyCs] at h
  | _ :: _, [], h => by simp [copyCs] at h
  | c' :: cs', c :: cs, h => by
    simp only [copyCs, Bool.and_eq_true] at h
    rcases clause_upto hc h.1 args with ⟨n, e⟩ | ⟨s, p⟩
    · simp only [chain, ← e]
      split
      · rcases clauses_upto hc args h.2 with ⟨n2, e2⟩ | ⟨s2, p2⟩
        · rw [← e2]; exact .inl ⟨n2, rfl⟩
        · exact .inr ⟨s2, (List.prefix_append_right_inj _).2 p2⟩
      · exact .inl ⟨n, rfl⟩
    · refine .inr ?_
      have : chain (clause callee' args) (c' :: cs') .done = ⟨(clause callee' args c').ans, .stop⟩ := by
        simp only [chain, s]
      rw [this]
      exact ⟨rfl, p.trans (prefix_chain _ c cs _)⟩

theorem finish_upto {p' p : Proc} {r' r : Res (List V)} (hf : p'.first = p.first) (hu : p.uniq = false)
    (h : Upto r' r) : Upto (finish p' r') (finish p r) := by
  obtain ⟨as', st'⟩ := r'
  obtain ⟨as, st⟩ := r
  rcases h with ⟨n, e⟩ | ⟨s, pre⟩
  · -- 打ち切っていないので、2 つの並びは同じ
    cases e
    simp only at n
    by_cases u' : p'.uniq = true
    · match as' with
      | [] => cases st' <;> cases hp : p.first <;> simp_all [finish, Upto]
      | [_] => cases st' <;> cases hp : p.first <;> simp_all [finish, Upto]
      | _ :: _ :: _ => exact .inr (by simp [finish, u'])
    · simp only [finish, u', hu, hf, Bool.false_eq_true, ite_false]; exact Upto.refl _
  · simp only at s pre
    subst s
    by_cases u' : p'.uniq = true
    · simp only [finish, u', ite_true]
      simp only [show ¬ (St.stop = St.cut) by simp, ite_false, true_or, ite_true]
      exact upto_nil _
    · simp only [finish, u', hu, hf, Bool.false_eq_true, ite_false, show ¬ (St.stop = St.cut) by simp]
      split
      · cases as' with
        | nil => exact upto_nil _
        | cons a as' =>
          obtain ⟨t, rfl⟩ := pre
          exact Upto.refl _
      · exact .inr ⟨rfl, pre⟩

theorem solve_upto {ps' ps : Array Proc} {to : Nat → Nat} (h : copyB ps' ps to = true) :
    ∀ n i args, Upto (solve ps' n i args) (solve ps n (to i) args) := by
  intro n
  induction n with
  | zero => intro i args; simp only [solve]; exact Upto.refl _
  | succ n ih =>
    intro i args
    simp only [solve]
    cases e : ps'[i]? with
    | none => exact upto_nil _
    | some p' =>
      have hi : i < ps'.size := (Array.getElem?_eq_some_iff.1 e).1
      have c := List.all_eq_true.1 h i (List.mem_range.2 hi)
      simp only [e] at c
      split at c
      · rename_i q' p e1 e2
        cases e1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
        rw [e2]
        simp only [c.1.1.2]
        split
        · exact upto_nil _
        · exact finish_upto c.1.1.1 c.1.2 (clauses_upto ih args c.2)
      · cases c

/-- **見込みの版の正しさ。** 写しの表で問い合わせを実行して、打ち切らずに終われば、答えの列（順と重複も）は元の表と同じ。 -/
theorem spec_sound {ps' ps : Array Proc} {to : Nat → Nat} (h : copyB ps' ps to = true) {q' q : Code}
    (hb : copyBody to q'.body.toList q.body.toList = true) (ho : q'.outs = q.outs) (n : Nat)
    (ns : (query ps' n q').st ≠ .stop) : query ps' n q' = query ps n q := by
  have u := (body_upto (σ := fun _ => default) (solve_upto h n) hb).map fun τ => q.outs.toList.map (evalE τ)
  have u : Upto (query ps' n q') (query ps n q) := by simpa only [query, ho] using u
  rcases u with ⟨_, e⟩ | ⟨s, _⟩
  · exact e
  · exact absurd s ns

end PrologMercury
