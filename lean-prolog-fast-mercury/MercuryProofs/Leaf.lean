import MercuryProofs.Fast
import PrologMercury.Leaf

/-!
# 本体のない節の展開の正しさ

`leafOK` が通った入口は、元の手続きを直接呼ぶのと同じ結果を返す（`entry_eq`）。だから、呼び出しごとに入口を通っても
直接呼んでも、実行の結果は同じ（`solve_erase`）。
-/
namespace PrologMercury.Leaf
open Sem Fast

/-! ## 入口と、直接の呼び出し -/

/-- 先頭の、本体のない節の並びを試した所までの `loopD`。 -/
theorem loopD_leaves {callee p args last rest} : ∀ {ks : List Nat},
    (∀ k ∈ ks, ∀ c, p.clauses[k]? = some c → c.body.toList = []) →
    loopD callee p args (ks ++ rest) last = match tryLeaves p args ks with
      | some o => .ok o
      | none => loopD callee p args rest last
  | [], _ => rfl
  | k :: ks, h => by
    have ih := loopD_leaves (callee := callee) (p := p) (args := args) (last := last) (rest := rest) (ks := ks)
      (fun k' hk => h k' (List.mem_cons_of_mem _ hk))
    simp only [List.cons_append, loopD, tryLeaves]
    cases hk : p.clauses[k]? with
    | none => exact ih
    | some c =>
      cases hm : headMatch args c.head.toList (fun _ => default) with
      | none => simp only [hm]; exact ih
      | some σ => simp only [hm, clauseD, h k (by simp) c hk, bodyD]

theorem rowOK_sound {callee p args f ks all as} (h : rowOK p f ks all = true) {j} (hj : p.idxArg = some j)
    (hv : args.getD j default = V.mk f as) :
    ∃ rest, (all = true → rest = []) ∧ loopD callee p args (cands p args) none = match tryLeaves p args ks with
      | some o => .ok o
      | none => loopD callee p args rest none := by
  simp only [rowOK] at h
  split at h
  · rename_i ks' e
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
      List.isPrefixOf_iff_prefix] at h
    obtain ⟨⟨⟨rest, hr⟩, ha⟩, hb⟩ := h
    refine ⟨rest, fun a => ?_, ?_⟩
    · rcases ha with ha | ha
      · rw [a] at ha; cases ha
      · rw [ha] at hr; simpa using hr
    · have : cands p args = ks ++ rest := by
        simp only [cands, hj, hv, Std.HashMap.getD_eq_getD_getElem?, e, Option.getD_some, hr]
      rw [this]
      refine loopD_leaves fun k hk c hc => ?_
      have := hb k hk
      simp only [hc] at this
      simpa using this
  · cases h

/-- **入口は、元の手続きを直接呼ぶのと同じ結果を返す。** -/
theorem entry_eq {callee p args ls} (h : leafOK p ls = true) :
    entry (proc callee p args) p args (args.getD (p.idxArg.getD 0) default) ls = proc callee p args := by
  simp only [leafOK, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  rcases h with rfl | ⟨⟨⟨am, un⟩, ix⟩, h⟩
  · rfl
  · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ix
    simp only [hj, Option.getD_some]
    have pr : proc callee p args = (loopD callee p args (cands p args) none).toRes := by
      simp only [proc, am, un, ite_true, Bool.false_eq_true, ite_false]
    induction ls with
    | nil => rfl
    | cons row ls ih =>
      obtain ⟨f, ks, all⟩ := row
      have ih := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
      simp only [entry]
      split
      · rename_i hf
        cases hv : args.getD j default with
        | int n => rw [hv] at hf; cases hf
        | mk g as =>
          rw [hv] at hf ih
          simp only [isFn, beq_iff_eq] at hf
          subst hf
          obtain ⟨rest, ha, hl⟩ := rowOK_sound (callee := callee) (h (f, ks, all) (by simp)) hj hv
          cases ht : tryLeaves p args ks with
          | some o => simp only [pr, hl, ht, D.toRes]
          | none =>
            simp only
            split
            · rename_i a
              simp only [pr, hl, ht, ha a, loopD, D.toRes]
            · exact ih
      · exact ih

/-! ## 番号に書き込んだものを消しても、実行は同じ -/

section
variable {callee' callee : Callee} (hc : ∀ q v, callee' q v = callee (q / 2) v)
include hc

theorem bodyD_erase : ∀ (is : List Instr) (σ), bodyD callee' is σ = bodyD callee (is.map eraseI) σ
  | [], _ => rfl
  | i :: is, σ => by
    have ih : bodyD callee' is = bodyD callee (is.map eraseI) := funext (bodyD_erase is)
    cases i <;> simp only [List.map_cons, eraseI, bodyD, hc, ih] <;> rfl

theorem body_erase : ∀ (is : List Instr) (σ), body callee' is σ = body callee (is.map eraseI) σ
  | [], _ => rfl
  | i :: is, σ => by
    have ih : body callee' is = body callee (is.map eraseI) := funext (body_erase is)
    cases i <;> simp only [List.map_cons, eraseI, body, hc, ih] <;> rfl

theorem clauseD_erase (last k c σ) : clauseD callee' last k c σ = clauseD callee last k (eraseC c) σ := by
  simp only [clauseD, eraseC, Array.toList_map]
  cases c.body.toList with
  | nil => rfl
  | cons i is =>
    have ih : bodyD callee' is = bodyD callee (is.map eraseI) := funext (bodyD_erase hc is)
    cases i <;> simp only [List.map_cons, eraseI, hc, ih, bodyD] <;> rfl

theorem loopD_erase (p args) : ∀ ks last, loopD callee' p args ks last = loopD callee (eraseP p) args ks last
  | [], _ => rfl
  | k :: ks, last => by
    have ih := loopD_erase p args ks
    simp only [loopD, eraseP, Array.getElem?_map] at ih ⊢
    cases p.clauses[k]? with
    | none => exact ih last
    | some c => simp only [Option.map_some, clauseD_erase hc, ih]; rfl

theorem loopU_erase (p args) : ∀ ks last got, loopU callee' p args ks last got = loopU callee (eraseP p) args ks last got
  | [], _, some _ => rfl
  | [], _, none => rfl
  | k :: ks, last, got => by
    have ih := loopU_erase p args ks
    simp only [loopU, eraseP, Array.getElem?_map] at ih ⊢
    cases p.clauses[k]? with
    | none => exact ih last got
    | some c => simp only [Option.map_some, clauseD_erase hc, ih]; rfl

theorem proc_erase (p args) : proc callee' p args = proc callee (eraseP p) args := by
  have cl : clauseAt callee' args p.clauses.toList = clauseAt callee args (eraseP p).clauses.toList := by
    funext k
    simp only [clauseAt, eraseP, Array.toList_map, List.getElem?_map]
    cases p.clauses.toList[k]? with
    | none => rfl
    | some c => simp only [Option.map_some, clause, eraseC, Array.toList_map, body_erase hc]
  simp only [proc, loopD_erase hc, loopU_erase hc, cl]
  rfl

end

theorem tryLeaves_erase (p args) : ∀ ks, tryLeaves p args ks = tryLeaves (eraseP p) args ks
  | [] => rfl
  | k :: ks => by
    have ih := tryLeaves_erase p args ks
    simp only [tryLeaves, eraseP, Array.getElem?_map] at ih ⊢
    cases p.clauses[k]? with
    | none => exact ih
    | some c => simp only [Option.map_some, ih]; rfl

theorem entry_erase (d p args v) : ∀ ls, entry d p args v ls = entry d (eraseP p) args v ls
  | [] => rfl
  | (f, ks, all) :: ls => by simp only [entry, tryLeaves_erase p, entry_erase d p args v ls]

/-- 呼び出しごとに入口を通っても直接呼んでも、展開しない版と同じ結果。 -/
theorem solve_erase {ps : Array Proc} {lv : Nat → Entry}
    (ok : ∀ q p, (ps.map eraseP)[q]? = some p → leafOK p (lv q) = true) :
    ∀ n i args, solve ps lv n i args = Fast.solve (ps.map eraseP) n (i / 2) args := by
  intro n
  induction n with
  | zero => intro i args; rfl
  | succ n ih =>
    intro i args
    have ok := ok (i / 2)
    simp only [solve, Fast.solve, Array.getElem?_map] at ok ⊢
    cases hp : ps[i / 2]? with
    | none => rfl
    | some p =>
      have ok := ok (eraseP p) (by rw [hp]; rfl)
      have e := entry_eq (callee := Fast.solve (ps.map eraseP) n) (args := args) ok
      simp only [Option.map_some, proc_erase ih, entry_erase _ p]
      have ib : (eraseP p).bad = p.bad := rfl
      have ij : (eraseP p).idxArg = p.idxArg := rfl
      rw [ij] at e
      rw [ib, e]
      simp only [ite_self]

/-- **本体のない節の展開の正しさ。** 表 `ps` の入口が検査を通っていれば、どの呼び出しで入口を通っても（残りは直接呼んでも）、
問い合わせの答えの列は展開しない版と同じ。 -/
theorem leaf_sound {ps ps' : Array Proc} {lv : Nat → Entry} (he : ps'.map eraseP = ps)
    (ok : ∀ q p, ps[q]? = some p → leafOK p (lv q) = true) (n : Nat) (q : Code) :
    query ps' lv n q = Fast.query ps n (eraseC q) := by
  subst he
  simp only [query, Fast.query, eraseC, Array.toList_map, body_erase (solve_erase ok n)]

/-- 展開した実行の答えは、`Sem.lean` の意味と同じ（`fast_sound` と合わせたもの）。 -/
theorem leaf_sem {ps ps' : Array Proc} {lv : Nat → Entry} {live : List Meet} (cert : fastB ps live = true)
    (he : ps'.map eraseP = ps) (ok : ∀ q p, ps[q]? = some p → leafOK p (lv q) = true) (n : Nat) (q : Code) :
    ((Sem.query ps n (eraseC q)).st ≠ .stop → query ps' lv n q = Sem.query ps n (eraseC q)) ∧
      (Sem.query ps n (eraseC q)).ans <+: (query ps' lv n q).ans := by
  rw [leaf_sound he ok]; exact fast_sound cert n (eraseC q)

end PrologMercury.Leaf
