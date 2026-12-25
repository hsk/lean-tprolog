import MercuryProofs.Match

/-!
# 決定性の判定の健全性

`certB ps live` が通れば、`Sem.solve` の下で次が成り立つ。

- `meet_sound`: `live` の組 `(p, q, eqs)` の 2 つの手続きは、`eqs` の位置に同じ値を渡すと、両方が答えを出すことはない
- `amo_sound`: `amo` の印の手続きの答えは、どんな入力でも、どこまで調べても高々 1 つ
- `excl_sound`: `excl` の印の手続きでは、2 つの節の頭が同時に合うことはない
-/
namespace PrologMercury
open Sem

/-- `eqs` の位置の入力が等しい。 -/
def Agree (eqs : List (Nat × Nat)) (args args' : List V) : Prop :=
  ∀ xy ∈ eqs, ∀ v w, args[xy.1]? = some v → args'[xy.2]? = some w → v = w

/-- 2 つの節のレジスタの値を、変数の値にまとめる。 -/
def join (σ τ : Env) : Nat → V := fun x => if x % 2 = 0 then σ (x / 2) else τ (x / 2)

theorem join0 (σ τ) : (fun r => join σ τ (side 0 r)) = σ := by
  funext r
  have h1 : side 0 r % 2 = 0 := by simp only [side]; omega
  have h2 : side 0 r / 2 = r := by simp only [side]; omega
  simp only [join, h1, h2, ite_true]

theorem join1 (σ τ) : (fun r => join σ τ (side 1 r)) = τ := by
  funext r
  have h1 : side 1 r % 2 = 1 := by simp only [side]; omega
  have h2 : side 1 r / 2 = r := by simp only [side]; omega
  simp [join, h1, h2]

section
variable {σ τ : Env}

@[simp] theorem valP0 (p) : (UTm.ofPat 0 p).val (join σ τ) = evalP σ p := by rw [val_ofPat, join0]
@[simp] theorem valP1 (p) : (UTm.ofPat 1 p).val (join σ τ) = evalP τ p := by rw [val_ofPat, join1]
@[simp] theorem valE0 (e) : (UTm.ofExp 0 e).val (join σ τ) = evalE σ e := by rw [val_ofExp, join0]
@[simp] theorem valE1 (e) : (UTm.ofExp 1 e).val (join σ τ) = evalE τ e := by rw [val_ofExp, join1]

theorem headEqs_sound {callee callee' args args' ci cj eqs} (ag : Agree eqs args args')
    (hi : Fires callee args ci σ) (hj : Fires callee' args' cj τ) :
    ∀ ab ∈ headEqs ci cj eqs, ab.1.val (join σ τ) = ab.2.val (join σ τ) := by
  intro ab h
  simp only [headEqs, List.mem_filterMap] at h
  obtain ⟨⟨x, y⟩, hxy, h⟩ := h
  simp only at h
  split at h
  · rename_i a p b q e1 e2
    cases h
    have m1 := hi.head _ (List.mem_of_find?_eq_some e1)
    have m2 := hj.head _ (List.mem_of_find?_eq_some e2)
    have x1 := List.find?_some e1
    have x2 := List.find?_some e2
    simp only [beq_iff_eq] at x1 x2 m1 m2
    subst x1 x2
    simpa using ag _ hxy _ _ m1 m2
  · cases h

theorem bodyEqs_sound0 {callee args c} (h : Fires callee args c σ) :
    ∀ ab ∈ bodyEqs 0 c, ab.1.val (join σ τ) = ab.2.val (join σ τ) := by
  intro ab m
  simp only [bodyEqs, List.mem_filterMap] at m
  obtain ⟨i, hi, m⟩ := m
  split at m
  · cases m; simpa [HoldsI] using h.body _ hi
  · cases m

theorem bodyEqs_sound1 {callee args c} (h : Fires callee args c τ) :
    ∀ ab ∈ bodyEqs 1 c, ab.1.val (join σ τ) = ab.2.val (join σ τ) := by
  intro ab m
  simp only [bodyEqs, List.mem_filterMap] at m
  obtain ⟨i, hi, m⟩ := m
  split at m
  · cases m; simpa [HoldsI] using h.body _ hi
  · cases m

theorem callsOf_mem {c : Code} {a : Call} (h : a ∈ callsOf c) : Instr.call a.1 a.2.1 a.2.2 ∈ c.body.toList := by
  simp only [callsOf, List.mem_filterMap] at h
  obtain ⟨i, hi, h⟩ := h
  split at h
  · cases h; exact hi
  · cases h

theorem sameCall_sound {s a b} (hs : Sat (join σ τ) s) (h : sameCall s a b = true) :
    a.1 = b.1 ∧ a.2.1.toList.map (evalE σ) = b.2.1.toList.map (evalE τ) := by
  simp only [sameCall, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, List.ext_getElem? fun k => ?_⟩
  rw [List.getElem?_map, List.getElem?_map]
  have l : a.2.1.toList.length = b.2.1.toList.length := by simpa using h2
  by_cases hk : k < a.2.1.toList.length
  · have hk' : k < b.2.1.toList.length := l ▸ hk
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk']
    have := same_sound hs _ _ _ (h3 (a.2.1.toList[k], b.2.1.toList[k])
      (List.mem_iff_getElem?.2 ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'⟩⟩))
    simpa using this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem sameA_sound {s} (hs : Sat (join σ τ) s) : ∀ a b, sameA s a b = true → evalA σ a = evalA τ b
  | .num a, .num b, h => by simp [sameA] at h; simp [evalA, h]
  | .reg a, .reg b, h => by
    have := same_sound hs _ _ _ h
    simp only [UTm.val] at this
    have e0 := congrFun (join0 σ τ) a
    have e1 := congrFun (join1 σ τ) b
    rw [e0, e1] at this
    simp only [evalA, this]
  | .neg a, .neg b, h => by simp only [evalA, sameA_sound hs a b h]
  | .bin o a b, .bin o' a' b', h => by
    simp only [sameA, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalA, h.1.1, sameA_sound hs a a' h.1.2, sameA_sound hs b b' h.2]
  | .num _, .reg _, h | .num _, .neg _, h | .num _, .bin .., h | .reg _, .num _, h | .reg _, .neg _, h
  | .reg _, .bin .., h | .neg _, .num _, h | .neg _, .reg _, h | .neg _, .bin .., h
  | .bin .., .num _, h | .bin .., .reg _, h | .bin .., .neg _, h => by simp [sameA] at h

theorem neg_run (o : COp) (x y : Int) (h : o.run x y = true) : o.neg.run x y = false := by
  cases o <;> simp [COp.run, COp.neg] at h ⊢ <;> omega

theorem cmpClash_sound {s callee callee' args args' ci cj} (hs : Sat (join σ τ) s)
    (hi : Fires callee args ci σ) (hj : Fires callee' args' cj τ) : cmpClash s ci cj = false := by
  cases h : cmpClash s ci cj with
  | false => rfl
  | true =>
    exfalso
    simp only [cmpClash, List.any_eq_true] at h
    obtain ⟨i, mi, h⟩ := h
    split at h
    · rename_i o a b
      obtain ⟨j, mj, h⟩ := List.any_eq_true.1 h
      split at h
      · rename_i o' a' b'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨x, y, e1, e2, r⟩ := hi.body _ mi
        obtain ⟨x', y', e1', e2', r'⟩ := hj.body _ mj
        rw [sameA_sound hs _ _ h.1.2, e1'] at e1
        rw [sameA_sound hs _ _ h.2, e2'] at e2
        cases e1; cases e2
        rw [h.1.1, neg_run o _ _ r] at r'
        cases r'
      · cases h
    · cases h

/-- 節 `ci` が呼ぶ手続きは、答えが高々 1 つ。 -/
def DetCalls (callee : Callee) (c : Code) : Prop :=
  ∀ q is os, Instr.call q is os ∈ c.body.toList → ∀ v, (callee q v).ans.length ≤ 1

theorem outRound_sound {callee args args' ci cj prs s} (hs : Sat (join σ τ) s)
    (hi : Fires callee args ci σ) (hj : Fires callee args' cj τ) (det : DetCalls callee ci)
    (hp : ∀ ab ∈ prs, ab.1 ∈ callsOf ci ∧ ab.2 ∈ callsOf cj) :
    ∃ s', outRound prs s = some s' ∧ Sat (join σ τ) s' := by
  refine foldlM_sat _ (fun ab => ab.1 ∈ callsOf ci ∧ ab.2 ∈ callsOf cj) ?_ prs s hs hp
  rintro s ⟨a, b⟩ hs ⟨ha, hb⟩
  simp only
  split
  · rename_i sc
    obtain ⟨e1, e2⟩ := sameCall_sound hs sc
    obtain ⟨r, hr, h1⟩ := hi.body _ (callsOf_mem ha)
    obtain ⟨r', hr', h2⟩ := hj.body _ (callsOf_mem hb)
    have l := det _ _ _ (callsOf_mem ha) (a.2.1.toList.map (evalE σ))
    rw [← e1, ← e2] at hr'
    have : r = r' := by
      match h : (callee a.1 (a.2.1.toList.map (evalE σ))).ans, l with
      | [], _ => rw [h] at hr; simp at hr
      | [x], _ => rw [h] at hr hr'; simp at hr hr'; rw [hr, hr']
      | _ :: _ :: _, l => simp at l
    subst this
    refine unifyAll_sound hs ?_
    simp only [List.mem_map]
    rintro _ ⟨⟨o, o'⟩, m, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
    rw [List.getElem?_zip_eq_some] at hk
    simp [h1 k o hk.1, h2 k o' hk.2]
  · exact ⟨s, rfl, hs⟩

theorem outRounds_sound {callee args args' ci cj prs}
    (hi : Fires callee args ci σ) (hj : Fires callee args' cj τ) (det : DetCalls callee ci)
    (hp : ∀ ab ∈ prs, ab.1 ∈ callsOf ci ∧ ab.2 ∈ callsOf cj) :
    ∀ n s, Sat (join σ τ) s → ∃ s', outRounds prs n s = some s' ∧ Sat (join σ τ) s'
  | 0, s, hs => ⟨s, rfl, hs⟩
  | n + 1, s, hs => by
    obtain ⟨s1, e1, h1⟩ := outRound_sound hs hi hj det hp
    obtain ⟨s2, e2, h2⟩ := outRounds_sound hi hj det hp n s1 h1
    exact ⟨s2, by simp [outRounds, e1, e2], h2⟩

theorem eqInputs_sound {s a b} (hs : Sat (join σ τ) s) :
    Agree (eqInputs s a b) (a.2.1.toList.map (evalE σ)) (b.2.1.toList.map (evalE τ)) := by
  rintro ⟨x, y⟩ h v w hv hw
  simp only [eqInputs, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨e, i⟩, h1, ⟨f, j⟩, h2, h⟩ := h
  simp only at h
  split at h
  · rename_i sm; cases h
    rw [List.mem_zipIdx_iff_getElem?] at h1 h2
    simp only at h1 h2 hv hw
    rw [List.getElem?_map, h1] at hv
    rw [List.getElem?_map, h2] at hw
    cases hv; cases hw
    simpa using same_sound hs _ _ _ sm
  · cases h

/-- `apart` が通った 2 つの節が両方成り立つなら、`live` の組が両方とも答えを出している。 -/
theorem apart_sound {func live callee callee' args args' ci cj eqs}
    (h : apart func live ci cj eqs = true) (ag : Agree eqs args args')
    (hi : Fires callee args ci σ) (hj : Fires callee' args' cj τ)
    (hf : func = true → callee' = callee ∧ DetCalls callee ci) :
    ∃ m ∈ live, ∃ v v', Agree m.eqs v v' ∧ (callee m.p v).ans ≠ [] ∧ (callee' m.q v').ans ≠ [] := by
  have sat1 := unifyAll_sound (sat_empty (join σ τ))
    (xs := headEqs ci cj eqs ++ bodyEqs 0 ci ++ bodyEqs 1 cj) (by
      intro ab m
      simp only [List.mem_append] at m
      rcases m with (m | m) | m
      · exact headEqs_sound ag hi hj ab m
      · exact bodyEqs_sound0 hi ab m
      · exact bodyEqs_sound1 hj ab m)
  obtain ⟨s1, e1, h1⟩ := sat1
  let prs := (callsOf ci).flatMap fun a => (callsOf cj).map fun b => (a, b)
  have hp : ∀ ab ∈ prs, ab.1 ∈ callsOf ci ∧ ab.2 ∈ callsOf cj := by
    intro ab m
    simp only [prs, List.mem_flatMap, List.mem_map] at m
    obtain ⟨a, ha, b, hb, rfl⟩ := m
    exact ⟨ha, hb⟩
  have sat2 : ∃ s2, outRounds prs (if func then ci.body.size else 0) s1 = some s2 ∧ Sat (join σ τ) s2 := by
    cases func with
    | false => exact ⟨s1, by simp [outRounds], h1⟩
    | true =>
      obtain ⟨rfl, det⟩ := hf rfl
      exact outRounds_sound hi hj det hp _ s1 h1
  obtain ⟨s2, e2, h2⟩ := sat2
  have nf : ∀ {callee args c τ}, Fires callee args c τ → c.body.toList.any isFail = false := by
    intro callee args c τ h
    rw [List.any_eq_false]
    intro i hi
    have := h.body i hi
    cases i <;> simp_all [isFail, HoldsI]
  simp only [apart, meets, e1] at h
  simp only [prs] at e2
  simp only [e2, nf hi, nf hj, cmpClash_sound h2 hi hj, Bool.or_false, Bool.false_eq_true, ite_false,
    List.any_eq_true, List.mem_filterMap, decide_eq_true_eq] at h
  obtain ⟨m, ⟨⟨a, b⟩, hab, hm⟩, live⟩ := h
  simp only at hm
  split at hm
  · cases hm
  · cases hm
    obtain ⟨ha, hb⟩ := hp _ hab
    obtain ⟨r, hr, _⟩ := hi.body _ (callsOf_mem ha)
    obtain ⟨r', hr', _⟩ := hj.body _ (callsOf_mem hb)
    exact ⟨_, live, _, _, eqInputs_sound h2, List.ne_nil_of_mem hr, List.ne_nil_of_mem hr'⟩

end

/-! ## 両立しない組 -/

theorem finish_ne {p r} (h : (finish p r).ans ≠ []) : r.ans ≠ [] := by
  intro e; apply h; simp only [finish, e]
  (repeat' split) <;> first | rfl | simp_all

theorem fires_of_solve {ps n p args} (h : (solve ps n p args).ans ≠ []) :
    ∃ m pr, n = m + 1 ∧ ps[p]? = some pr ∧ ∃ c ∈ pr.clauses.toList, (clause (solve ps m) args c).ans ≠ [] := by
  match n with
  | 0 => simp [solve] at h
  | m + 1 =>
    simp only [solve] at h
    split at h
    · simp at h
    · rename_i pr e
      split at h
      · simp at h
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (finish_ne h)
      obtain ⟨c, hc, hx⟩ := chain_mem hx
      exact ⟨m, pr, rfl, e, c, hc, List.ne_nil_of_mem hx⟩

theorem meets_live {ps : Array Proc} {live : List Meet} (cert : live.all (meetOK ps live) = true) :
    ∀ n n' m, m ∈ live → ∀ args args', Agree m.eqs args args' →
      (solve ps n m.p args).ans ≠ [] → (solve ps n' m.q args').ans ≠ [] → False := by
  intro n
  induction n with
  | zero => intro n' m _ args args' _ h; simp [solve] at h
  | succ n ih =>
    intro n' m hm args args' ag h h'
    obtain ⟨k, p, e, hp, ci, hci, h⟩ := fires_of_solve h
    cases e
    obtain ⟨k', q, _, hq, cj, hcj, h'⟩ := fires_of_solve h'
    have ok := List.all_eq_true.1 cert m hm
    simp only [meetOK, hp, hq, Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨⟨_, wi⟩, wj⟩, ok⟩ := ok
    obtain ⟨σ, fi⟩ := clause_sound (wi ci hci) h
    obtain ⟨τ, fj⟩ := clause_sound (wj cj hcj) h'
    obtain ⟨m', hm', v, v', ag', a, b⟩ := apart_sound (ok ci hci cj hcj) ag fi fj (by simp)
    exact ih k' m' hm' v v' ag' a b

/-! ## 答えが高々 1 つ -/

theorem chain_one {f : α → Res β} {as st} (l : as.length ≤ 1) (h : ∀ a, (f a).ans.length ≤ 1) :
    (chain f as st).ans.length ≤ 1 := by
  match as, l with
  | [], _ => simp [chain]
  | [a], _ => simp only [chain]; split <;> simpa using h a

/-- 続きが「尽きた」で終わらなければ、後の答えは見ない。 -/
theorem chain_first {f : α → Res β} {a as st} (h : (f a).st ≠ .done) :
    (chain f (a :: as) st).ans = (f a).ans := by
  simp only [chain]

theorem chain_st {f : α → Res β} (h : ∀ a, (f a).ans ≠ [] → (f a).st ≠ .done) :
    ∀ as st, (chain f as st).ans ≠ [] → (chain f as st).st ≠ .done
  | [], st, n => by simp [chain] at n
  | a :: as, st, n => by
    simp only [chain] at n ⊢
    split
    · rename_i e
      have ea : (f a).ans = [] := Classical.byContradiction fun x => h a x e
      simp only [e, ea, List.nil_append] at n
      exact chain_st h as st n
    · rename_i ns; exact fun e => ns e

/-- `!` のある本体が答えを出したら、後の選択肢は試さない。 -/
theorem body_cut {callee} : ∀ {is σ}, is.any isCut = true → (body callee is σ).ans ≠ [] → (body callee is σ).st ≠ .done
  | [], σ, h, _ => by simp at h
  | i :: is, σ, h, n => by
    simp only [body] at n ⊢
    split at n
    · rename_i p ins outs
      simp only [List.any_cons, isCut, Bool.false_or] at h
      refine chain_st (fun os => ?_) _ _ n
      split
      · exact body_cut h
      · simp
    · simp only
      split
      · simp
      · assumption
    · rename_i nc ncut
      have h : is.any isCut = true := by
        cases i <;> simp_all [isCut]
      split
      · rename_i e; rw [e] at n; exact body_cut h n
      · rename_i e; rw [e] at n; simp at n
      · simp

theorem matchPs_bind : ∀ {ps : List Pat} {σ vs}, ps.all isBind = true → ∃ τ, matchPs σ vs ps = some τ
  | [], σ, vs, _ => ⟨σ, by simp [matchPs]⟩
  | p :: ps, σ, vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases p with
    | bind r =>
      obtain ⟨τ, e⟩ := matchPs_bind (σ := σ.set r (vs.headD default)) (vs := vs.tail) h.2
      exact ⟨τ, by simp only [matchPs, matchP, Option.bind_some, e]⟩
    | _ => simp [isBind] at h

theorem body_one {callee : Callee} {one : Nat → Bool} (h1 : ∀ q v, one q = true → (callee q v).ans.length ≤ 1) :
    ∀ {is σ}, detBody one is = true → (body callee is σ).ans.length ≤ 1
  | [], σ, _ => by simp [body]
  | i :: is, σ, d => by
    simp only [body]
    split
    · rename_i p ins outs
      simp only [detBody, Bool.and_eq_true, Bool.or_eq_true] at d
      obtain ⟨d, dr⟩ := d
      have each : ∀ os, (match matchPs σ os outs.toList with
          | some τ => body callee is τ
          | none => (⟨[], .done⟩ : Res Env)).ans.length ≤ 1 := by
        intro os; split
        · exact body_one h1 dr
        · simp
      rcases d with d | ⟨db, dc⟩
      · exact chain_one (h1 p _ d) each
      · -- すぐ `!` で決めるので、1 つ目の答えの続きだけ
        cases (callee p (ins.toList.map (evalE σ))).ans with
        | nil => simp [chain]
        | cons a as =>
          split at dc
          · rename_i rest
            obtain ⟨τ, e⟩ := matchPs_bind (σ := σ) (vs := a) db
            have ea := each a
            simp only [e] at ea
            have st : (body callee (.cut :: rest) τ).st ≠ .done := by
              simp only [body]; split <;> simp_all
            rw [chain_first (by simpa only [e] using st)]
            simpa only [e] using ea
          · cases dc
    · simp only [detBody] at d; exact body_one h1 d
    · rename_i nc _
      have d : detBody one is = true := by
        cases i <;> simp_all [detBody]
      split
      · exact body_one h1 d
      · simp
      · simp

/-- 前の節が答えを出して先に進むなら、後の節は答えを出さない。 -/
theorem chain_pairs {f : α → Res β} : ∀ {cs st}, (∀ c ∈ cs, (f c).ans.length ≤ 1) →
    (∀ ab ∈ orderedPairs cs, (f ab.1).ans ≠ [] → (f ab.1).st = .done → (f ab.2).ans = []) →
    (chain f cs st).ans.length ≤ 1
  | [], st, _, _ => by simp [chain]
  | c :: cs, st, h1, h2 => by
    have l := h1 c (by simp)
    have ih := chain_pairs (f := f) (cs := cs) (st := st) (fun c hc => h1 c (by simp [hc]))
      (fun ab m => h2 ab (by simp [orderedPairs, m]))
    simp only [chain]
    split
    · rename_i e
      by_cases n : (f c).ans = []
      · simpa [n] using ih
      · have : (chain f cs st).ans = [] := by
          refine Classical.byContradiction fun x => ?_
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ x
          obtain ⟨b, hb, hy⟩ := chain_mem hy
          rw [h2 (c, b) (by simp [orderedPairs, hb]) n e] at hy
          simp at hy
        simpa [this] using l
    · exact l

theorem orderedPairs_mem : ∀ {cs : List α} {ab}, ab ∈ orderedPairs cs → ab.1 ∈ cs ∧ ab.2 ∈ cs
  | [], ab, h => by simp [orderedPairs] at h
  | c :: cs, ab, h => by
    simp only [orderedPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · simp [hb]
    · have := orderedPairs_mem h; simp [this]

theorem agree_diag (c args) : Agree (diag c) args args := by
  intro xy h v w hv hw
  simp only [diag, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  rw [hv] at hw; exact Option.some.inj hw

theorem detBody_calls {one is} (d : detBody one is = true) (nc : is.any isCut = false) :
    ∀ q ins os, Instr.call q ins os ∈ is → one q = true := by
  induction is with
  | nil => simp
  | cons i is ih =>
    intro q ins os m
    simp only [List.any_cons, Bool.or_eq_false_iff] at nc
    rcases List.mem_cons.1 m with e | m
    · subst e
      simp only [detBody, Bool.and_eq_true, Bool.or_eq_true] at d
      rcases d.1 with h | ⟨_, h⟩
      · exact h
      · split at h
        · simp [isCut] at nc
        · cases h
    · refine ih ?_ nc.2 q ins os m
      cases i <;> simp_all [detBody]

/-- `certB` が通った表では、`live` の組の 2 つの手続きが、同じ値を受けて両方とも答えを出すことはない。 -/
theorem meet_sound {ps : Array Proc} {live : List Meet} (cert : certB ps live = true) {m : Meet} (hm : m ∈ live)
    {args args' : List V} (ag : Agree m.eqs args args')
    (n n' : Nat) : (solve ps n m.p args).ans = [] ∨ (solve ps n' m.q args').ans = [] := by
  simp only [certB, Bool.and_eq_true] at cert
  by_cases h : (solve ps n m.p args).ans = []
  · exact .inl h
  · exact .inr (Classical.byContradiction fun h' => meets_live cert.1 n n' m hm args args' ag h h')

/-- **`certB` が通った表では、`amo` の手続きの答えは高々 1 つ。** 重複も数える。燃料はいくつでもよい。 -/
theorem amo_sound {ps : Array Proc} {live : List Meet} (cert : certB ps live = true) :
    ∀ n p args, oneOf ps p = true → (solve ps n p args).ans.length ≤ 1 := by
  intro n
  induction n with
  | zero => intro p args _; simp [solve]
  | succ n ih =>
    intro p args one
    simp only [oneOf] at one
    simp only [solve]
    split at one
    · rename_i pr hp
      rw [hp]; simp only
      split
      · simp
      simp only [finish]
      split
      · rename_i h _
        generalize (if _ = St.cut then _ else _ : St) = st
        split
        · simp
        · rename_i h; simp only [not_or] at h; simp only; omega
      · split
        · split <;> simp
        · rename_i nu nf
          simp only [certB, Bool.and_eq_true] at cert
          have ok := List.all_eq_true.1 cert.2 pr (List.mem_of_getElem? (Array.getElem?_toList ▸ hp))
          simp only [procOK, one, nu, nf, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at ok
          obtain ⟨⟨⟨⟨_, wf⟩, det⟩, prs⟩, _⟩ := ok
          simp only
          refine chain_pairs (fun c hc => ?_) (fun ab hab n1 st => ?_)
          · simp only [clause]; split
            · simp
            · simpa using body_one (fun q v h => ih q v h) (det c hc)
          · obtain ⟨m1, m2⟩ := orderedPairs_mem hab
            refine Classical.byContradiction fun n2 => ?_
            have pr := prs ab hab
            simp only [Bool.or_eq_true] at pr
            by_cases hc : hasCut ab.1 = true
            · -- 前の節の `!` を通ったので、後の節は試さない
              simp only [clause] at n1 st
              split at n1
              · simp at n1
              · rename_i e; rw [e] at st
                exact body_cut hc (by simpa using n1) st
            · rcases pr with pr | pr
              · exact hc pr
              · obtain ⟨σ, fi⟩ := clause_sound (wf _ m1) n1
                obtain ⟨τ, fj⟩ := clause_sound (wf _ m2) n2
                have dc : DetCalls (solve ps n) ab.1 := fun q is os m v =>
                  ih q v (detBody_calls (det _ m1) (by simpa [hasCut] using hc) q is os m)
                obtain ⟨m, hm, v, v', ag, a, b⟩ := apart_sound pr (agree_diag ab.1 args) fi fj (fun _ => ⟨rfl, dc⟩)
                exact meets_live cert.1 n n m hm v v' ag a b
    · cases one

/-- `excl` の手続きでは、違う節の頭が同じ入力に同時に合うことはない。 -/
theorem excl_sound {ps : Array Proc} {live : List Meet} (cert : certB ps live = true) {p : Nat} {pr : Proc} (hp : ps[p]? = some pr) (ex : pr.excl = true)
    {ci cj : Code} (h : (ci, cj) ∈ orderedPairs pr.clauses.toList) (args : List V) :
    headMatch args ci.head.toList (fun _ => default) = none ∨ headMatch args cj.head.toList (fun _ => default) = none := by
  simp only [certB, Bool.and_eq_true] at cert
  have ok := List.all_eq_true.1 cert.2 pr (List.mem_of_getElem? (Array.getElem?_toList ▸ hp))
  simp only [procOK, ex, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨_, wf, prs⟩ := ok
  obtain ⟨m1, m2⟩ := orderedPairs_mem h
  -- 頭だけの節にして、本体の成り立つことを使わずに済ませる
  have fires : ∀ c ∈ pr.clauses.toList, ∀ σ, headMatch args c.head.toList (fun _ => default) = some σ →
      ∃ τ, Fires (fun _ _ => ⟨[], .done⟩) args { c with body := #[] } τ := by
    intro c hc σ hσ
    have w := wf c hc
    simp only [wellFormed, Option.isSome_iff_exists] at w
    obtain ⟨K, w⟩ := w
    obtain ⟨K1, k1, _⟩ := Option.bind_eq_some_iff.1 w
    exact ⟨σ, (head_sound k1 hσ).2.2 σ (fun _ _ => rfl), by simp⟩
  cases e1 : headMatch args ci.head.toList (fun _ => default) with
  | none => exact .inl rfl
  | some σ =>
    cases e2 : headMatch args cj.head.toList (fun _ => default) with
    | none => exact .inr rfl
    | some τ =>
      exfalso
      obtain ⟨σ', fi⟩ := fires ci m1 σ e1
      obtain ⟨τ', fj⟩ := fires cj m2 τ e2
      have c := prs _ h
      obtain ⟨s, e, _⟩ := unifyAll_sound (sat_empty (join σ' τ')) (headEqs_sound (agree_diag ci args) fi fj)
      simp only [headEqs] at e
      simp only [headsClash, headEqs, e] at c
      simp at c

end PrologMercury
