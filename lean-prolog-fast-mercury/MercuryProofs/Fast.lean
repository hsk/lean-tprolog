import MercuryProofs.Copy
import PrologMercury.Fast

/-!
# 速い実行の正しさ

`fastB` が通った表では、速い実行（`Fast.query`）の答えの列は、意味（`Sem.query`）が打ち切らずに終わるなら同じ。
意味の方が打ち切る（燃料が尽きる）なら、それまでに出た答えは、速い実行の答えの先頭と同じ。
-/
namespace PrologMercury.Fast
open Sem

/-- `Upto r f`: 意味の結果 `r` が打ち切りでなければ `f` は同じ、打ち切りなら `r` の答えは `f` の答えの先頭。 -/
theorem upto_first {r f : Res α} (h : Upto r f) {x l} (e : r.ans = x :: l) : firstOf f = .ok x := by
  have : ∃ l', f.ans = x :: l' := by
    rcases h with ⟨_, rfl⟩ | ⟨_, t, p⟩
    · exact ⟨l, e⟩
    · exact ⟨l ++ t, by rw [← p, e]; rfl⟩
  obtain ⟨l', e⟩ := this
  simp [firstOf, e]

theorem upto_done {r f : Res α} (h : Upto r f) (e : r.ans = []) (s : r.st ≠ .stop) : firstOf f = .no := by
  rcases h with ⟨_, rfl⟩ | ⟨s', _⟩
  · obtain ⟨a, st⟩ := r
    simp only at e s; subst e
    cases st <;> simp_all [firstOf]
  · exact absurd s' s

/-! ## 本体 -/

/-- 1 つだけ求める実行の結果 `d` は、答えの列 `r` の先頭。`r` が答えを出さずに打ち切った時は、何も言わない。 -/
structure First (r : Res α) (d : D α) : Prop where
  ok : ∀ x l, r.ans = x :: l → d = .ok x
  no : r.ans = [] → r.st = .done → d = .no
  cut : r.ans = [] → r.st = .cut → d = .cutNo

theorem First.stop {d : D α} : First ⟨[], .stop⟩ d := ⟨by simp, by simp, by simp⟩

/-- 呼ぶ側に見える、2 つの実行の関係。 -/
structure Callees (ps : Array Proc) (sem fast : Callee) : Prop where
  upto : ∀ q v, Upto (sem q v) (fast q v)
  one : ∀ q v, oneOf ps q = true → (sem q v).ans.length ≤ 1
  ncut : ∀ q v, (sem q v).st ≠ .cut

theorem bodyD_first {ps sem fast} (hc : Callees ps sem fast) :
    ∀ {is σ}, detBody (oneOf ps) is = true → First (body sem is σ) (bodyD fast is σ)
  | [], σ, _ => ⟨by simp [body, bodyD], by simp [body], by simp [body]⟩
  | i :: is, σ, d => by
    cases i with
    | call q ins outs =>
      simp only [body, bodyD]
      simp only [detBody, Bool.and_eq_true, Bool.or_eq_true] at d
      obtain ⟨dq, dr⟩ := d
      have u := hc.upto q (ins.toList.map (evalE σ))
      have nc := hc.ncut q (ins.toList.map (evalE σ))
      have l1 := hc.one q (ins.toList.map (evalE σ))
      generalize sem q (ins.toList.map (evalE σ)) = r at u nc l1
      generalize fast q (ins.toList.map (evalE σ)) = f at u
      obtain ⟨as, st⟩ := r
      cases as with
      | nil =>
        cases st with
        | done => simp only [chain, resume, upto_done u rfl (by simp)]; exact ⟨by simp, by simp, by simp⟩
        | cut => exact absurd rfl nc
        | stop => exact First.stop
      | cons os as =>
        rw [upto_first u rfl]
        simp only [resume]
        -- 1 つ目の答えの続きが失敗して先に進むのは、ほかに答えがない時だけ
        have rest : (∃ τ, matchPs σ os outs.toList = some τ ∧ (body sem is τ).st ≠ .done) ∨ as = [] := by
          rcases dq with dq | ⟨db, dc⟩
          · right
            have := l1 dq
            cases as with
            | nil => rfl
            | cons _ _ => simp at this
          · left
            obtain ⟨τ, e⟩ := matchPs_bind (σ := σ) (vs := os) db
            refine ⟨τ, e, ?_⟩
            split at dc
            · simp only [body]; split <;> simp_all
            · cases dc
        rcases rest with ⟨τ, e, ns⟩ | rfl
        · have ih := bodyD_first hc (σ := τ) dr
          have ch : chain (fun os => match matchPs σ os outs.toList with
              | some τ => body sem is τ
              | none => ⟨[], .done⟩) (os :: as) st = body sem is τ := by
            simp only [chain, e]
          simp only [e]
          exact Eq.mp (congrArg (First · _) ch.symm) ih
        · cases e : matchPs σ os outs.toList with
          | none =>
            simp only [chain, e, List.nil_append]
            cases st with
            | done => exact ⟨by simp, by simp, by simp⟩
            | cut => exact absurd rfl nc
            | stop => exact First.stop
          | some τ =>
            have ih := bodyD_first hc (σ := τ) dr
            simp only [chain, e]
            generalize body sem is τ = b at ih
            obtain ⟨bs, bt⟩ := b
            cases bt with
            | done =>
              simp only [List.append_nil]
              cases bs with
              | nil =>
                cases st with
                | done => exact ih
                | cut => exact absurd rfl nc
                | stop => exact First.stop
              | cons x l =>
                have := ih.ok x l rfl
                exact ⟨fun y m h => by cases h; exact this, by simp, by simp⟩
            | cut => exact ih
            | stop => exact ih
    | cut =>
      simp only [body, bodyD]
      have d : detBody (oneOf ps) is = true := by simpa only [detBody] using d
      have ih := bodyD_first hc (σ := σ) d
      generalize body sem is σ = b at ih
      generalize bodyD fast is σ = e at ih
      obtain ⟨bs, bt⟩ := b
      cases bs with
      | nil =>
        cases bt with
        | done => have := ih.no rfl rfl; subst this; exact ⟨by simp, by simp, fun _ _ => rfl⟩
        | cut => have := ih.cut rfl rfl; subst this; exact ⟨by simp, by simp, fun _ _ => rfl⟩
        | stop => exact First.stop
      | cons x l =>
        have := ih.ok x l rfl; subst this
        exact ⟨fun y m h => by cases h; rfl, by simp, by simp⟩
    | _ =>
      have d : detBody (oneOf ps) is = true := by simpa only [detBody] using d
      simp only [body, bodyD]
      generalize step σ _ = st
      cases st with
      | ok τ => exact bodyD_first hc d
      | no => exact ⟨by simp, by simp, by simp⟩
      | stop => exact First.stop

/-! ## 使い回し -/

/-- 節の頭が入力に合えば、頭の形は入力の値に等しい。 -/
theorem head_fires {args c σ} (wf : wellFormed c = true) (h : headMatch args c.head.toList (fun _ => default) = some σ) :
    Fires (fun _ _ => ⟨[], .done⟩) args { c with body := #[] } σ := by
  simp only [wellFormed, Option.isSome_iff_exists] at wf
  obtain ⟨K, w⟩ := wf
  obtain ⟨K1, k1, _⟩ := Option.bind_eq_some_iff.1 w
  exact ⟨(head_sound k1 h).2.2 σ (fun _ _ => rfl), by simp⟩

theorem shareOK_sound {ci cj args σ τ a is os r b js os' r'} (ok : shareOK ci cj = true)
    (wi : wellFormed ci = true) (wj : wellFormed cj = true)
    (hi : headMatch args ci.head.toList (fun _ => default) = some σ)
    (hj : headMatch args cj.head.toList (fun _ => default) = some τ)
    (ei : ci.body.toList = .call a is os :: r) (ej : cj.body.toList = .call b js os' :: r') :
    a = b ∧ is.toList.map (evalE σ) = js.toList.map (evalE τ) := by
  obtain ⟨s, e, hs⟩ := unifyAll_sound (sat_empty (join σ τ))
    (headEqs_sound (agree_diag ci args) (head_fires wi hi) (head_fires wj hj))
  simp only [headEqs] at e
  simp only [shareOK, ei, ej, headEqs, e] at ok
  exact sameCall_sound hs ok

/-- 残してある結果は、確かに節 `i` の最初の呼び出しの結果。 -/
def LastOK (fast : Callee) (p : Proc) (args : List V) (last : Last) : Prop :=
  ∀ i res, last = some (i, res) → ∀ ci, p.clauses.toList[i]? = some ci → ∃ σ,
    headMatch args ci.head.toList (fun _ => default) = some σ ∧
    ∀ q ins outs rest, ci.body.toList = .call q ins outs :: rest → res = firstOf (fast q (ins.toList.map (evalE σ)))

/-- 検査で分かる、節についてのこと。 -/
structure ClausesOK (ps : Array Proc) (p : Proc) : Prop where
  det : ∀ c ∈ p.clauses.toList, detBody (oneOf ps) c.body.toList = true
  wf : ∀ c ∈ p.clauses.toList, wellFormed c = true
  share : ∀ c ∈ p.clauses.toList, ∀ i, c.share = some i → ∃ ci, p.clauses.toList[i]? = some ci ∧ shareOK ci c = true

theorem clauseD_eq {ps fast p args last k c σ} (ok : ClausesOK ps p) (hl : LastOK fast p args last)
    (hk : p.clauses.toList[k]? = some c) (hσ : headMatch args c.head.toList (fun _ => default) = some σ) :
    (clauseD fast last k c σ).1 = bodyD fast c.body.toList σ ∧ LastOK fast p args (clauseD fast last k c σ).2 := by
  have mc := List.mem_of_getElem? hk
  unfold clauseD
  split
  · rename_i q ins outs rest e
    have res : reuse c.share last (firstOf (fast q (ins.toList.map (evalE σ)))) =
        firstOf (fast q (ins.toList.map (evalE σ))) := by
      cases hs : c.share with
      | none => simp only [reuse]
      | some i =>
        cases last with
        | none => simp only [reuse]
        | some l =>
          obtain ⟨i', r⟩ := l
          simp only [reuse]
          split
          · rename_i h; subst h
            obtain ⟨ci, h1, h2⟩ := ok.share c mc _ hs
            obtain ⟨σ', h3, h4⟩ := hl _ _ rfl ci h1
            cases ei : ci.body.toList with
            | nil => simp [shareOK, ei] at h2
            | cons a as =>
              cases a with
              | call a is os =>
                obtain ⟨e1, e2⟩ := shareOK_sound h2 (ok.wf ci (List.mem_of_getElem? h1)) (ok.wf c mc) h3 hσ ei e
                rw [h4 a is os as ei, e1, e2]
              | _ => simp [shareOK, ei] at h2
          · rfl
    dsimp only
    rw [res]
    refine ⟨by rw [e]; simp only [bodyD], ?_⟩
    intro i r h ci hci
    cases h
    rw [hk] at hci; cases hci
    refine ⟨σ, hσ, fun q' ins' outs' rest' e' => ?_⟩
    rw [e] at e'; cases e'; rfl
  · exact ⟨rfl, hl⟩

/-! ## 節の並び -/

theorem clause_first {ps sem fast c args σ} (hc : Callees ps sem fast) (d : detBody (oneOf ps) c.body.toList = true)
    (h : headMatch args c.head.toList (fun _ => default) = some σ) :
    ∃ r, clause sem args c = ⟨r.ans.map fun τ => c.outs.toList.map (evalE τ), r.st⟩ ∧
      First r (bodyD fast c.body.toList σ) :=
  ⟨body sem c.body.toList σ, by simp only [clause, h], bodyD_first hc d⟩

theorem clause_nohead {sem args c} (h : headMatch args c.head.toList (fun _ => default) = none) :
    clause sem args c = ⟨[], .done⟩ := by simp only [clause, h]

/-- 頭がどれも合わない並びは、答えなしで尽きる。 -/
theorem chain_none {f : α → Res β} : ∀ {ks}, (∀ k ∈ ks, f k = ⟨[], .done⟩) → chain f ks .done = ⟨[], .done⟩
  | [], _ => rfl
  | k :: ks, h => by
    simp only [chain, h k (by simp), chain_none (fun k' hk => h k' (List.mem_cons_of_mem _ hk)), List.nil_append]

/-- 手続きの結果として比べる: `d` は `r` の先頭の答え。答えなしで終われば失敗。 -/
def Result (r : Res α) (d : D α) : Prop :=
  (∀ x l, r.ans = x :: l → d = .ok x) ∧ (r.ans = [] → r.st ≠ .stop → d = .no)

theorem loopD_result {ps sem fast} {p : Proc} {args} (hc : Callees ps sem fast) (ok : ClausesOK ps p)
    (ex : p.excl = true → ∀ (i j : Nat) (ci cj : Code), i < j → p.clauses.toList[i]? = some ci → p.clauses.toList[j]? = some cj →
      headMatch args ci.head.toList (fun _ => default) = none ∨ headMatch args cj.head.toList (fun _ => default) = none) :
    ∀ {ks last}, ks.Pairwise (· < ·) → LastOK fast p args last →
      Result (chain (clauseAt sem args p.clauses.toList) ks .done) (loopD fast p args ks last)
  | [], last, _, _ => ⟨by simp [chain], fun _ _ => by simp [loopD]⟩
  | k :: ks, last, pw, hl => by
    have pw' := List.pairwise_cons.1 pw
    simp only [loopD, ← Array.getElem?_toList]
    cases hk : p.clauses.toList[k]? with
    | none =>
      have : clauseAt sem args p.clauses.toList k = ⟨[], .done⟩ := by simp only [clauseAt, hk]
      simp only [chain, this, List.nil_append]
      exact loopD_result hc ok ex pw'.2 hl
    | some c =>
      have mc := List.mem_of_getElem? hk
      simp only
      cases hσ : headMatch args c.head.toList (fun _ => default) with
      | none =>
        have : clauseAt sem args p.clauses.toList k = ⟨[], .done⟩ := by simp only [clauseAt, hk, clause_nohead hσ]
        simp only [chain, this, List.nil_append]
        exact loopD_result hc ok ex pw'.2 hl
      | some σ =>
        obtain ⟨e1, hl'⟩ := clauseD_eq ok hl hk hσ
        obtain ⟨r, er, hr⟩ := clause_first hc (ok.det c mc) hσ
        have ec : clauseAt sem args p.clauses.toList k = ⟨r.ans.map fun τ => c.outs.toList.map (evalE τ), r.st⟩ := by
          simp only [clauseAt, hk, er]
        simp only [e1]
        have ih := loopD_result hc ok ex pw'.2 hl'
        have pre := prefix_chain (clauseAt sem args p.clauses.toList) k ks .done
        rw [ec] at pre
        obtain ⟨as, st⟩ := r
        cases as with
        | cons x l =>
          rw [hr.ok x l rfl]
          obtain ⟨t, ht⟩ := pre
          refine ⟨fun y m h => ?_, fun h => ?_⟩
          · rw [← ht] at h; simp at h; simp [h.1]
          · rw [← ht] at h; simp at h
        | nil =>
          simp only [chain, ec, List.map_nil, List.nil_append]
          cases st with
          | done =>
            rw [hr.no rfl rfl]
            simp only
            split
            · rename_i he
              have : chain (clauseAt sem args p.clauses.toList) ks .done = ⟨[], .done⟩ := by
                refine chain_none fun k' hk' => ?_
                simp only [clauseAt]
                split
                · rename_i c' hc'
                  rcases ex he k k' c c' (pw'.1 k' hk') hk hc' with h | h
                  · rw [hσ] at h; cases h
                  · exact clause_nohead h
                · rfl
              rw [this]; exact ⟨by simp, fun _ _ => rfl⟩
            · exact ih
          | cut => rw [hr.cut rfl rfl]; exact ⟨by simp, fun _ _ => rfl⟩
          | stop => exact ⟨by simp, by simp⟩

/-- `uniq` の手続き。答えが高々 1 つで、打ち切らずに終わる時だけ述べる。 -/
theorem loopU_result {ps sem fast} {p : Proc} {args} (hc : Callees ps sem fast) (ok : ClausesOK ps p)
    (nc : ∀ c ∈ p.clauses.toList, hasCut c = false) :
    ∀ {ks last got}, LastOK fast p args last →
      (chain (clauseAt sem args p.clauses.toList) ks .done).st ≠ .stop →
      (chain (clauseAt sem args p.clauses.toList) ks .done).ans.length + got.toList.length ≤ 1 →
      loopU fast p args ks last got =
        match (got.toList ++ (chain (clauseAt sem args p.clauses.toList) ks .done).ans) with
        | a :: _ => .ok a
        | [] => .no
  | [], last, got, _, _, _ => by cases got <;> simp [loopU, chain]
  | k :: ks, last, got, hl, hs, h1 => by
    simp only [loopU, ← Array.getElem?_toList]
    cases hk : p.clauses.toList[k]? with
    | none =>
      have : clauseAt sem args p.clauses.toList k = ⟨[], .done⟩ := by simp only [clauseAt, hk]
      simp only [chain, this, List.nil_append] at hs h1 ⊢
      exact loopU_result hc ok nc hl hs h1
    | some c =>
      have mc := List.mem_of_getElem? hk
      simp only
      cases hσ : headMatch args c.head.toList (fun _ => default) with
      | none =>
        have : clauseAt sem args p.clauses.toList k = ⟨[], .done⟩ := by simp only [clauseAt, hk, clause_nohead hσ]
        simp only [chain, this, List.nil_append] at hs h1 ⊢
        exact loopU_result hc ok nc hl hs h1
      | some σ =>
        obtain ⟨e1, hl'⟩ := clauseD_eq ok hl hk hσ
        have hr := bodyD_first (σ := σ) hc (ok.det c mc)
        have nst := body_ncut (callee := sem) (is := c.body.toList) (σ := σ) (by simpa [hasCut] using nc c mc) hc.ncut
        have ec : clauseAt sem args p.clauses.toList k =
            ⟨(body sem c.body.toList σ).ans.map fun τ => c.outs.toList.map (evalE τ), (body sem c.body.toList σ).st⟩ := by
          simp only [clauseAt, hk, clause, hσ]
        generalize body sem c.body.toList σ = r at hr nst ec
        obtain ⟨as, st⟩ := r
        simp only [chain, ec] at hs h1 ⊢
        cases st with
        | cut => exact absurd rfl nst
        | stop => exact absurd rfl hs
        | done =>
          simp only [e1] at hs h1 ⊢
          cases as with
          | nil =>
            simp only [List.map_nil, List.nil_append] at hs h1 ⊢
            rw [hr.no rfl rfl]
            exact loopU_result hc ok nc hl' hs h1
          | cons x l =>
            rw [hr.ok x l rfl]
            simp only [List.map_cons, List.cons_append, List.length_cons, List.length_append, List.length_map] at h1
            cases got with
            | some g => simp at h1
            | none =>
              have l0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst l0
              simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.cons_append,
                List.nil_append, Option.toList_none]
              rw [loopU_result hc ok nc hl' hs (by simp at h1 ⊢; omega)]
              simp
where
  /-- `!` のない本体は「`!` を通った」で終わらない。 -/
  body_ncut {callee : Callee} : ∀ {is σ}, is.any isCut = false → (∀ q v, (callee q v).st ≠ .cut) →
      (body callee is σ).st ≠ .cut
    | [], σ, _, _ => by simp [body]
    | i :: is, σ, h, hq => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [body]
      split
      · rename_i q ins outs
        have : ∀ (as : List (List V)) st, st ≠ .cut → (chain (fun os => match matchPs σ os outs.toList with
            | some τ => body callee is τ
            | none => ⟨[], .done⟩) as st).st ≠ .cut := by
          intro as st hst
          induction as with
          | nil => exact hst
          | cons a as ih =>
            have fa : (match matchPs σ a outs.toList with
              | some τ => body callee is τ
              | none => (⟨[], .done⟩ : Res Env)).st ≠ .cut := by
              split
              · exact body_ncut h.2 hq
              · simp
            simp only [chain]
            split
            · exact ih
            · exact fa
        exact this _ _ (hq _ _)
      · simp [isCut] at h
      · split
        · exact body_ncut h.2 hq
        · simp
        · simp

/-! ## 索引 -/

theorem chain_congr {f g : α → Res β} : ∀ {as st}, (∀ a ∈ as, f a = g a) → chain f as st = chain g as st
  | [], _, _ => rfl
  | a :: as, st, h => by
    simp only [chain, h a (by simp), chain_congr (st := st) (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem chain_map {f : β → Res γ} {g : α → β} : ∀ {as st}, chain f (as.map g) st = chain (fun a => f (g a)) as st
  | [], _ => rfl
  | a :: as, st => by simp only [List.map_cons, chain, chain_map (as := as)]

theorem chain_range {sem args} : ∀ (cs : List Code) st,
    chain (clauseAt sem args cs) (List.range cs.length) st = chain (clause sem args) cs st
  | [], _ => rfl
  | c :: cs, st => by
    rw [List.length_cons, List.range_succ_eq_map]
    have h0 : clauseAt sem args (c :: cs) 0 = clause sem args c := by simp [clauseAt]
    have h1 : chain (clauseAt sem args (c :: cs)) ((List.range cs.length).map Nat.succ) st = chain (clause sem args) cs st := by
      rw [chain_map, ← chain_range cs st]
      exact chain_congr fun k _ => by simp [clauseAt]
    simp only [chain, h0, h1]

/-- 頭の合わない節を飛ばしても、結果は同じ。 -/
theorem chain_filter {f : α → Res β} {keep : α → Bool} : ∀ {as st}, (∀ a ∈ as, keep a = false → f a = ⟨[], .done⟩) →
    chain f (as.filter keep) st = chain f as st
  | [], _, _ => rfl
  | a :: as, st, h => by
    have ih := chain_filter (st := st) (as := as) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.filter_cons]
    split
    · simp only [chain, ih]
    · rename_i k
      simp only [chain, h a (by simp) (by simpa using k), ih, List.nil_append]

/-- 頭の 1 つが合わなければ、節の頭は合わない。 -/
theorem headMatch_none {args : List V} : ∀ {hs : List (Nat × Pat)} {jp σ}, jp ∈ hs →
    (∀ v, args[jp.1]? = some v → ∀ σ, matchP σ v jp.2 = none) → headMatch args hs σ = none
  | [], _, _, h, _ => by simp at h
  | (j, p) :: hs, jp, σ, h, n => by
    simp only [headMatch]
    split
    · rename_i v hv
      rcases List.mem_cons.1 h with rfl | h
      · rw [n v hv]; rfl
      · cases matchP σ v p with
        | none => rfl
        | some τ => exact headMatch_none h n
    · rfl

/-- 索引の構成子と違う値は、頭に合わない。 -/
theorem fnAt_none {args c j f} (h : fnAt c j = some f) (n : ∀ as, args[j]? ≠ some (V.mk f as)) (σ) :
    headMatch args c.head.toList σ = none := by
  simp only [fnAt] at h
  split at h
  · rename_i i f' ps e
    cases h
    have hj := List.find?_some e
    simp only [beq_iff_eq] at hj; subst hj
    refine headMatch_none (List.mem_of_find?_eq_some e) fun v hv σ => ?_
    obtain ⟨ps⟩ := ps
    cases v with
    | int _ => simp [matchP]
    | mk g as =>
      simp only [matchP]
      split
      · rename_i e; rw [← e.1] at hv; exact absurd hv (n as)
      · rfl
  · cases h

theorem keepIdx_sorted (p keep) : (keepIdx p keep).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem keepIdx_chain {sem args} {p : Proc} {keep : Code → Bool}
    (h : ∀ c ∈ p.clauses.toList, keep c = false → headMatch args c.head.toList (fun _ => default) = none) :
    chain (clauseAt sem args p.clauses.toList) (keepIdx p keep) .done = chain (clause sem args) p.clauses.toList .done := by
  rw [← chain_range]
  refine chain_filter fun k hk n => ?_
  simp only [clauseAt]
  split
  · rename_i c hc
    simp only [hc] at n
    exact clause_nohead (h c (List.mem_of_getElem? hc) n)
  · rfl

theorem cands_ok {p : Proc} (ok : idxOK p = true) (args : List V) :
    ∃ keep, cands p args = keepIdx p keep ∧
      ∀ c ∈ p.clauses.toList, keep c = false → headMatch args c.head.toList (fun _ => default) = none := by
  simp only [idxOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨all, ok⟩ := ok
  simp only [cands]
  split at ok
  · rename_i e
    exact ⟨_, all, by simp⟩
  · rename_i j e
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨h1, h2⟩, h3⟩ := ok
    -- `args` に `j` 番目がなければ、`j` を見る節はどれも合わない
    have skip : ∀ c f, fnAt c j = some f → (∀ as, args.getD j default ≠ V.mk f as) →
        headMatch args c.head.toList (fun _ => default) = none := by
      intro c f hf n
      refine fnAt_none hf (fun as e => n as ?_) _
      simp [List.getD_eq_getElem?_getD, e]
    split
    · rename_i f as ev
      cases hi : p.index[f]? with
      | some ks =>
        refine ⟨fun c => (fnAt c j).all (· == f), ?_, fun c _ n => ?_⟩
        · have := h2 (f, ks) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hi)
          rw [Std.HashMap.getD_eq_getD_getElem?, hi]; exact this
        · cases hf : fnAt c j with
          | none => simp [hf] at n
          | some g =>
            refine skip c g hf fun as' e' => ?_
            rw [ev] at e'; cases e'
            simp [hf] at n
      | none =>
        refine ⟨fun c => (fnAt c j).isNone, ?_, fun c hc n => ?_⟩
        · rw [Std.HashMap.getD_eq_getD_getElem?, hi]; exact h1
        · cases hf : fnAt c j with
          | none => simp [hf] at n
          | some g =>
            refine skip c g hf fun as' e' => ?_
            rw [ev] at e'; cases e'
            have := h3 c hc
            simp only [hf] at this
            rw [Std.HashMap.contains_eq_isSome_getElem?, hi] at this
            cases this
    · rename_i n ev
      refine ⟨fun c => (fnAt c j).isNone, h1, fun c _ n => ?_⟩
      cases hf : fnAt c j with
      | none => simp [hf] at n
      | some g => exact skip c g hf fun as' e' => by rw [ev] at e'; cases e'

/-! ## 手続き -/

theorem finish_ncut (p r) : (finish p r).st ≠ .cut := by
  simp only [finish]
  (repeat' split) <;> simp_all

theorem solve_ncut (ps) : ∀ n q v, (Sem.solve ps n q v).st ≠ .cut
  | 0, _, _ => by simp [Sem.solve]
  | n + 1, q, v => by
    simp only [Sem.solve]; split
    · simp
    · split
      · simp
      · exact finish_ncut _ _

theorem orderedPairs_idx : ∀ {cs : List α} {i j : Nat} {a b}, i < j → cs[i]? = some a → cs[j]? = some b → (a, b) ∈ orderedPairs cs
  | [], _, _, _, _, _, h, _ => by simp at h
  | c :: cs, i, j, a, b, l, hi, hj => by
    match i, j with
    | _, 0 => omega
    | 0, j + 1 =>
      simp at hi hj; subst hi
      simp [orderedPairs, List.mem_of_getElem? hj]
    | i + 1, j + 1 =>
      simp at hi hj
      simp [orderedPairs, orderedPairs_idx (by omega) hi hj]

/-- 手続きの結果の関係から、答えの列の関係を出す。 -/
theorem result_upto {r : Res α} {d : D α} (h : Result r d) (l : r.ans.length ≤ 1) :
    Upto ⟨r.ans, if r.st = .cut then .done else r.st⟩ d.toRes := by
  obtain ⟨as, st⟩ := r
  match as, l with
  | [], _ =>
    cases st with
    | stop => exact upto_nil _
    | done => rw [h.2 rfl (by simp)]; exact Upto.refl _
    | cut => rw [h.2 rfl (by simp)]; exact Upto.refl _
  | [x], _ =>
    rw [h.1 x [] rfl]
    cases st with
    | stop => exact .inr ⟨rfl, List.prefix_refl _⟩
    | done => exact Upto.refl _
    | cut => exact Upto.refl _

theorem copyBody_refl : ∀ is : List Instr, copyBody id is is = true
  | [] => rfl
  | i :: is => by
    simp only [copyBody, copyBody_refl is, Bool.and_true]
    cases i <;> simp [copyI]

theorem copyC_refl (c : Code) : copyC id c c = true := by simp [copyC, copyBody_refl]

theorem copyCs_refl : ∀ cs : List Code, copyCs id cs cs = true
  | [] => rfl
  | c :: cs => by simp [copyCs, copyC_refl, copyCs_refl cs]

/-- 手続きを 1 回呼ぶ所。中の呼び出しは `fast`。 -/
def step (ps : Array Proc) (fast : Callee) : Callee := fun q args => match ps[q]? with
  | none => ⟨[], .stop⟩
  | some p => if p.bad.isSome then ⟨[], .stop⟩ else proc fast p args

theorem step_fast {ps live} (cert : fastB ps live = true) {n} {fast : Callee}
    (ih : ∀ q v, Upto (Sem.solve ps n q v) (fast q v)) :
    ∀ q v, Upto (Sem.solve ps (n + 1) q v) (step ps fast q v) := by
  simp only [fastB, Bool.and_eq_true] at cert
  obtain ⟨cert, fok⟩ := cert
  intro q args
  have one := amo_sound cert (n + 1) q args
  simp only [Sem.solve, step] at one ⊢
  cases hp : ps[q]? with
  | none => exact Upto.refl _
  | some p =>
    have mp : p ∈ ps.toList := List.mem_of_getElem? (Array.getElem?_toList ▸ hp)
    simp only [hp] at one ⊢
    split
    · exact Upto.refl _
    · rename_i nb
      simp only [nb, Bool.false_eq_true, ite_false] at one
      have ok := List.all_eq_true.1 fok p mp
      simp only [nb, Bool.false_or, fastOK, Bool.and_eq_true] at ok
      obtain ⟨hidx, ok⟩ := ok
      obtain ⟨keep, ck, skip⟩ := cands_ok hidx args
      have hc : Callees ps (Sem.solve ps n) fast := ⟨ih, fun q v h => amo_sound cert n q v h, solve_ncut ps n⟩
      have hch := keepIdx_chain (sem := Sem.solve ps n) skip
      have hoo : oneOf ps q = p.amo := by simp only [oneOf, hp]
      simp only [proc, ck]
      by_cases am : p.amo = true
      · have one := one (hoo.trans am)
        simp only [am, ite_true, Bool.and_eq_true, List.all_eq_true] at ok ⊢
        obtain ⟨cl, un⟩ := ok
        have cok : ClausesOK ps p := by
          refine ⟨fun c hc => (cl c hc).1.1, fun c hc => (cl c hc).1.2, fun c hc i hi => ?_⟩
          have := (cl c hc).2
          simp only [hi] at this
          split at this
          · rename_i ci e; exact ⟨ci, e, this⟩
          · cases this
        have l0 : LastOK fast p args none := by intro i r h; cases h
        rw [← hch] at one ⊢
        by_cases u : p.uniq = true
        · have res := loopU_result hc cok (by
              simp only [u, Bool.not_true, Bool.false_or, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at un
              exact un) (ks := keepIdx p keep) (got := none) l0
          simp only [finish, u, ite_true]
          generalize chain _ _ _ = r at res
          by_cases h : (if r.st = .cut then St.done else r.st) = .stop ∨ 2 ≤ r.ans.length
          · simp only [h, ite_true]; exact upto_nil _
          · simp only [h, ite_false]
            simp only [not_or] at h
            rw [res (fun e => h.1 (by simp [e])) (by simp; omega)]
            refine result_upto ⟨fun x l e => ?_, fun e _ => ?_⟩ (by omega)
            · simp [e]
            · simp [e]
        · have ex : p.excl = true → ∀ (i j : Nat) (ci cj : Code), i < j → p.clauses.toList[i]? = some ci → p.clauses.toList[j]? = some cj →
              headMatch args ci.head.toList (fun _ => default) = none ∨
              headMatch args cj.head.toList (fun _ => default) = none :=
            fun e i j ci cj l h1 h2 => excl_sound cert hp e (orderedPairs_idx l h1 h2) args
          have res := loopD_result (args := args) hc cok ex (keepIdx_sorted p keep) l0
          simp only [Bool.not_eq_true] at u
          simp only [finish, u, Bool.false_eq_true, ite_false] at one ⊢
          split
          · -- 1 つ目の答えだけの版
            generalize chain _ _ _ = r at res
            obtain ⟨as, st⟩ := r
            cases as with
            | nil => exact result_upto (r := ⟨[], st⟩) res (by simp)
            | cons x l => rw [res.1 x l rfl]; exact Upto.refl _
          · rename_i nf
            simp only [nf, Bool.false_eq_true, ite_false] at one
            exact result_upto res one
      · simp only [Bool.not_eq_true] at am
        simp only [am, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at ok ⊢
        simp only [finish, ok.1, ok.2, Bool.false_eq_true, ite_false]
        rw [keepIdx_chain skip]
        have u := clauses_upto (to := id) ih args (copyCs_refl p.clauses.toList)
        rcases u with ⟨s, e⟩ | ⟨s, pre⟩
        · rw [← e]; exact Upto.refl _
        · refine .inr ⟨by simp [s], pre⟩

theorem solve_fast {ps live} (cert : fastB ps live = true) :
    ∀ n q v, Upto (Sem.solve ps n q v) (solve ps n q v) := by
  intro n
  induction n with
  | zero => intro q v; exact Upto.refl _
  | succ n ih => exact step_fast cert ih

/-- **速い実行の正しさ。** 意味が打ち切らずに終わるなら、速い実行の答えの列（順と重複も）は同じ。
打ち切るなら、それまでの答えは速い実行の答えの先頭と同じ。 -/
theorem fast_sound {ps : Array Proc} {live : List Meet} (cert : fastB ps live = true) (n : Nat) (q : Code) :
    ((Sem.query ps n q).st ≠ .stop → query ps n q = Sem.query ps n q) ∧
      (Sem.query ps n q).ans <+: (query ps n q).ans := by
  have u := (body_upto (to := id) (σ := fun _ => default) (solve_fast cert n) (copyBody_refl q.body.toList)).map
    fun τ => q.outs.toList.map (evalE τ)
  have u : Upto (Sem.query ps n q) (query ps n q) := u
  rcases u with ⟨_, e⟩ | ⟨s, p⟩
  · exact ⟨fun _ => e.symm, by rw [e]; exact List.prefix_refl _⟩
  · exact ⟨fun h => absurd s h, p⟩

end PrologMercury.Fast
