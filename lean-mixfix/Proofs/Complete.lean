import Proofs.Sound

/-!
# 構文解析の完全性

宣言の検査を通った表では、仕様で読める木を、実装が必ず返す。燃料も足りる。
仕様には「どこで切るか」の選び方が残っているが、実装が返す木は 1 つなので、読み方が 1 つであることも出る。

仕様の導出についての帰納法で示す。`expr` の主張は `Proofs/Read.lean` の `Reads` と同じ形で、
「読むと、その木を左の式として `loop` に入る」。
-/
namespace Mixfix.Spec

variable {ops : Ops}

/-- 式の続きにならない語なら、どこでも切ってよい。 -/
theorem stops_of_stop {m level : Nat} {t : Token} (h : Stop ops t.text) : Stops ops m level (some t) := by
  rintro ⟨t', e, h'⟩
  cases e
  rw [h.1] at h'
  obtain ⟨app, _, h1, _⟩ := h'
  have := (startsArg_iff.1 h1).2.1
  rw [h.2 app] at this; cases this

/-- 切ってよい所で、`loop` は止まる。 -/
theorem loop_stops {m level : Nat} {T : List Token} {eof : Pos} (h : Stops ops m level T.head?)
    (f : Nat) (t : Tree) : loop ops (f + 1) m t level ⟨T, eof⟩ = .ok (t, ⟨T, eof⟩) := by
  unfold loop; simp only [Ops.lookup_infixOf, Ops.lookup_juxta]
  cases T with
  | nil => rfl
  | cons a T =>
    dsimp only
    cases hi : ops.infixOf a.text with
    | some o =>
      dsimp only
      refine ite_eq_left ?_
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      apply Classical.byContradiction
      intro hc
      exact h ⟨a, rfl, by rw [hi]; exact ⟨by omega, by omega⟩⟩
    | none =>
      dsimp only
      cases hx : ops.juxta with
      | none => rfl
      | some app =>
        dsimp only
        refine ite_eq_left ?_
        apply Classical.byContradiction
        intro hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
          not_or, Nat.not_lt, Bool.not_eq_false] at hc
        obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hc
        exact h ⟨a, rfl, by rw [hi]; exact ⟨app, hx, startsArg_iff.2 ⟨by simpa using h0, h2, h1⟩, h3, h4⟩⟩

/-- 引数やリストの要素は、`,` で切れる。 -/
theorem stops_comma (ht : Table ops) {level : Nat} {t : Token} (hw : t.text = ",") :
    Stops ops argLevel level (some t) := by
  rintro ⟨t', e, h⟩
  cases e
  cases hi : ops.infixOf t.text with
  | some q =>
    rw [hi] at h
    obtain ⟨h1, h2, _, h4⟩ := infixOf_some hi
    have := (ht.fine q h1 h2).commaPrec (by rw [h4, hw])
    have := h.1; omega
  | none =>
    rw [hi] at h
    obtain ⟨app, _, h1, _⟩ := h
    have := (startsArg_iff.1 h1).2.1
    rw [hw, not_arg_comma ht] at this; cases this

/-- `]` から始まる式はない。 -/
theorem expr_close (ht : Table ops) {f m : Nat} {a : Token} {T : List Token} {eof : Pos} {r}
    (ha : a.text = "]") (h : expr ops f m ⟨a :: T, eof⟩ = .ok r) : False := by
  cases f with
  | zero => unfold expr at h; exact fail_ok h
  | succ f =>
    unfold expr at h
    have h1 := prefixOf_bad ht (w := "]") (.inl (by decide))
    simp [ha, h1, isName] at h
    exact fail_ok h

section
variable (ops : Ops)

def CExpr (m : Nat) (next : Option Token) (ws : Words) (t : Hedge Unit) (level : Nat) : Prop :=
  ∀ R eof f, R.head? = next → Joined (ws ++ R) → 2 * ws.length + 2 ≤ f →
    ∃ t' f', expr ops f m ⟨ws ++ R, eof⟩ = loop ops f' m t' level ⟨R, eof⟩ ∧ t'.erase = t ∧
      f ≤ f' + ws.length

def CInner (ns : List String) (ws : Words) (cs : List (Hedge Unit)) : Prop :=
  ∀ o, (∀ n ∈ ns, n ∈ o.names.tail) → o ∈ ops → o.isOp → ∀ next ws₂ cs₂,
    (∀ R eof f stop, R.head? = next → Joined (ws₂ ++ R) → 2 * ws₂.length + 3 ≤ f →
      ∃ es p, holes ops f o [] stop ⟨ws₂ ++ R, eof⟩ = .ok (es, p, ⟨R, eof⟩) ∧ es.map Hedge.erase = cs₂) →
    ∀ R eof f stop, R.head? = next → Joined (ws ++ ws₂ ++ R) → 2 * (ws.length + ws₂.length) + 3 ≤ f →
      ∃ es p, holes ops f o ns stop ⟨ws ++ ws₂ ++ R, eof⟩ = .ok (es, p, ⟨R, eof⟩) ∧
        es.map Hedge.erase = cs ++ cs₂

def CRight (o : Op) (next : Option Token) (ws : Words) (cs : List (Hedge Unit)) : Prop :=
  ∀ R eof f stop, R.head? = next → Joined (ws ++ R) → 2 * ws.length + 3 ≤ f →
    ∃ es p, holes ops f o [] stop ⟨ws ++ R, eof⟩ = .ok (es, p, ⟨R, eof⟩) ∧ es.map Hedge.erase = cs

def CTail (ws : Words) (t : Hedge Unit) : Prop :=
  ∀ R eof f start, Joined (ws ++ R) → 2 * ws.length + 1 ≤ f →
    ∃ t', listTail ops f start ⟨ws ++ R, eof⟩ = .ok (t', ⟨R, eof⟩) ∧ t'.erase = t

def CArgs (ws : Words) (cs : List (Hedge Unit)) : Prop :=
  (cs = [] → ∃ z, ws = [z] ∧ z.text = "]") ∧
  (cs ≠ [] → ∀ R eof f, Joined (ws ++ R) → 2 * ws.length + 1 ≤ f →
    ∃ es p, items ops f ⟨ws ++ R, eof⟩ = .ok (es, p, ⟨R, eof⟩) ∧ es.map Hedge.erase = cs)
end

/-- 切ってよい所なら、`expr` はちょうどその語の列を読む。 -/
theorem CExpr.done {m next ws t level} (h : CExpr ops m next ws t level) (hs : Stops ops m level next)
    {R eof f} (hR : R.head? = next) (hj : Joined (ws ++ R)) (hf : 2 * ws.length + 2 ≤ f) :
    ∃ t', expr ops f m ⟨ws ++ R, eof⟩ = .ok (t', ⟨R, eof⟩) ∧ t'.erase = t := by
  obtain ⟨t', f', e, h1, h2⟩ := h R eof f hR hj hf
  obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
  exact ⟨t', by rw [e, loop_stops (hR ▸ hs)], h1⟩

theorem expr_ne {m next ws t level} (h : Expr ops m next ws t level) : ws ≠ [] := by
  cases h <;> simp

theorem args_ne {ws cs} (h : Args ops ws cs) : ws ≠ [] := by
  cases h <;> simp

theorem CArgs.children (ht : Table ops) {ws cs} (h : CArgs ops ws cs) (hw : ws ≠ []) {R eof f}
    (hj : Joined (ws ++ R)) (hf : 2 * ws.length + 2 ≤ f) :
    ∃ es p, children ops f ⟨ws ++ R, eof⟩ = .ok (es, p, ⟨R, eof⟩) ∧ es.map Hedge.erase = cs := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  by_cases hc : cs = []
  · obtain ⟨z, rfl, hz⟩ := h.1 hc
    refine ⟨[], z.span.stop, ?_, hc.symm⟩
    unfold Mixfix.children
    simp [hz]; rfl
  · obtain ⟨es, p, e, h1⟩ := h.2 hc R eof g hj (by omega)
    refine ⟨es, p, ?_, h1⟩
    unfold Mixfix.children
    cases ws with
    | nil => exact absurd rfl hw
    | cons a ws =>
      have : a.text ≠ "]" := by
        intro ha
        cases g with
        | zero => unfold items at e; exact fail_ok e
        | succ g =>
          unfold items at e
          obtain ⟨_, h1, _⟩ := bind_ok e
          exact expr_close ht ha h1
      simp only [List.cons_append, beq_iff_eq, this, ite_false]
      exact e

/-- リストの `[` の後ろに、`]` から始まらない式が来たとき。 -/
theorem listTail_step (ht : Table ops) {f : Nat} {ws T : List Token} {eof start : Pos} {h : Tree} {s : State}
    (hw : ws ≠ []) (he : expr ops f argLevel ⟨ws ++ T, eof⟩ = .ok (h, s)) :
    listTail ops (f + 1) start ⟨ws ++ T, eof⟩ =
      (match s.toks with
        | c :: more =>
          if c.text == "," then
            if more.head?.any (·.text == "]") then s.fail "',' の後ろに要素が必要です"
            else do
              let (tail, s) ← listTail ops f c.span.stop { s with toks := more }
              return (.node ⟨start, tail.ann.stop⟩ (.mix "[_|_]") [h, tail], s)
          else if c.text == "|" then do
            let (tail, s) ← expr ops f argLevel { s with toks := more }
            let (sp, s) ← s.expect "]" "リスト"
            return (.node ⟨start, sp.stop⟩ (.mix "[_|_]") [h, tail], s)
          else if c.text == "]" then
            return (.node ⟨start, c.span.stop⟩ (.mix "[_|_]") [h, .node c.span (.sym "[]") []],
              { s with toks := more })
          else s.fail "','、'|'、']' のどれかが必要です"
        | [] => s.fail "']' が必要です") := by
  cases ws with
  | nil => exact absurd rfl hw
  | cons a ws =>
    have ha : a.text ≠ "]" := fun ha => expr_close ht ha he
    conv => lhs; unfold listTail
    simp only [List.cons_append, beq_iff_eq, ha, ite_false]
    rw [List.cons_append] at he
    rw [he]
    rfl

mutual

theorem cExpr (ht : Table ops) : ∀ {m next ws t level}, Expr ops m next ws t level →
    CExpr ops m next ws t level
  | m, _, _, _, _, .name (x := x) hn hb => by
    intro R eof f hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨hi, hr⟩ := isName_iff.1 hn
    obtain ⟨n1, n2, n3, _⟩ := isName_ne hi
    refine ⟨.node x.span (.sym x.text) [], g, ?_, by rw [erase_node]; rfl, by simp⟩
    unfold expr
    cases R with
    | nil => simp [prefixOf_free ht hr, n1, n2, n3, hr, hi]
    | cons a as =>
      have := hb a (by rw [← hR]; rfl)
      have h' : (a.text == "[" && !a.detached) = false := by
        by_cases h : a.text = "["
        · simp [h, this h]
        · simp [h]
      simp [prefixOf_free ht hr, n1, n2, n3, hr, hi, h']
  | m, _, _, _, _, .node (f := x) (b := b) (ws := ws) hn hb hd ha => by
    intro R eof f hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_cons] at hf
    obtain ⟨hi, hr⟩ := isName_iff.1 hn
    obtain ⟨es, p, e, h1⟩ := (cArgs ht ha).children ht (args_ne ha) (R := R) (eof := eof) (f := g)
      hj.tail.tail (by omega)
    exact ⟨_, g, expr_args ht hr hi hb hd e, by rw [erase_node, h1],
      by simp only [List.length_cons]; omega⟩
  | m, _, _, _, _, .paren (a := a) (b := b) (ws := ws) ha hb he => by
    intro R eof f hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have e0 : a :: ws ++ [b] ++ R = a :: ws ++ b :: R := by simp
    rw [e0] at hj ⊢
    obtain ⟨t', e, h1⟩ := (cExpr ht he).done (stops_of_stop (stop_close ht (.inl hb))) (R := b :: R)
      (eof := eof) (f := g) rfl hj.tail (by omega)
    exact ⟨t', g, expr_paren ht ha hb e, h1, by simp only [List.length_append, List.length_cons]; omega⟩
  | m, _, _, _, _, .anon (x := x) hw hg => by
    intro R eof f hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨.node x.span (.sym "_") [], g, ?_, by rw [erase_node]; rfl, by simp⟩
    have h1 := prefixOf_bad ht (w := "_") (.inl (by decide))
    have h2 : (R.head?.any fun n => n.glued && n.text.toList.head?.any isWordChar) = false := by
      rw [← Bool.not_eq_true]
      intro h
      apply hg
      rw [← hR]
      cases R with
      | nil => simp at h
      | cons a as =>
        simp only [List.head?_cons, Option.any_some, Bool.and_eq_true, Option.any_eq_true] at h
        obtain ⟨h1, c, h2, h3⟩ := h
        exact ⟨a, rfl, h1, c, h2, h3⟩
    unfold expr
    simp [hw, h1, h2]
  | m, _, _, _, _, .list (a := a) (ws := ws) ha hl => by
    intro R eof f hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_cons] at hf
    obtain ⟨t', e, h1⟩ := cTail ht hl R eof g a.span.start hj.tail (by omega)
    exact ⟨t', g, expr_list ht ha e, h1, by simp only [List.length_cons]; omega⟩
  | m, next, _, _, _, .prefixOp (o := o) (x := x) (ws₁ := w1) (ws₂ := w2) hp hm hi hr => by
    intro R eof f hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    obtain ⟨m1, m2, _, _⟩ := prefixOf_some hp
    obtain ⟨es, p, e, h1⟩ := cInner ht hi o (fun _ h => h) m1 m2 next w2 _ (cRight ht hr) R eof g
      x.span.stop hR hj.tail (by omega)
    exact ⟨_, g, expr_prefix (T := w1 ++ w2) hp hm e, by rw [erase_node, h1],
      by simp only [List.length_append, List.length_cons]; omega⟩
  | m, next, _, _, _, .infixOp (o := o) (x := x) (wsl := wl) (ws₁ := w1) (ws₂ := w2) hp hl hm hll hi hr => by
    intro R eof f hR hj hf
    simp only [List.length_append, List.length_cons] at hf
    obtain ⟨m1, m2, _, _⟩ := infixOf_some hp
    have e0 : wl ++ x :: w1 ++ w2 ++ R = wl ++ (x :: (w1 ++ w2) ++ R) := by simp
    rw [e0] at hj ⊢
    obtain ⟨l', f', e, h1, h2⟩ := cExpr ht hl (x :: (w1 ++ w2) ++ R) eof f rfl hj (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    obtain ⟨es, p, e2, h3⟩ := cInner ht hi o (fun _ h => h) m1 m2 next w2 _ (cRight ht hr) R eof g
      x.span.stop hR hj.right.tail (by omega)
    exact ⟨_, g, by rw [e]; exact loop_infix hp hm hll e2, by rw [erase_node, List.map_cons, h1, h3]; rfl,
      by simp only [List.length_append, List.length_cons]; omega⟩
  | m, next, _, _, _, .app (app := o) (wsf := wf) (t := x) (wsa := wa) hx hf' hi hs hm hl ha hst => by
    intro R eof f hR hj hf
    simp only [List.length_append, List.length_cons] at hf
    have hlen : 0 < wf.length := List.length_pos_iff.2 (expr_ne hf')
    have e0 : wf ++ x :: wa ++ R = wf ++ (x :: wa ++ R) := by simp
    rw [e0] at hj ⊢
    obtain ⟨l', f', e, h1, h2⟩ := cExpr ht hf' (x :: wa ++ R) eof f rfl hj (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    obtain ⟨a', e2, h3⟩ := (cExpr ht ha).done hst (R := R) (eof := eof) (f := g) hR hj.right
      (by simp only [List.length_cons]; omega)
    refine ⟨.node ⟨l'.ann.start, a'.ann.stop⟩ (.mix o.pattern) [l', a'], g, ?_,
      by simp only [erase_node, List.map_cons, List.map_nil, h1, h3],
      by simp only [List.length_append, List.length_cons]; omega⟩
    rw [e]
    obtain ⟨hd, s1, s2⟩ := startsArg_iff.1 hs
    have s3 : (x.text == "_" && x.glued) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq]; exact s2
    rw [List.cons_append] at e2 ⊢
    conv => lhs; unfold loop
    simp only [Ops.lookup_infixOf, Ops.lookup_juxta, hi, hx, hd, s3, s1, e2, Nat.not_lt.2 hm, Nat.not_lt.2 hl, bind, Except.bind]
    simp

theorem cInner (ht : Table ops) : ∀ {ns ws cs}, Inner ops ns ws cs → CInner ops ns ws cs
  | _, _, _, .nil => by
    intro o _ _ _ next w2 c2 hr R eof f stop hR hj hf
    exact hr R eof f stop hR hj (by simpa using hf)
  | _, _, _, .cons (x := x) (ns := ns) (ws := ws) (ws' := ws') he hi => by
    intro o hns ho hk next w2 c2 hr R eof f stop hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    have e0 : ws ++ x :: ws' ++ w2 ++ R = ws ++ x :: (ws' ++ w2 ++ R) := by simp
    rw [e0] at hj ⊢
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done (stops_of_stop (stop_inner ht ho hk (hns _ (by simp))))
      (R := x :: (ws' ++ w2 ++ R)) (eof := eof) (f := g) rfl hj (by omega)
    obtain ⟨es, p, e2, h2⟩ := cInner ht hi o (fun n hn => hns n (by simp [hn])) ho hk next w2 c2 hr R eof g
      x.span.stop hR hj.right.tail (by omega)
    refine ⟨t' :: es, p, ?_, by rw [List.map_cons, h1, h2]; rfl⟩
    unfold holes
    simp only [e1, bind, Except.bind, State.expect, beq_self_eq_true, ite_true, pure, Except.pure, e2]

theorem cRight (ht : Table ops) : ∀ {o next ws cs}, RightEnd ops o next ws cs → CRight ops o next ws cs
  | _, _, _, _, .closed h => by
    intro R eof f stop hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨[], stop, ?_, rfl⟩
    unfold holes
    simp [h]; rfl
  | _, _, _, _, .opened h he hs => by
    intro R eof f stop hR hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done hs (R := R) (eof := eof) (f := g) hR hj (by omega)
    refine ⟨[t'], t'.ann.stop, ?_, by simp [h1]⟩
    unfold holes
    simp [h, e1, bind, Except.bind]; rfl

theorem cTail (ht : Table ops) : ∀ {ws t}, ListTail ops ws t → CTail ops ws t
  | _, _, .nil (z := z) h => by
    intro R eof f start hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨.node ⟨start, z.span.stop⟩ (.sym "[]") [], ?_, by rw [erase_node]; rfl⟩
    unfold listTail
    simp [h]; rfl
  | _, _, .last (z := z) (ws := ws) hz he hs => by
    intro R eof f start hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    rw [List.append_assoc, List.singleton_append] at hj ⊢
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done hs (R := z :: R) (eof := eof) (f := g) rfl hj (by omega)
    refine ⟨_, (listTail_step ht (expr_ne he) e1).trans (by simp [hz]; rfl), ?_⟩
    simp only [erase_node, List.map_cons, List.map_nil, h1]
  | _, _, .tail (x := x) (z := z) (ws := ws) (ws' := ws') hx hz he hs he' hs' => by
    intro R eof f start hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have e0 : ws ++ x :: ws' ++ [z] ++ R = ws ++ x :: (ws' ++ z :: R) := by simp
    rw [e0] at hj ⊢
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done hs (R := x :: (ws' ++ z :: R)) (eof := eof) (f := g) rfl hj (by omega)
    obtain ⟨u', e2, h2⟩ := (cExpr ht he').done hs' (R := z :: R) (eof := eof) (f := g) rfl hj.right.tail (by omega)
    refine ⟨_, (listTail_step ht (expr_ne he) e1).trans (by
      simp [hx, hz, e2, bind, Except.bind, State.expect, pure, Except.pure]; rfl), ?_⟩
    simp only [erase_node, List.map_cons, List.map_nil, h1, h2]
  | _, _, .more (x := x) (ws := ws) (y := y) (ws' := ws') hx he hs hl hy => by
    intro R eof f start hj hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    have e0 : ws ++ x :: y :: ws' ++ R = ws ++ x :: (y :: ws' ++ R) := by simp
    rw [e0] at hj ⊢
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done hs (R := x :: (y :: ws' ++ R)) (eof := eof) (f := g) rfl hj (by omega)
    obtain ⟨u', e2, h2⟩ := cTail ht hl R eof g x.span.stop hj.right.tail (by simp only [List.length_cons]; omega)
    rw [List.cons_append] at e1 e2 ⊢
    refine ⟨_, (listTail_step ht (expr_ne he) e1).trans (by
      simp [hx, hy, e2, bind, Except.bind, pure, Except.pure]; rfl), ?_⟩
    simp only [erase_node, List.map_cons, List.map_nil, h1, h2]

theorem cArgs (ht : Table ops) : ∀ {ws cs}, Args ops ws cs → CArgs ops ws cs
  | _, _, .empty (z := z) h => ⟨fun _ => ⟨z, rfl, h⟩, fun h => absurd rfl h⟩
  | _, _, .last (z := z) (ws := ws) hz he => by
    refine ⟨fun h => absurd h (by simp), fun _ R eof f hj hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    rw [List.append_assoc, List.singleton_append] at hj ⊢
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done (stops_of_stop (stop_close ht (.inr hz))) (R := z :: R)
      (eof := eof) (f := g) rfl hj (by omega)
    refine ⟨[t'], z.span.stop, ?_, by simp [h1]⟩
    unfold items
    simp [e1, hz, bind, Except.bind]; rfl
  | _, _, .more (x := x) (ws := ws) (ws' := ws') hx he ha hne => by
    refine ⟨fun h => absurd h (by simp), fun _ R eof f hj hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    have e0 : ws ++ x :: ws' ++ R = ws ++ x :: (ws' ++ R) := by simp
    rw [e0] at hj ⊢
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done (stops_comma ht hx) (R := x :: (ws' ++ R))
      (eof := eof) (f := g) rfl hj (by omega)
    obtain ⟨es, p, e2, h2⟩ := (cArgs ht ha).2 hne R eof g hj.right.tail (by omega)
    refine ⟨t' :: es, p, ?_, by rw [List.map_cons, h1, h2]⟩
    unfold items
    simp [e1, hx, e2, bind, Except.bind]; rfl
end

/-- 完全性。仕様で読めるなら、実装はその木を返す。 -/
theorem complete (ops : Ops) (hops : Declared ops) (src : String) (toks : List Token) (t : Hedge Unit)
    (hl : lex src = .ok toks) (hr : Reads ops toks t) : ∃ t', parse ops src = .ok t' ∧ t'.erase = t := by
  obtain ⟨level, h⟩ := hr
  have hj : Joined (toks ++ []) := by simpa using lex_joined hl
  obtain ⟨t', e, h1⟩ := (cExpr hops.table h).done (by rintro ⟨_, h, _⟩; cases h) (R := [])
    (eof := (toks.getLast?.map (·.span.stop)).getD ⟨1, 1⟩) (f := fuelFor toks) rfl hj
    (by unfold fuelFor; omega)
  refine ⟨t', ?_, h1⟩
  rw [List.append_nil] at e
  rw [parse_eq]; unfold parseWith
  simp [hl, e, bind, Except.bind, pure, Except.pure]

/-- 読み方は 1 つに決まる。仕様の `Stops` などの条件が、曖昧さを残していないことを表す。 -/
theorem reads_unique (ops : Ops) (hops : Declared ops) (src : String) (toks : List Token) (t u : Hedge Unit)
    (hl : lex src = .ok toks) (ht : Reads ops toks t) (hu : Reads ops toks u) : t = u := by
  obtain ⟨t', e1, h1⟩ := complete ops hops src toks t hl ht
  obtain ⟨u', e2, h2⟩ := complete ops hops src toks u hl hu
  rw [e1] at e2; cases e2
  rw [← h1, h2]

/-- info: 'Mixfix.Spec.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sound
/-- info: 'Mixfix.Spec.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Mixfix.Spec
