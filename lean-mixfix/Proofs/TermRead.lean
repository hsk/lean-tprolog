import Proofs.RuleRead

/-!
# `#rule` と `#name` の仕様と、実装（`File.body`、`File.term`）

`TermItem`（`Proofs/Spec.lean`）について、健全性（`term_sound`）と完全性（`term_complete`）を示す。
-/
namespace Mixfix.Spec
open File

variable {ops : Ops}

/-! ## 括弧の外で区切る -/

theorem splitAll_cons (sep : String) (d : Nat) (acc : Words) (t : Token) (T : Words) :
    splitAll sep d acc (t :: T) =
      if (d == 0 && t.text == sep) = true then (acc.reverse, some t) :: splitAll sep 0 [] T
      else splitAll sep (depthAfter d t.text) (t :: acc) T := rfl

theorem notop_nil (w : String) (d : Nat) : NoTop w d [] := by
  intro X t Y e; cases X <;> simp at e

theorem notop_cons {w : String} {d : Nat} {t : Token} {T : Words} :
    NoTop w d (t :: T) ↔ (d = 0 → t.text ≠ w) ∧ NoTop w (depthAfter d t.text) T := by
  constructor
  · intro h
    refine ⟨fun hd => h [] t T rfl (by simp [Depth, hd]), ?_⟩
    intro X u Y e hX
    exact h (t :: X) u Y (by rw [e]; rfl) hX
  · rintro ⟨h1, h2⟩ X u Y e hX
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, _⟩ := e
      exact h1 (by simpa [Depth] using hX)
    | cons v X =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact h2 X u Y e hX

theorem splitAll_none {sep : String} : ∀ (T : Words) (d : Nat) (acc : Words),
    NoTop sep d T → splitAll sep d acc T = [(acc.reverse ++ T, none)]
  | [], _, _, _ => by simp [splitAll]
  | t :: T, d, acc, h => by
    obtain ⟨h1, h2⟩ := notop_cons.1 h
    rw [splitAll_cons]
    have hc : ¬ (d == 0 && t.text == sep) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨a, b⟩ => h1 a b
    rw [ite_eq_right hc, splitAll_none T _ _ h2]
    simp

theorem splitAll_some {sep : String} {s : Token} {Y : Words} (hs : s.text = sep) :
    ∀ (X : Words) (d : Nat) (acc : Words), NoTop sep d X → Depth d X = 0 →
    splitAll sep d acc (X ++ s :: Y) = (acc.reverse ++ X, some s) :: splitAll sep 0 [] Y
  | [], d, acc, _, hd => by
    simp only [Depth, List.foldl_nil] at hd
    subst hd
    rw [List.nil_append, splitAll_cons]
    simp [hs]
  | t :: X, d, acc, h, hd => by
    obtain ⟨h1, h2⟩ := notop_cons.1 h
    rw [List.cons_append]
    rw [splitAll_cons]
    have hc : ¬ (d == 0 && t.text == sep) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨a, b⟩ => h1 a b
    rw [ite_eq_right hc, splitAll_some hs X _ _ h2 hd]
    simp

theorem splitAll_cases (sep : String) : ∀ (T : Words) (d : Nat) (acc : Words),
    (NoTop sep d T ∧ splitAll sep d acc T = [(acc.reverse ++ T, none)]) ∨
    ∃ X s Y, T = X ++ s :: Y ∧ NoTop sep d X ∧ Depth d X = 0 ∧ s.text = sep ∧
      splitAll sep d acc T = (acc.reverse ++ X, some s) :: splitAll sep 0 [] Y
  | [], _, _ => .inl ⟨notop_nil _ _, by simp [splitAll]⟩
  | t :: T, d, acc => by
    by_cases hc : d = 0 ∧ t.text = sep
    · refine .inr ⟨[], t, T, rfl, notop_nil _ _, by simp [Depth, hc.1], hc.2, ?_⟩
      rw [splitAll_cons]; simp [hc.1, hc.2]
    · have hc' : ¬ (d == 0 && t.text == sep) = true := by
        simpa only [Bool.and_eq_true, beq_iff_eq] using hc
      have e : splitAll sep d acc (t :: T) = splitAll sep (depthAfter d t.text) (t :: acc) T := by
        rw [splitAll_cons]; rw [ite_eq_right hc']
      rw [e]
      rcases splitAll_cases sep T (depthAfter d t.text) (t :: acc) with ⟨h1, h2⟩ | ⟨X, s, Y, rfl, h1, h2, h3, h4⟩
      · refine .inl ⟨notop_cons.2 ⟨fun a b => hc ⟨a, b⟩, h1⟩, by simp [h2]⟩
      · refine .inr ⟨t :: X, s, Y, rfl, notop_cons.2 ⟨fun a b => hc ⟨a, b⟩, h1⟩, h2, h3, by simp [h4]⟩

theorem splitAll_ne (sep : String) (T : Words) : splitAll sep 0 [] T ≠ [] := by
  rcases splitAll_cases sep T 0 [] with ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [h] <;> simp

/-! ## 区切りの並び -/

theorem sepList_sound {sep : String} {f : Words × Option Token → Except Error Tree}
    (hf : ∀ X o p, f (X, o) = .ok p → Reads ops X p.erase) :
    ∀ (body : Words) (ps : List Tree), (splitAll sep 0 [] body).mapM f = .ok ps →
      SepList ops sep body (ps.map Hedge.erase)
  | body, ps, h => by
    rcases splitAll_cases sep body 0 [] with ⟨h1, h2⟩ | ⟨X, s, Y, rfl, h1, h2, h3, h4⟩
    · rw [h2] at h
      simp only [List.reverse_nil, List.nil_append, List.mapM_cons, List.mapM_nil] at h
      obtain ⟨p, e, h⟩ := bind_ok h
      obtain ⟨_, e', h⟩ := bind_ok h
      cases e'; cases h
      exact .last h1 (hf _ _ _ e)
    · rw [h4] at h
      simp only [List.reverse_nil, List.nil_append, List.mapM_cons] at h
      obtain ⟨p, e, h⟩ := bind_ok h
      obtain ⟨qs, e', h⟩ := bind_ok h
      cases h
      exact .cons h1 h2 h3 (hf _ _ _ e) (sepList_sound hf Y qs e')
  termination_by body => body.length
  decreasing_by all_goals (subst_vars; simp only [List.length_append, List.length_cons]; omega)

theorem sepList_complete {sep : String} {f : Words × Option Token → Except Error Tree}
    (hf : ∀ X o c, Reads ops X c → ∃ p, f (X, o) = .ok p ∧ p.erase = c) :
    ∀ {body : Words} {ps : List (Hedge Unit)}, SepList ops sep body ps →
      ∃ ps', (splitAll sep 0 [] body).mapM f = .ok ps' ∧ ps'.map Hedge.erase = ps
  | _, _, .last h1 h2 => by
    obtain ⟨p, e, rfl⟩ := hf _ none _ h2
    refine ⟨[p], ?_, rfl⟩
    rw [splitAll_none _ 0 [] h1]
    simp [e, bind, Except.bind, pure, Except.pure]
  | _, _, .cons (s := s) h1 h2 h3 h4 h5 => by
    obtain ⟨p, e, rfl⟩ := hf _ (some s) _ h4
    obtain ⟨qs, e', rfl⟩ := sepList_complete hf h5
    refine ⟨p :: qs, ?_, rfl⟩
    rw [splitAll_some h3 _ 0 [] h1 h2]
    simp [e, e', bind, Except.bind, pure, Except.pure]

/-! ## 名前 -/

theorem trailingName_complete {item : Words} {name : String} {rest : Words}
    (h : TrailName ops item name rest) : trailingName ops item = (name, rest) := by
  obtain ⟨o, inner, c, rfl, hr, ho, hc, hi, ⟨hg, hj⟩, hn⟩ := h
  obtain ⟨prev, before, e⟩ : ∃ p b, rest.reverse = p :: b := by
    cases h : rest.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hr
    | cons p b => exact ⟨p, b, rfl⟩
  have er : (rest ++ o :: inner ++ [c]).reverse = c :: (inner.reverse ++ o :: prev :: before) := by
    simp [← e]
  unfold trailingName
  rw [er]
  dsimp only
  rw [span_split (by intro t ht; simpa using hi t (List.mem_reverse.1 ht)) (by intro t ht; cases ht; simpa using ho)]
  simp only [hc, bne_self_eq_false, Bool.false_eq_true, ite_false, List.reverse_reverse,
    takePattern_name hg, ← hj, List.isEmpty_nil, Ops.lookup_isRuleName, hn, Bool.and_self, ite_true]
  rw [← e, List.reverse_reverse]

theorem trailingName_cases {item : Words} (hne : ∀ u ∈ item, u.text ≠ "") :
    trailingName ops item = ("", item) ∨
      TrailName ops item (trailingName ops item).1 (trailingName ops item).2 := by
  unfold trailingName
  cases er : item.reverse with
  | nil => exact .inl rfl
  | cons close rev =>
    dsimp only
    by_cases hc : close.text = ")"
    · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [span_eq]
      have e0 := List.takeWhile_append_dropWhile (p := fun t : Token => t.text != "(") (l := rev)
      have hI : ∀ t ∈ rev.takeWhile (fun t : Token => t.text != "("), t.text ≠ "(" := by
        intro t ht; simpa using mem_takeWhile ht
      have hM := head_dropWhile (fun t : Token => t.text != "(") rev
      generalize rev.takeWhile (fun t : Token => t.text != "(") = I at e0 hI
      generalize rev.dropWhile (fun t : Token => t.text != "(") = M at e0 hM
      subst e0
      dsimp only
      match M, hM with
      | [], _ => exact .inl rfl
      | [_], _ => exact .inl rfl
      | o :: prev :: before, hM =>
        dsimp only
        have ho : o.text = "(" := by simpa using hM
        have item_eq : item = (prev :: before).reverse ++ o :: I.reverse ++ [close] := by
          rw [← List.reverse_reverse item, er]; simp
        obtain ⟨⟨n, extra⟩, ep⟩ : ∃ r, takePattern I.reverse "" = r := ⟨_, rfl⟩
        rw [ep]
        dsimp only
        rw [Ops.lookup_isRuleName]
        by_cases hk : (extra.isEmpty && ops.isRuleName n) = true
        · rw [ite_eq_left hk]
          simp only [Bool.and_eq_true] at hk
          have hx : extra = [] := List.isEmpty_iff.1 hk.1
          subst hx
          have hne' : ∀ u ∈ I.reverse, u.text ≠ "" := by
            intro u hu; apply hne u; rw [item_eq]; simp [List.mem_reverse.1 hu]
          refine .inr ⟨o, I.reverse, close, item_eq, by simp, ho, hc,
            fun t ht => hI t (List.mem_reverse.1 ht), takePattern_sound hne' ep, hk.2⟩
        · rw [ite_eq_right hk]; exact .inl (by simp)
    · simp only [show (close.text != ")") = true by simpa using hc, ite_true]
      exact .inl trivial

theorem trailingName_sound {item : Words} {name : String} {rest : Words} (hne : ∀ u ∈ item, u.text ≠ "")
    (h : trailingName ops item = (name, rest)) : DropTrail ops item name rest := by
  rcases trailingName_cases (ops := ops) hne with e | e
  · rw [e] at h; cases h
    refine .inr ⟨rfl, rfl, fun n r ht => ?_⟩
    rw [trailingName_complete ht] at e
    cases e
    obtain ⟨o, inner, c, e, _⟩ := ht
    have := congrArg List.length e
    simp at this
  · rw [h] at e; exact .inl e

theorem dropTrail_complete {item : Words} {name : String} {rest : Words} (hne : ∀ u ∈ item, u.text ≠ "")
    (h : DropTrail ops item name rest) : trailingName ops item = (name, rest) := by
  rcases h with h | ⟨rfl, rfl, h⟩
  · exact trailingName_complete h
  · rcases trailingName_cases (ops := ops) hne with e | e
    · exact e
    · exact (h _ _ e).elim

theorem leadingName_complete {item : Words} {name : String} {rest : Words}
    (h : LeadName ops item name rest) : leadingName ops item = some (name, rest) := by
  obtain ⟨o, inner, c, rfl, hr, ho, hc, hi, ⟨hg, hj⟩, hn⟩ := h
  obtain ⟨next, after, rfl⟩ : ∃ p b, rest = p :: b := by
    cases rest with
    | nil => exact absurd rfl hr
    | cons p b => exact ⟨p, b, rfl⟩
  unfold leadingName
  simp only [List.cons_append, ho, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [span_split (by intro t ht; simpa using hi t ht) (by intro t ht; cases ht; simpa using hc)]
  simp only [takePattern_name hg, ← hj, List.isEmpty_nil, Ops.lookup_isRuleName, hn, Bool.and_self, ite_true]

theorem leadingName_cases {item : Words} (hne : ∀ u ∈ item, u.text ≠ "") :
    leadingName ops item = none ∨
      ∃ name rest, leadingName ops item = some (name, rest) ∧ LeadName ops item name rest := by
  unfold leadingName
  match item with
  | [] => exact .inl rfl
  | o :: R =>
    dsimp only
    by_cases ho : o.text = "("
    · simp only [ho, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [span_eq]
      have e0 := List.takeWhile_append_dropWhile (p := fun t : Token => t.text != ")") (l := R)
      have hI : ∀ t ∈ R.takeWhile (fun t : Token => t.text != ")"), t.text ≠ ")" := by
        intro t ht; simpa using mem_takeWhile ht
      have hM := head_dropWhile (fun t : Token => t.text != ")") R
      generalize R.takeWhile (fun t : Token => t.text != ")") = I at e0 hI
      generalize R.dropWhile (fun t : Token => t.text != ")") = M at e0 hM
      subst e0
      dsimp only
      match M, hM with
      | [], _ => exact .inl rfl
      | [_], _ => exact .inl rfl
      | c :: next :: after, hM =>
        dsimp only
        have hc : c.text = ")" := by simpa using hM
        obtain ⟨⟨n, extra⟩, ep⟩ : ∃ r, takePattern I "" = r := ⟨_, rfl⟩
        rw [ep]
        dsimp only
        rw [Ops.lookup_isRuleName]
        by_cases hk : (extra.isEmpty && ops.isRuleName n) = true
        · rw [ite_eq_left hk]
          simp only [Bool.and_eq_true] at hk
          have hx : extra = [] := List.isEmpty_iff.1 hk.1
          subst hx
          have hne' : ∀ u ∈ I, u.text ≠ "" := by
            intro u hu; exact hne u (by simp [hu])
          exact .inr ⟨n, next :: after, rfl, o, I, c, by simp, by simp, ho, hc, hI,
            takePattern_sound hne' ep, hk.2⟩
        · rw [ite_eq_right hk]; exact .inl (by simp)
    · simp only [show (o.text != "(") = true by simpa using ho, ite_true]
      exact .inl trivial


/-! ## 規則の語 -/

theorem firstRule_of {rest : Words} {decl : Op}
    (h : ((rest.find? fun t => (ops.ruleOf t.text).isSome).bind fun x => ops.ruleOf x.text) = some decl) :
    FirstRule ops rest decl := by
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, as, bs, rfl, h3⟩ := List.find?_eq_some_iff_append.1 h1
  exact ⟨as, t, bs, rfl, fun u hu => by simpa using h3 u hu, h2⟩

theorem firstRule_find {rest : Words} {decl : Op} (h : FirstRule ops rest decl) :
    ((rest.find? fun t => (ops.ruleOf t.text).isSome).bind fun x => ops.ruleOf x.text) = some decl := by
  obtain ⟨X, t, Y, rfl, h1, h2⟩ := h
  have : (X ++ t :: Y).find? (fun t => (ops.ruleOf t.text).isSome) = some t :=
    List.find?_eq_some_iff_append.2 ⟨by simp [h2], X, Y, rfl, fun a ha => by simp [h1 a ha]⟩
  rw [this]; exact h2

theorem noRule_of {rest : Words}
    (h : ((rest.find? fun t => (ops.ruleOf t.text).isSome).bind fun x => ops.ruleOf x.text) = none) :
    ∀ t ∈ rest, ops.ruleOf t.text = none := by
  cases hf : rest.find? (fun t => (ops.ruleOf t.text).isSome) with
  | none => intro t ht; simpa using List.find?_eq_none.1 hf t ht
  | some t =>
    rw [hf] at h
    have := List.find?_some hf
    simp only [Option.bind_some] at h
    rw [h] at this; cases this

theorem noRule_find {rest : Words} (h : ∀ t ∈ rest, ops.ruleOf t.text = none) :
    ((rest.find? fun t => (ops.ruleOf t.text).isSome).bind fun x => ops.ruleOf x.text) = none := by
  rw [List.find?_eq_none.2 (fun t ht => by simp [h t ht])]; rfl

theorem notop_of_length {w : String} {Y : Words} (h : ¬ (splitAll w 0 [] Y).length > 1) : NoTop w 0 Y := by
  rcases splitAll_cases w Y 0 [] with ⟨h1, _⟩ | ⟨X, s, Z, _, _, _, _, e⟩
  · exact h1
  · rw [e] at h
    have := splitAll_ne w Z
    cases hz : splitAll w 0 [] Z with
    | nil => exact absurd hz this
    | cons a l => rw [hz] at h; simp at h

/-! ## 横線のない項目 -/

/-- 健全性。横線のない項目を実装が読めたら、仕様でもそう読める。 -/
theorem plain_sound {eof : Pos} {item : Words} {t : Tree} (hne : ∀ u ∈ item, u.text ≠ "")
    (hs : splitRule 0 [] item = none) (h : body ops eof item = .ok t) : PlainItem ops item t.erase := by
  unfold body at h
  rw [hs] at h
  dsimp only at h
  obtain ⟨⟨name, rest⟩, hT⟩ : ∃ r, trailingName ops item = r := ⟨_, rfl⟩
  rw [hT] at h
  dsimp only at h
  have hD := trailingName_sound hne hT
  simp only [Ops.lookup_ruleOf] at h
  cases hf : ((rest.find? fun t => (ops.ruleOf t.text).isSome).bind fun x => ops.ruleOf x.text) with
  | none =>
    rw [hf] at h
    obtain ⟨c, h1, h⟩ := bind_ok h
    cases h
    have := PlainItem.single hD (.inl (noRule_of hf)) (whole_sound h1)
    by_cases hn : name = ""
    · simpa [wrapName, hn] using this
    · simpa [wrapName, hn, erase_node] using this
  | some decl =>
    rw [hf] at h
    dsimp only at h
    have hF := firstRule_of hf
    rcases splitAll_cases decl.lead rest 0 [] with ⟨hN, e⟩ | ⟨X, s, Y, rfl, hN, hd, hw, e⟩
    · rw [e] at h
      dsimp only at h
      obtain ⟨c, h1, h⟩ := bind_ok h
      cases h
      have := PlainItem.single hD (.inr ⟨decl, hF, hN⟩) (whole_sound h1)
      by_cases hn : name = ""
      · simpa [wrapName, hn] using this
      · simpa [wrapName, hn, erase_node] using this
    · obtain ⟨a, l, hz⟩ : ∃ a l, splitAll decl.lead 0 [] Y = a :: l := by
        cases hz : splitAll decl.lead 0 [] Y with
        | nil => exact absurd hz (splitAll_ne _ _)
        | cons a l => exact ⟨a, l, rfl⟩
      rw [e, hz] at h
      simp only [List.reverse_nil, List.nil_append] at h
      rcases ite_cases h with ⟨_, h⟩ | ⟨hl, h⟩
      · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
      rcases ite_cases h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
      obtain ⟨c, h1, h⟩ := bind_ok h
      obtain ⟨ps, h2, h⟩ := bind_ok h
      cases h
      have eY : (X ++ s :: Y).drop (X.length + 1) = Y := by simp
      rw [eY] at h2
      have sl := sepList_sound (ops := ops) (sep := decl.names.tail.headD "") (by
        intro Z o p hp
        dsimp only at hp
        split at hp
        · exact (fail_ok hp).elim
        · exact whole_sound hp) Y ps h2
      have := PlainItem.where_ hD (.mk hF hw hN hd (notop_of_length (hz ▸ hl)) (whole_sound h1) sl)
      rw [erase_node, List.map_append]
      simpa using this

theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem sepList_bind {sep : String} {body : Words} {ps : List (Hedge Unit)}
    {f : Words × Option Token → Except Error Tree} {k : List Tree → Except Error Tree} {P : Tree → Prop}
    (hf : ∀ X o c, Reads ops X c → ∃ p, f (X, o) = .ok p ∧ p.erase = c) (hsl : SepList ops sep body ps)
    (hk : ∀ ps', ps'.map Hedge.erase = ps → ∃ t', k ps' = .ok t' ∧ P t') :
    ∃ t', (List.mapM f (splitAll sep 0 [] body) >>= k) = .ok t' ∧ P t' := by
  obtain ⟨ps', e, h⟩ := sepList_complete hf hsl
  rw [e]
  exact hk ps' h

/-- 完全性。 -/
theorem plain_complete (ht : Table ops) {eof : Pos} {item : Words} {t : Hedge Unit}
    (hne : ∀ u ∈ item, u.text ≠ "") (hs : splitRule 0 [] item = none) (h : PlainItem ops item t) :
    ∃ t', body ops eof item = .ok t' ∧ t'.erase = t := by
  unfold body
  rw [hs]
  dsimp only
  cases h with
  | single hD hW hr =>
    rename_i name rest c
    rw [dropTrail_complete hne hD]
    dsimp only
    simp only [Ops.lookup_ruleOf]
    obtain ⟨c', e, hc⟩ := whole_complete ht (eof := eof) hr
    rcases hW with hW | ⟨decl, hF, hN⟩
    · rw [noRule_find hW]
      dsimp only
      refine ⟨_, by simp only [e, bind, Except.bind, pure, Except.pure, List.isEmpty_nil]; rfl, ?_⟩
      by_cases hn : name = ""
      · simp [hn, wrapName, hc]
      · simp [hn, wrapName, hc, erase_node]
    · rw [firstRule_find hF]
      dsimp only
      rw [splitAll_none _ 0 [] hN]
      dsimp only
      refine ⟨_, by simp only [e, bind, Except.bind, pure, Except.pure, List.isEmpty_nil]; rfl, ?_⟩
      by_cases hn : name = ""
      · simp [hn, wrapName, hc]
      · simp [hn, wrapName, hc, erase_node]
  | where_ hD hW =>
    rename_i name rest ps c
    rw [dropTrail_complete hne hD]
    dsimp only
    simp only [Ops.lookup_ruleOf]
    obtain ⟨hF, hw, hN1, hd, hN2, hr, hsl⟩ := hW
    rename_i concl w body decl
    rw [firstRule_find hF]
    dsimp only
    rw [splitAll_some hw _ 0 [] hN1 hd, splitAll_none _ 0 [] hN2]
    obtain ⟨c', e, hc⟩ := whole_complete ht (eof := eof) hr
    have hne' : concl ≠ [] := by obtain ⟨_, h⟩ := hr; exact expr_ne h
    have eY : (concl ++ w :: body).drop (concl.length + 1) = body := by simp
    have hE : concl.isEmpty = false := by cases concl <;> simp_all
    simp only [List.reverse_nil, List.nil_append, eY, List.length_singleton, gt_iff_lt, Nat.lt_irrefl,
      ite_false, hE, Bool.false_eq_true, e, ok_bind, List.isEmpty_nil, Bool.not_true, pure_bind]
    refine sepList_bind ?_ hsl ?_
    · intro Z o p hp
      obtain ⟨level, hz⟩ := hp
      obtain ⟨p', e', hp'⟩ := whole_complete ht (eof := eof) ⟨level, hz⟩
      cases Z with
      | nil => exact absurd rfl (expr_ne hz)
      | cons a as =>
        refine ⟨p', ?_, hp'⟩
        simp only [e', ok_bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
    · intro ps' hps
      refine ⟨_, rfl, ?_⟩
      rw [erase_node, List.map_append, hps]
      simp [hc]

/-! ## 項目 -/

theorem body_sound {eof : Pos} {item : Words} {t : Tree} (hne : ∀ u ∈ item, u.text ≠ "")
    (h : body ops eof item = .ok t) : BodyItem ops item t.erase := by
  cases hs : splitRule 0 [] item with
  | none =>
    refine .plain (fun X bar Y e hb => ?_) (plain_sound hne hs h)
    have := splitRule_some item 0 [] ⟨X, bar, Y, e, hb⟩
    rw [hs] at this; cases this
  | some r =>
    obtain ⟨B, bar, A⟩ := r
    obtain ⟨X, e1, _, _, hb⟩ := splitRule_sound item 0 [] hs
    exact .rule (rule_sound hne ⟨X, bar, A, e1, hb⟩ h)

theorem body_complete (ht : Table ops) {eof : Pos} {item : Words} {t : Hedge Unit}
    (hne : ∀ u ∈ item, u.text ≠ "") (h : BodyItem ops item t) :
    ∃ t', body ops eof item = .ok t' ∧ t'.erase = t := by
  cases h with
  | rule h => exact rule_complete ht h
  | plain hn hp =>
    cases hs : splitRule 0 [] item with
    | none => exact plain_complete ht hne hs hp
    | some r =>
      obtain ⟨B, bar, A⟩ := r
      obtain ⟨X, e1, _, _, hb⟩ := splitRule_sound item 0 [] hs
      exact (hn X bar A e1 hb).elim

theorem leadName_sub {item : Words} {name : String} {rest : Words} (h : LeadName ops item name rest) :
    ∀ u ∈ rest, u ∈ item := by
  obtain ⟨o, inner, c, rfl, _⟩ := h
  intro u hu; simp [hu]

/-- 健全性。指示でない項目を実装（`File.term`）が読めたら、仕様（`TermItem`）でもそう読める。
語が空でないこと（`hne`）は、`lex` の結果について示してある（`lex_plain`）。 -/
theorem term_sound {eof : Pos} {item : Words} {t : Tree} (hne : ∀ u ∈ item, u.text ≠ "")
    (h : term ops eof item = .ok t) : TermItem ops item t.erase := by
  unfold term at h
  rcases leadingName_cases (ops := ops) hne with e | ⟨name, rest, e, hL⟩
  · rw [e] at h
    simp only [Option.getD_none] at h
    obtain ⟨tree, h1, h⟩ := bind_ok h
    cases h
    exact .nolead (fun n r hl => by rw [leadingName_complete hl] at e; cases e) (body_sound hne h1)
  · rw [e] at h
    simp only [Option.getD_some] at h
    obtain ⟨tree, h1, h⟩ := bind_ok h
    have hB := body_sound (fun u hu => hne u (leadName_sub hL u hu)) h1
    by_cases hn : name = ""
    · subst hn
      cases h
      exact .lead hL hB .none
    · have hE : name.isEmpty = false := by simpa [String.isEmpty_iff] using hn
      rw [hE] at h
      obtain ⟨sp, l, cs⟩ := tree
      rw [ite_eq_right (by simp)] at h
      cases l with
      | rule n =>
        by_cases hn' : n = ""
        · subst hn'
          cases h
          rw [erase_node] at hB ⊢
          exact .lead hL hB (.rule hn)
        · split at h
          · rename_i heq; cases heq; exact absurd rfl hn'
          · exact (fail_ok h).elim
          · rename_i hx; exact (hx _ _ _ rfl).elim
      | sym n =>
        cases h
        rw [erase_node] at hB
        rw [erase_node, List.map_singleton, erase_node]
        exact .lead hL hB (.other hn (fun _ e => by cases e))
      | mix n =>
        cases h
        rw [erase_node] at hB
        rw [erase_node, List.map_singleton, erase_node]
        exact .lead hL hB (.other hn (fun _ e => by cases e))

/-- 完全性。仕様で読めるなら、実装はその木を返す。 -/
theorem term_complete (ht : Table ops) {eof : Pos} {item : Words} {t : Hedge Unit}
    (hne : ∀ u ∈ item, u.text ≠ "") (h : TermItem ops item t) :
    ∃ t', term ops eof item = .ok t' ∧ t'.erase = t := by
  unfold term
  cases h with
  | nolead hn hB =>
    have e : leadingName ops item = none := by
      rcases leadingName_cases (ops := ops) hne with e | ⟨n, r, _, hl⟩
      · exact e
      · exact (hn n r hl).elim
    rw [e]
    obtain ⟨t', e1, h1⟩ := body_complete ht (eof := eof) hne hB
    simp only [Option.getD_none, e1, ok_bind]
    exact ⟨t', rfl, h1⟩
  | lead hL hB hN =>
    rename_i name rest t₀
    rw [leadingName_complete hL]
    obtain ⟨t', e1, h1⟩ := body_complete ht (eof := eof) (fun u hu => hne u (leadName_sub hL u hu)) hB
    simp only [Option.getD_some, e1, ok_bind]
    cases hN with
    | none => exact ⟨t', rfl, h1⟩
    | rule hn =>
      have hE : name.isEmpty = false := by simpa [String.isEmpty_iff] using hn
      obtain ⟨sp, l, cs⟩ := t'
      rw [erase_node] at h1
      cases h1
      simp only [hE, Bool.false_eq_true, ite_false]
      refine ⟨_, rfl, ?_⟩
      rw [erase_node]
    | other hn hl =>
      have hE : name.isEmpty = false := by simpa [String.isEmpty_iff] using hn
      obtain ⟨sp, l', cs⟩ := t'
      rw [erase_node] at h1
      simp only [hE, Bool.false_eq_true, ite_false]
      cases l' with
      | rule n => injection h1 with _ hl'; exact (hl n hl'.symm).elim
      | sym n => cases h1; exact ⟨_, rfl, by simp [erase_node]⟩
      | mix n => cases h1; exact ⟨_, rfl, by simp [erase_node]⟩

/-- 指示でない項目の読み方は 1 つに決まる。 -/
theorem term_unique (ht : Table ops) {item : Words} {t u : Hedge Unit} (hne : ∀ w ∈ item, w.text ≠ "")
    (h1 : TermItem ops item t) (h2 : TermItem ops item u) : t = u := by
  obtain ⟨t', e1, r1⟩ := term_complete ht (eof := ⟨1, 1⟩) hne h1
  obtain ⟨u', e2, r2⟩ := term_complete ht (eof := ⟨1, 1⟩) hne h2
  rw [e1] at e2; cases e2
  rw [← r1, r2]

/-- info: 'Mixfix.Spec.term_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms term_sound
/-- info: 'Mixfix.Spec.term_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms term_complete

end Mixfix.Spec
