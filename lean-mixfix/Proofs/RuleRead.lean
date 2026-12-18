import Proofs.Complete
import Proofs.Rule

/-!
# 横線の規則の仕様と、実装（`File.body`）

`RuleItem`（`Proofs/Spec.lean`）について、健全性（`rule_sound`）と完全性（`rule_complete`）を示す。
-/
namespace Mixfix.Spec
open File

variable {ops : Ops}

/-! ## 横線を探す -/

theorem depth_cons (d : Nat) (t : Token) (X : Words) : Depth d (t :: X) = Depth (depthAfter d t.text) X := rfl

theorem splitRule_sound : ∀ (T : Words) (d : Nat) (acc : Words) {B bar A},
    splitRule d acc T = some (B, bar, A) →
    ∃ X, T = X ++ bar :: A ∧ B = acc.reverse ++ X ∧ NoBar d acc X ∧ IsBar d acc X bar
  | [], _, _, _, _, _, h => by cases h
  | t :: T, d, acc, B, bar, A, h => by
    unfold splitRule at h
    by_cases hc : (d == 0 && t.text == "---" &&
        (acc.head?.all fun prev => prev.span.stop.line < t.span.start.line)) = true
    · rw [ite_eq_left hc] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨[], rfl, by simp, ?_, ?_⟩
      · intro X₁ u X₂ e; cases X₁ <;> simp at e
      · refine ⟨by simp [Depth, hc.1.1], hc.1.2, ?_⟩
        simpa [List.getLast?_reverse] using hc.2
    · rw [ite_eq_right hc] at h
      obtain ⟨X, e1, e2, h1, h2⟩ := splitRule_sound T _ _ h
      refine ⟨t :: X, by rw [e1]; rfl, by rw [e2]; simp, ?_, ?_⟩
      · intro X₁ u X₂ e hb
        cases X₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, _⟩ := e
          obtain ⟨h3, h4, h5⟩ := hb
          apply hc
          simp only [Depth, List.foldl_nil] at h3
          simp only [List.append_nil, List.getLast?_reverse] at h5
          simp [h3, h4, h5]
        | cons v X₁ =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, e⟩ := e
          apply h1 X₁ u X₂ e
          obtain ⟨h3, h4, h5⟩ := hb
          exact ⟨h3, h4, by simpa using h5⟩
      · obtain ⟨h3, h4, h5⟩ := h2
        exact ⟨h3, h4, by simpa using h5⟩

theorem splitRule_complete : ∀ (X : Words) (d : Nat) (acc : Words) {bar A},
    NoBar d acc X → IsBar d acc X bar →
    splitRule d acc (X ++ bar :: A) = some (acc.reverse ++ X, bar, A)
  | [], d, acc, bar, A, _, hb => by
    obtain ⟨h3, h4, h5⟩ := hb
    simp only [Depth, List.foldl_nil] at h3
    simp only [List.append_nil, List.getLast?_reverse] at h5
    unfold splitRule
    simp [h3, h4, h5]
  | t :: X, d, acc, bar, A, hn, hb => by
    have hc : ¬ (d == 0 && t.text == "---" &&
        (acc.head?.all fun prev => prev.span.stop.line < t.span.start.line)) = true := by
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hn [] t X rfl ⟨by simp [Depth, hc.1.1], hc.1.2, by simpa [List.getLast?_reverse] using hc.2⟩
    rw [List.cons_append]
    unfold splitRule
    rw [ite_eq_right hc, splitRule_complete X _ _ ?_ ?_]
    · simp
    · intro X₁ u X₂ e h
      apply hn (t :: X₁) u X₂ (by rw [e]; rfl)
      obtain ⟨h3, h4, h5⟩ := h
      exact ⟨h3, h4, by simpa using h5⟩
    · obtain ⟨h3, h4, h5⟩ := hb
      exact ⟨h3, h4, by simpa using h5⟩

theorem splitRule_some : ∀ (T : Words) (d : Nat) (acc : Words),
    (∃ X t Y, T = X ++ t :: Y ∧ IsBar d acc X t) → (splitRule d acc T).isSome
  | [], _, _, ⟨X, t, Y, e, _⟩ => by cases X <;> simp at e
  | u :: T, d, acc, ⟨X, t, Y, e, hb⟩ => by
    unfold splitRule
    by_cases hc : (d == 0 && u.text == "---" &&
        (acc.head?.all fun prev => prev.span.stop.line < u.span.start.line)) = true
    · rw [ite_eq_left hc]; rfl
    · rw [ite_eq_right hc]
      cases X with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, _⟩ := e
        obtain ⟨h3, h4, h5⟩ := hb
        apply absurd _ hc
        simp only [Depth, List.foldl_nil] at h3
        simp only [List.append_nil, List.getLast?_reverse] at h5
        simp [h3, h4, h5]
      | cons v X =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, e⟩ := e
        obtain ⟨h3, h4, h5⟩ := hb
        exact splitRule_some T _ _ ⟨X, t, Y, e, h3, h4, by simpa using h5⟩

/-! ## 前提の並び -/

theorem premises_sound : ∀ (n : Nat) {eof : Pos} {T : Words} {ps : List Tree},
    premises ops eof n T = .ok ps → Premises ops T (ps.map Hedge.erase)
  | n, eof, [], ps, h => by
    cases n <;> (unfold premises at h; cases h; exact .nil)
  | 0, eof, t :: T, ps, h => by unfold premises at h; exact (fail_ok h).elim
  | n + 1, eof, t :: T, ps, h => by
    unfold premises at h
    obtain ⟨⟨e, s⟩, h1, h⟩ := bind_ok h
    obtain ⟨rs, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨ws, level, eT, r, st⟩ := (sound_all _).1 _ _ _ _ h1
    dsimp only at eT
    rw [eT]
    exact .cons r st (premises_sound n h2)

theorem premises_complete (ht : Table ops) {eof : Pos} : ∀ {T : Words} {ts : List (Hedge Unit)},
    Premises ops T ts → ∀ n, T.length ≤ n →
    ∃ ps, premises ops eof n T = .ok ps ∧ ps.map Hedge.erase = ts
  | _, _, .nil, n, _ => by
    cases n <;> exact ⟨[], by unfold premises; rfl, rfl⟩
  | _, _, .cons (ws := ws) (rest := rest) he hs hp, n, hn => by
    have hw := expr_ne he
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by
      have : 0 < ws.length := List.length_pos_iff.2 hw
      simp only [List.length_append] at hn; omega⟩
    obtain ⟨t', e1, h1⟩ := (cExpr ht he).done hs (R := rest) (eof := eof)
      (f := fuelFor (ws ++ rest)) rfl (by unfold fuelFor; simp only [List.length_append]; omega)
    obtain ⟨us, e2, h2⟩ := premises_complete ht (eof := eof) hp n (by
      have : 0 < ws.length := List.length_pos_iff.2 hw
      simp only [List.length_append] at hn; omega)
    refine ⟨t' :: us, ?_, by simp [h1, h2]⟩
    cases e : ws ++ rest with
    | nil => exact absurd (List.append_eq_nil_iff.1 e).1 hw
    | cons a as =>
      rw [e] at e1
      unfold premises
      simp only [e1, e2, bind, Except.bind, pure, Except.pure]

/-! ## 規則の名前 -/

theorem head_dropWhile (p : Token → Bool) : ∀ (l : List Token),
    ((l.dropWhile p).head?.all fun t => !p t) = true
  | [] => rfl
  | a :: l => by
    unfold List.dropWhile
    cases h : p a with
    | true => exact head_dropWhile p l
    | false => simp [h]

theorem mem_takeWhile {p : Token → Bool} : ∀ {l : List Token} {t : Token}, t ∈ l.takeWhile p → p t = true
  | [], _, h => by simp at h
  | a :: l, t, h => by
    unfold List.takeWhile at h
    cases ha : p a with
    | true =>
      rw [ha] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ha
      · exact mem_takeWhile h
    | false => rw [ha] at h; simp at h

theorem takePattern_more : ∀ (T : Words) (acc : String) {n : String}, acc ≠ "" →
    takePattern T acc = (n, []) → ∀ u ∈ T, u.glued = true
  | [], _, _, _, _ => by simp
  | u :: T, acc, n, ha, h => by
    unfold takePattern at h
    by_cases hc : (acc.isEmpty || u.glued) = true
    · rw [ite_eq_left hc] at h
      have hg : u.glued = true := by
        have : acc.isEmpty = false := by simpa [String.isEmpty_iff] using ha
        simpa [this] using hc
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hg
      · exact takePattern_more T _ (by intro e; exact ha (String.append_eq_empty_iff.1 e).1) h v hv
    · rw [ite_eq_right hc] at h; cases h

theorem takePattern_sound {M : Words} {name : String} (hne : ∀ u ∈ M, u.text ≠ "")
    (h : takePattern M "" = (name, [])) :
    (M.tail.all (·.glued)) = true ∧ name = String.join (M.map (·.text)) := by
  have hg : (M.tail.all (·.glued)) = true := by
    cases M with
    | nil => rfl
    | cons t T =>
      unfold takePattern at h
      rw [ite_eq_left (by simp)] at h
      simpa using takePattern_more T _ (by simpa using hne t (by simp)) h
  refine ⟨hg, ?_⟩
  rw [takePattern_name hg] at h
  cases h; rfl

theorem ruleName_sound {eof : Pos} {bar : Token} {after C : Words} {name : String}
    (hne : ∀ u ∈ after, u.text ≠ "") (h : ruleName eof bar after = .ok (name, C)) :
    ∃ N, after = N ++ C ∧ (∀ t ∈ N, t.span.start.line = bar.span.start.line) ∧
      (C.head?.all fun t => t.span.start.line != bar.span.start.line) = true ∧ RuleName N name := by
  unfold ruleName at h
  rw [span_eq] at h
  have e0 := List.takeWhile_append_dropWhile (p := fun t : Token => t.span.start.line == bar.span.start.line)
    (l := after)
  have hN : ∀ t ∈ after.takeWhile (fun t : Token => t.span.start.line == bar.span.start.line),
      t.span.start.line = bar.span.start.line := by
    intro t ht; simpa using mem_takeWhile ht
  have hC := head_dropWhile (fun t : Token => t.span.start.line == bar.span.start.line) after
  generalize after.takeWhile (fun t : Token => t.span.start.line == bar.span.start.line) = N at h e0 hN
  generalize after.dropWhile (fun t : Token => t.span.start.line == bar.span.start.line) = R at h e0 hC
  subst e0
  dsimp only at h
  cases N with
  | nil =>
    cases h
    exact ⟨[], rfl, by simp, hC, .inl ⟨rfl, rfl⟩⟩
  | cons first more =>
    dsimp only at h
    have hne' : ∀ u ∈ first :: more, u.text ≠ "" := fun u hu => hne u (List.mem_append_left _ hu)
    obtain ⟨M, hM⟩ : ∃ M, (if (first.text == "(" && more.getLast?.any (·.text == ")")) = true then more.dropLast
      else first :: more) = M := ⟨_, rfl⟩
    rw [hM] at h
    generalize e1 : takePattern M "" = r at h
    obtain ⟨name', extra⟩ := r
    dsimp only at h
    rcases ite_cases h with ⟨_, h⟩ | ⟨h1, h⟩
    · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
    rcases ite_cases h with ⟨_, h⟩ | ⟨h2, h⟩
    · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
    cases h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have hx : extra = [] := List.isEmpty_iff.1 h1b
    subst hx
    have hMne : ∀ u ∈ M, u.text ≠ "" := by
      intro u hu
      rw [← hM] at hu
      split at hu
      · exact hne' u (List.mem_cons_of_mem _ (List.dropLast_subset _ hu))
      · exact hne' u hu
    obtain ⟨hg, hj⟩ := takePattern_sound hMne e1
    refine ⟨first :: more, rfl, hN, hC, .inr ⟨M, ?_, hg, hj, ?_, by simpa using h2⟩⟩
    · rw [← hM]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at hc
        obtain ⟨ha, b, hb, hb'⟩ := hc
        refine .inr ⟨first, b, ?_, ha, hb'⟩
        rw [List.getLast?_eq_some_iff] at hb
        obtain ⟨ys, rfl⟩ := hb
        simp
      · exact .inl rfl
    · intro e; rw [e] at h1a; simp at h1a

/-! ## 結論 -/

theorem whole_sound {eof : Pos} {T : Words} {c : Tree}
    (h : (do
      let (e, s) ← expr ops (fuelFor T) 0 ⟨T, eof⟩
      if !s.toks.isEmpty then s.fail "項目の終わり（';;' か改行）が必要です"
      return e : Except Error Tree) = .ok c) :
    Reads ops T c.erase := by
  obtain ⟨⟨e, s⟩, h1, h⟩ := bind_ok h
  dsimp only at h
  rcases ite_cases h with ⟨_, h⟩ | ⟨hc, h⟩
  · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
  cases h
  obtain ⟨ws, level, eT, r, _⟩ := (sound_all _).1 _ _ _ _ h1
  have he : s.toks = [] := by simpa using hc
  dsimp only at eT
  rw [he, List.append_nil] at eT
  rw [he] at r
  exact ⟨level, eT ▸ r⟩

theorem join_paren {first : Token} {more : Words} {name : String} (hf : first.text = "(")
    (hj : name = String.join ((first :: more).map (·.text))) :
    (name.toList.any "()[]{},".toList.contains) = true := by
  have key : ∀ (l : List String) (s : String), ∀ x ∈ s.toList, x ∈ (l.foldl (fun r s => r ++ s) s).toList := by
    intro l
    induction l with
    | nil => intro s x hx; exact hx
    | cons a l ih => intro s x hx; exact ih _ x (by simp [String.toList_append, hx])
  rw [hj, List.map_cons, hf]
  simp only [String.join, List.foldl_cons, List.any_eq_true]
  exact ⟨'(', key _ _ _ (by simp), by decide⟩

theorem ruleName_complete {eof : Pos} {bar : Token} {N C : Words} {name : String}
    (hN : ∀ t ∈ N, t.span.start.line = bar.span.start.line)
    (hC : (C.head?.all fun t => t.span.start.line != bar.span.start.line) = true)
    (hr : RuleName N name) : ruleName eof bar (N ++ C) = .ok (name, C) := by
  unfold ruleName
  rw [span_split (N := N) (C := C) (by intro t ht; simpa using hN t ht)
    (by intro t ht; rw [ht] at hC; simpa using hC)]
  rcases hr with ⟨rfl, rfl⟩ | ⟨M, hNM, hg, hj, hne, hb⟩
  · rfl
  have hE : name.isEmpty = false := by simpa [String.isEmpty_iff] using hne
  rcases hNM with rfl | ⟨a, b, rfl, ha, hb'⟩
  · cases N with
    | nil => simp [String.join] at hj; exact absurd hj hne
    | cons first more =>
      have hc : (first.text == "(" && more.getLast?.any (·.text == ")")) = false := by
        cases h : first.text == "(" with
        | false => rfl
        | true =>
          have := join_paren (by simpa using h) hj
          rw [hb] at this; cases this
      dsimp only
      simp only [hc, Bool.false_eq_true, ite_false, takePattern_name hg, ← hj, hE, hb]
      rfl
  · have hc : (a.text == "(" && (M ++ [b]).getLast?.any (·.text == ")")) = true := by simp [ha, hb']
    simp only [List.cons_append, hc, ite_true, List.dropLast_concat, takePattern_name hg, ← hj, hE, hb]
    rfl

theorem whole_complete (ht : Table ops) {eof : Pos} {T : Words} {c : Hedge Unit} (hr : Reads ops T c) :
    ∃ c', expr ops (fuelFor T) 0 ⟨T, eof⟩ = .ok (c', ⟨[], eof⟩) ∧ c'.erase = c := by
  obtain ⟨level, h⟩ := hr
  obtain ⟨c', e, h1⟩ := (cExpr ht h).done (by rintro ⟨_, h, _⟩; cases h) (R := []) (eof := eof)
    (f := fuelFor T) rfl (by unfold fuelFor; omega)
  rw [List.append_nil] at e
  exact ⟨c', e, h1⟩

/-! ## 横線の規則 -/

theorem detach_length : ∀ (d : Nat) (prev : Option Token) (T : Words), (detach d prev T).length = T.length
  | _, _, [] => rfl
  | d, prev, t :: T => by unfold detach; simp [detach_length]

/-- 健全性。横線のある項目を実装が読めたら、仕様でもそう読める。
語が空でないこと（`hne`）は、`lex` の結果について示してある（`lex_plain`）。 -/
theorem rule_sound {eof : Pos} {item : Words} {t : Tree} (hne : ∀ u ∈ item, u.text ≠ "")
    (hb : ∃ X bar Y, item = X ++ bar :: Y ∧ IsBar 0 [] X bar) (h : body ops eof item = .ok t) :
    RuleItem ops item t.erase := by
  obtain ⟨⟨B, bar, A⟩, hs⟩ := Option.isSome_iff_exists.1 (splitRule_some item 0 [] hb)
  unfold body at h
  rw [hs] at h
  dsimp only at h
  obtain ⟨ps, h1, h⟩ := bind_ok h
  obtain ⟨⟨name, C⟩, h2, h⟩ := bind_ok h
  obtain ⟨c, h3, h⟩ := bind_ok h
  cases h
  obtain ⟨X, rfl, e2, hn, hbar⟩ := splitRule_sound item 0 [] hs
  simp only [List.reverse_nil, List.nil_append] at e2
  subst e2
  obtain ⟨N, rfl, hN, hC, hr⟩ := ruleName_sound (fun u hu => hne u (by simp [hu])) h2
  have := RuleItem.mk (ops := ops) hn hbar (premises_sound _ h1) hN hC hr (whole_sound h3)
  rw [erase_node, List.map_append]
  simpa using this

/-- 完全性。仕様で規則と読めるなら、実装はその規則を返す。 -/
theorem rule_complete (ht : Table ops) {eof : Pos} {item : Words} {t : Hedge Unit} (h : RuleItem ops item t) :
    ∃ t', body ops eof item = .ok t' ∧ t'.erase = t := by
  obtain ⟨hn, hb, hp, hN, hC, hr, hc⟩ := h
  rename_i before bar N C ps name c
  have hs := splitRule_complete before 0 [] (A := N ++ C) hn hb
  obtain ⟨us, e1, h1⟩ := premises_complete ht (eof := bar.span.start) hp before.length
    (by rw [detach_length]; exact Nat.le_refl _)
  obtain ⟨c', e3, h3⟩ := whole_complete ht (eof := eof) hc
  refine ⟨.node ⟨(((before ++ bar :: N ++ C).head?.map (·.span.start)).getD eof), c'.ann.stop⟩
      (.rule name) (us ++ [c']), ?_, by rw [erase_node, List.map_append, h1]; simp [h3]⟩
  unfold body
  have e : before ++ bar :: N ++ C = before ++ bar :: (N ++ C) := by simp
  rw [e, hs]
  dsimp only
  rw [List.reverse_nil, List.nil_append, e1]
  rw [ruleName_complete hN hC hr]
  simp [bind, Except.bind, e3, pure, Except.pure]

/-- 横線の規則の読み方は 1 つに決まる。 -/
theorem rule_unique (ht : Table ops) {item : Words} {t u : Hedge Unit}
    (h1 : RuleItem ops item t) (h2 : RuleItem ops item u) : t = u := by
  obtain ⟨t', e1, r1⟩ := rule_complete ht (eof := ⟨1, 1⟩) h1
  obtain ⟨u', e2, r2⟩ := rule_complete ht (eof := ⟨1, 1⟩) h2
  rw [e1] at e2; cases e2
  rw [← r1, r2]

/-- info: 'Mixfix.Spec.rule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rule_sound
/-- info: 'Mixfix.Spec.rule_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rule_complete

end Mixfix.Spec
