import Proofs.Rule

/-!
# 表示して読み直すと、同じ木になる

`print` の往復を、式（`roundtrip`）と横線の規則（`roundtrip_rule`）の両方で証明した。筋道は次のとおり。

1. `Proofs/Lex.lean`: 語の列を文字列にして `lex` すると、同じ語の列に戻る。
2. `Proofs/Table.lean`: 宣言の検査を通った表では、同じ語の演算子が 1 つに決まるなど。
3. `Proofs/Read.lean`、`Proofs/Print.lean`: `pieces` が作った語の列を、`expr` が元の木に読む。
4. `Proofs/Lines.lean`: 何行かを読むと、1 行ずつ読んだ結果を、行番号をずらしてつないだものになる。
5. `Proofs/Rule.lean`: 項目の切り出し、横線、前提の並びが、`print` の書いた行に沿って切れる。
-/
namespace Mixfix

/-! ## 確かめてから返す表示 -/

theorem sameTree_eq : ∀ a b : Hedge Unit, sameTree a b = true → a = b
  | .node () l cs, .node () l' cs', h => by
    unfold sameTree at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, list cs cs' h.2]
where
  list : ∀ as bs : List (Hedge Unit), sameTree.sameList as bs = true → as = bs
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [sameTree.sameList] at h
    | _ :: _, [], h => by simp [sameTree.sameList] at h
    | a :: as, b :: bs, h => by
      simp only [sameTree.sameList, Bool.and_eq_true] at h
      rw [sameTree_eq a b h.1, list as bs h.2]

/-- `printChecked` が返した文字列は、読み直すと同じ木になる。どんな演算子の表でも、規則でも成り立つ。 -/
theorem printChecked_roundtrip (ops : Ops) (h : Hedge Unit) (s : String)
    (hp : printChecked ops h = .ok s) : ∃ t, parse ops s = .ok t ∧ t.erase = h := by
  unfold printChecked at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  rename_i t ht
  split at hp
  case isFalse => cases hp
  rename_i same
  cases hp
  exact ⟨t, ht, sameTree_eq _ _ same⟩

/-! ## 本命の定理 -/

/-- 燃料は足りる。 -/
theorem parse_pieces {ops : Ops} (ht : Table ops) {h : Hedge Unit} {ps : List Piece}
    (hp : pieces ops 0 none h = .ok ps) : ∃ t, parse ops (render ps) = .ok t ∧ t.erase = h := by
  obtain ⟨good, reads⟩ := pieces_ok ht h 0 none ps (Nat.zero_le _) hp
  obtain ⟨ts, hlex, hfit, _⟩ := lex_render good
  obtain ⟨t, ht, herase⟩ := reads.done hfit (Nat.le_refl _) (R := [])
    ((ts.getLast?.map (·.span.stop)).getD ⟨1, 1⟩) trivial (fol' := none) trivial (below_none _)
    (f := fuelFor ts) (by unfold fuelFor; omega)
  refine ⟨t, ?_, herase⟩
  rw [List.append_nil] at ht
  rw [parse_eq]; unfold parseWith
  simp [hlex, ht, bind, Except.bind, pure, Except.pure]

/-- 本命の定理（式の場合）。表示できたなら、読み直せて、位置を除いて同じ。 -/
theorem roundtrip (ops : Ops) (hops : Declared ops) (h : Hedge Unit) (s : String)
    (hrule : ∀ name cs, h ≠ .node () (.rule name) cs)
    (hprint : print ops h = .ok s) :
    ∃ t, parse ops s = .ok t ∧ t.erase = h := by
  have hp : printAt ops 0 none h = .ok s := by
    unfold print at hprint
    split at hprint
    · exact absurd rfl (hrule _ _)
    · exact hprint
  obtain ⟨ps, hps, hs⟩ := bind_ok hp
  cases hs
  exact parse_pieces hops.table hps

/-! ## 横線の規則 -/

section
open File

/-- 規則 1 つ分の語の列。前提 `A`、横線 `bar`、名前 `N`、結論 `C`。 -/
structure RuleToks (ops : Ops) (name : String) (hs : List (Hedge Unit)) (c : Hedge Unit)
    (A : List Token) (bar : Token) (N C : List Token) : Prop where
  prems : Prems ops 1 hs A
  bar : BarLine name (1 + hs.length) bar N
  concl : OnLine ops c (1 + hs.length + 1) C

theorem RuleToks.unr {ops name hs c A bar N C T'} (h : RuleToks ops name hs c A bar N C)
    (e : T'.map unr = (A ++ bar :: (N ++ C)).map unr) :
    ∃ A' bar' N' C', T' = A' ++ bar' :: (N' ++ C') ∧ RuleToks ops name hs c A' bar' N' C' ∧
      A'.length = A.length := by
  rw [List.map_append] at e
  obtain ⟨A', R, rfl, e1, e2⟩ := List.map_eq_append_iff.1 e
  rw [List.map_cons] at e2
  obtain ⟨bar', R, rfl, e3, e4⟩ := List.map_eq_cons_iff.1 e2
  rw [List.map_append] at e4
  obtain ⟨N', C', rfl, e5, e6⟩ := List.map_eq_append_iff.1 e4
  refine ⟨A', bar', N', C', rfl, ⟨h.prems.unr e1.symm, h.bar.unr ?_, h.concl.unr e6.symm⟩, ?_⟩
  · rw [List.map_cons, List.map_cons, e3, e5]
  · have := congrArg List.length e1; simpa using this

theorem RuleToks.near {ops name hs c A bar N C} (h : RuleToks ops name hs c A bar N C) :
    Near 0 (A ++ bar :: (N ++ C)) := by
  refine h.prems.near (Nat.le_refl _) (fun p hp => ?_)
  have hc : Near (1 + hs.length) (C ++ []) := by
    refine near_line (L := 1 + hs.length + 1) (Y := []) trivial ?_ (Nat.le_refl _) ?_
    · obtain ⟨t, ts, e, _⟩ := h.concl.head; rw [e]; simp
    · intro t ht
      have := placed_all h.concl.placed t ht
      exact ⟨(h.concl.words t ht).2.2.1, this.1, this.2.1⟩
  rw [List.append_nil] at hc
  exact near_line (T := bar :: N) hc (by simp) hp h.bar.line

theorem RuleToks.noCut {ops name hs c A bar N C} (h : RuleToks ops name hs c A bar N C) :
    ∀ t ∈ A ++ bar :: (N ++ C), NoCut t := by
  intro t ht
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht | ht
  · obtain ⟨w1, _, w3, _, w5⟩ := h.prems.words t ht
    exact ⟨w1, w3, w5⟩
  · have := h.bar.text
    refine ⟨by rw [this]; decide, (h.bar.line t (by simp)).1, ?_⟩
    rw [this]; rintro ⟨e, _⟩; exact absurd e (by decide)
  · obtain ⟨_, w2, w3⟩ := h.bar.words t ht
    exact ⟨w2, (h.bar.line t (by simp [ht])).1, fun h => w3 h.2⟩
  · obtain ⟨w1, _, w3, _⟩ := h.concl.words t ht
    exact ⟨w1, w3, Prems.words.noHash h.concl t ht⟩

/-- 切り出した項目は、元の規則に読める。 -/
theorem RuleToks.body {ops name hs c A bar N C} (h : RuleToks ops name hs c A bar N C) (eof : Pos) :
    ∃ t, body ops eof (A ++ bar :: (N ++ C)) = .ok t ∧ t.erase = .node () (.rule name) (hs ++ [c]) := by
  have hb := h.bar.line bar (by simp)
  have hsplit : splitRule 0 [] (A ++ bar :: (N ++ C)) = some (A, bar, N ++ C) := by
    rw [splitRule_skip _ _ _ _ (fun t ht => (h.prems.words t ht).2.1), h.prems.depth]
    unfold splitRule
    rw [ite_eq_left]
    · simp
    · rw [h.bar.text]
      simp only [beq_self_eq_true, Bool.true_and, Option.all_eq_true, decide_eq_true_eq]
      intro t ht
      have hm := List.mem_of_mem_head? ht
      rw [List.append_nil, List.mem_reverse] at hm
      have := (h.prems.words t hm).2.2.2.1
      omega
  obtain ⟨ts, e1, e2⟩ := premises_ok bar.span.start h.prems (prev := none) (n := A.length)
    (by intro p hp; cases hp) (Nat.le_refl _)
  have e3 : ruleName eof bar (N ++ C) = .ok (name, C) := by
    refine ruleName_ok (fun t ht => ⟨?_, (h.bar.words t ht).1⟩) ?_ h.bar.empty h.bar.join h.bar.glued h.bar.bracket
    · rw [(h.bar.line t (by simp [ht])).2.1, hb.2.1]
    · intro t ht
      have := (placed_all h.concl.placed t (List.mem_of_mem_head? ht)).1
      omega
  obtain ⟨u, e4, e5⟩ := h.concl.expr (R := []) trivial eof (f := fuelFor C) (by unfold fuelFor; omega)
  rw [List.append_nil] at e4
  unfold File.body
  rw [hsplit]
  simp only [e1, e3, e4, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false,
    pure, Except.pure]
  exact ⟨_, rfl, by rw [erase_node, List.map_append, e2, List.map_cons, e5]; rfl⟩

/-- 規則の語の列に印を付けて項目に分けると、規則が 1 つ読める。 -/
theorem RuleToks.items {ops name hs c A bar N C} (h : RuleToks ops name hs c A bar N C)
    (hl : (leadingName ops (A ++ bar :: (N ++ C))).isSome = false)
    (use : Ops → Pos → String → Except Error Ops) (blank : List Nat) (fuel : Nat) :
    ∃ t, items' Ops.lookup use (fuel + 2) ops ops.lookup #[] (markRuled (markPara blank [] (A ++ bar :: (N ++ C)))) = .ok (ops, [t]) ∧
      t.erase = .node () (.rule name) (hs ++ [c]) := by
  rw [markPara_id h.near]
  -- 先頭の語には、横線のある塊の印が付く（横線で始まるときは、それ自身が印になる）
  have hfirst : ∃ a T, markRuled (A ++ bar :: (N ++ C)) = a :: T ∧ a.text ≠ "#" ∧
      (a.text == "---" || a.ruled) = true := by
    have hb : (bar.text = "---") := h.bar.text
    cases e : A with
    | nil =>
      obtain ⟨b, e', _⟩ := markRuled_cons bar (N ++ C)
      refine ⟨_, _, e', ?_, ?_⟩
      · show bar.text ≠ "#"; rw [hb]; decide
      · show (bar.text == "---" || _) = true; rw [hb]; simp
    | cons a A0 =>
      have hw := h.prems.words
      rw [e] at hw
      obtain ⟨a', A', e', hr⟩ := markRuled_head hb (h.bar.line bar (by simp)).1 (Y := N ++ C) A0 a (by
        intro t ht
        obtain ⟨w1, _, w3, w4, w5⟩ := hw t ht
        exact ⟨w1, w3, by rw [(h.bar.line bar (by simp)).2.1]; exact w4, w5⟩)
      refine ⟨a', A', e', ?_, by rw [hr]; simp⟩
      have h1 := markRuled_unr (a :: A0 ++ bar :: (N ++ C))
      rw [e', List.cons_append, List.map_cons, List.map_cons, List.cons.injEq] at h1
      rw [(unr_eq h1.1).1]
      have hp := h.prems
      rw [e] at hp
      exact first hp
  have hu := markRuled_unr (A ++ bar :: (N ++ C))
  generalize markRuled (A ++ bar :: (N ++ C)) = T' at hfirst hu
  have hl' : (leadingName ops T').isSome = false := by
    rw [← leadingName_unr, hu, leadingName_unr]; exact hl
  obtain ⟨A', bar', N', C', rfl, h', _⟩ := h.unr hu
  obtain ⟨a, T, e, ha, hr⟩ := hfirst
  have hcut : nextItem (a :: T) = (a :: T, []) := by
    unfold nextItem
    have : (a.text != "#" && (a.text == "---" || a.ruled)) = true := by rw [hr]; simp [ha]
    dsimp only
    rw [this, splitItem_all _ _ _ (by rw [← e]; exact h'.noCut)]; rfl
  have hterm : ∀ eof, ∃ t, term ops eof (a :: T) = .ok t ∧ t.erase = .node () (.rule name) (hs ++ [c]) := by
    intro eof
    obtain ⟨t, e1, e2⟩ := h'.body eof
    rw [e] at e1 hl'
    refine ⟨t, ?_, e2⟩
    unfold term
    have : leadingName ops (a :: T) = none := by simpa using hl'
    rw [this]
    simp [e1, bind, Except.bind]; rfl
  rw [e]
  unfold items'
  simp only [hcut]
  obtain ⟨t, e1, e2⟩ := hterm (((a :: T).getLast?.map (·.span.stop)).getD a.span.start)
  refine ⟨t, ?_, e2⟩
  simp only [beq_iff_eq, ha, ite_false, e1, bind, Except.bind]
  unfold items'
  rfl
where
  first {ops hs a A0} (h : Prems ops 1 hs (a :: A0)) : a.text ≠ "#" := by
    generalize e : a :: A0 = X at h
    cases h with
    | nil => cases e
    | cons h1 _ _ =>
      obtain ⟨t, ts, rfl, _, h4⟩ := h1.head
      rw [List.cons_append] at e
      cases e; exact h4
end

/-- 横線の規則の往復。表示できたなら、ファイルとして読み直すと、同じ規則が 1 つ読める。 -/
theorem roundtrip_rule (ops : Ops) (hops : Declared ops) (name : String) (cs : List (Hedge Unit)) (s : String)
    (hprint : print ops (.node () (.rule name) cs) = .ok s) :
    ∃ t, parseProgram s ops = .ok (ops, [t]) ∧ t.erase = .node () (.rule name) cs := by
  have ht := hops.table
  unfold print at hprint
  dsimp only at hprint
  split at hprint
  case h_2 => cases hprint
  rename_i c hc
  obtain ⟨ps, h1, hprint⟩ := bind_ok hprint
  rcases ite_cases hprint with ⟨_, h⟩ | ⟨hbar, hprint⟩
  · cases h
  obtain ⟨last, h2, hprint⟩ := bind_ok hprint
  rcases ite_cases hprint with ⟨_, h⟩ | ⟨hlook, hprint⟩
  · cases h
  cases hprint
  have hcs : cs = cs.dropLast ++ [c] := by
    obtain ⟨ys, e⟩ := List.getLast?_eq_some_iff.1 hc
    rw [e]; simp
  obtain ⟨xs, e1, e2, hx, hprems⟩ := premises_lines ht h1
  obtain ⟨Tl, hl, honl⟩ := printLine_ok ht h2
  obtain ⟨bar, N, hb, hbl⟩ := barLine_ok (name := name) (by simpa using hbar)
  have hs : ps.foldr (fun p s => p ++ "\n" ++ s) (barLine name ++ "\n" ++ last) =
      joinLines ((xs ++ [(barLine name, bar :: N)]).map (·.1)) last := by
    unfold joinLines
    rw [List.map_append, e1, List.foldr_append]; rfl
  have hlex := lex_lines (xs := xs ++ [(barLine name, bar :: N)]) (last := last) (Tl := Tl) (by
    intro x hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hx x hm
    · rw [List.mem_singleton] at hm; rw [hm]; exact hb) hl.lex
  rw [hs] at hlook ⊢
  generalize joinLines ((xs ++ [(barLine name, bar :: N)]).map (·.1)) last = s at hlook hlex ⊢
  have e3 : stack 0 ((xs ++ [(barLine name, bar :: N)]).map (·.2) ++ [Tl]) =
      stack 0 (xs.map (·.2)) ++ bar.down xs.length ::
        (N.map (Token.down xs.length) ++ Tl.map (Token.down (xs.length + 1))) := by
    rw [List.map_append, List.append_assoc, stack_append]
    simp [stack]
  rw [e3] at hlex
  have hr : RuleToks ops name cs.dropLast c (stack 0 (xs.map (·.2))) (bar.down xs.length)
      (N.map (Token.down xs.length)) (Tl.map (Token.down (xs.length + 1))) := by
    refine ⟨hprems 0, ?_, ?_⟩
    · rw [← e2]; exact hbl.down _
    · rw [← e2]; rw [Nat.add_assoc]; exact honl.down _
  have hlook' : (File.leadingName ops (stack 0 (xs.map (·.2)) ++ bar.down xs.length ::
        (N.map (Token.down xs.length) ++ Tl.map (Token.down (xs.length + 1))))).isSome = false := by
    unfold looksNamed at hlook
    rw [hlex] at hlook
    simpa using hlook
  generalize hT : stack 0 (xs.map (·.2)) ++ bar.down xs.length ::
        (N.map (Token.down xs.length) ++ Tl.map (Token.down (xs.length + 1))) = T at hlex
  have hlen : ∃ k, T.length = k + 1 := by
    rw [← hT]; exact ⟨_, by rw [List.length_append, List.length_cons]; rfl⟩
  obtain ⟨k, hk⟩ := hlen
  rw [parseProgram_eq]; unfold File.file
  simp only [hlex, hk, bind, Except.bind]
  rw [← hT]
  obtain ⟨t, e4, e5⟩ := hr.items hlook' _ _ k
  exact ⟨t, e4, by rw [e5, ← hcs]⟩

/-! ## 具体例

`#guard` はビルドのときに式を計算し、`true` でなければ失敗する。
定理があるので、ここは実装と定理の言い方を見比べるための例。 -/

private def small : Ops :=
  match parseProgram "#op 65 left _+_\n#op 70 left _*_" with
  | .ok (ops, _) => ops
  | .error _ => []

private def roundtrips (src : String) : Bool :=
  match parse small src with
  | .error _ => false
  | .ok t =>
    match print small t with
    | .error _ => false
    | .ok s => (parse small s).toOption.any fun t' => t'.erase == t.erase

#guard roundtrips "a + b * c"
#guard roundtrips "(a + b) * f[c, d + e]"

/-! ## 2026-12-17 に見つけた反例

この定理は、ここにある 4 つを直すまで偽だった。1 と 2 は、fuzz がリストを作らなかったので見つからなかった。
3 と 4 は、証明を始めるときに見つけた。

1. `|` がリストの区切りと、ふつうの名前や演算子を兼ねていた。
   `|` は名前にせず、`|` で始まる中置・後置の演算子の優先順位は 10 以下にした。
2. 引数やリストの要素を、後ろの `,` や `|` を考えずに表示していた。右端に穴がある演算子が、区切りを取り込む。
3. `print` が、`#rule` の形（`_:-_,_` など）を演算子として表示していた。読み直せないので、演算子だけを引く。
4. `Declared` が任意の `Op` を許していて、`"x y"` のような 1 語でない名前が入った。`#op` と同じ道筋に限った。 -/

private def separators : Ops :=
  match parseProgram "#op 3 right _,_\n#op 2 right _|_\n#op 1 none then_" with
  | .ok (ops, _) => ops
  | .error _ => []

private def survives (h : Hedge Unit) : Bool :=
  match print separators h with
  | .error _ => false
  | .ok s => (parse separators s).toOption.any fun t => t.erase == h

private def a : Hedge Unit := .node () (.sym "a") []
private def thenA : Hedge Unit := .node () (.mix "then_") [a]
private def nil : Hedge Unit := .node () (.sym "[]") []

#guard survives (.node () (.sym "f") [thenA, a])
#guard survives (.node () (.mix "[_|_]") [thenA, .node () (.mix "[_|_]") [a, nil]])
#guard survives (.node () (.mix "[_|_]") [thenA, a])
#guard (parseProgram "#op 11 none _|_").toOption.isNone

private def ruleOnly : Ops := (Ops.addRule [] ":-" ",").toOption.getD []
#guard (print ruleOnly (.node () (.mix "_:-_,_") [a, a, a])).toOption.isNone

/-! ## 2026-12-18 に見つけた反例（横線の規則）

どれも、`print` が読み直せない文字列や、違う規則に読める文字列を返していた。今はエラーにする。

1. 規則の名前 `;;` は、項目の区切りとして読まれる。
2. `_{_` のように `{` が閉じない演算子が前提にあると、横線を見つけられない。
3. 前提の先頭に付けた括弧 `(foo)` が、`#name (fo_)` で宣言した規則の名前に読める。 -/

private def prints (decls : String) (h : Hedge Unit) : Bool :=
  match parseProgram decls with
  | .ok (ops, _) => (print ops h).toOption.isSome
  | .error _ => false

#guard prints "" (.node () (.rule "E-A") [a, a])
#guard !prints "" (.node () (.rule ";;") [a, a])
#guard !prints "#op 5 _{_" (.node () (.rule "") [.node () (.mix "_{_") [a, a], a])
#guard !prints "#op 5 foo\n#op 5 _foo_\n#name (fo_)" (.node () (.rule "") [.node () (.mix "foo") [], a])

/-- info: 'Mixfix.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roundtrip

/-- info: 'Mixfix.roundtrip_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roundtrip_rule

end Mixfix
