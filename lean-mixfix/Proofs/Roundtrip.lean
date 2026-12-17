import Proofs.Print

/-!
# 目標: 表示して読み直すと、同じ木になる

`print` の往復（式の場合）を証明した。筋道は次のとおり。

1. `Proofs/Lex.lean`: 語の列を文字列にして `lex` すると、同じ語の列に戻る。
2. `Proofs/Table.lean`: 宣言の検査を通った表では、同じ語の演算子が 1 つに決まるなど。
3. `Proofs/Read.lean`、`Proofs/Print.lean`: `pieces` が作った語の列を、`expr` が元の木に読む。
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
  obtain ⟨ts, hlex, hfit⟩ := lex_render good
  obtain ⟨t, ht, herase⟩ := reads.done hfit (Nat.le_refl _) (R := [])
    ((ts.getLast?.map (·.span.stop)).getD ⟨1, 1⟩) trivial (fol' := none) trivial (below_none _)
    (f := fuelFor ts) (by unfold fuelFor; omega)
  refine ⟨t, ?_, herase⟩
  rw [List.append_nil] at ht
  unfold parse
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

/-- info: 'Mixfix.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roundtrip

end Mixfix
