import Mixfix

/-!
連想配列で引く表 `Ops.index` は、表を先頭から探す仕様 `Ops.lookup` と同じ関数になる。
ほかの証明は `Ops.lookup` について書き、実装の `parse` などはこの等式で書き換える。
-/
namespace Mixfix

open Std

/-- 連想配列で引いた結果は、条件に合う最初の演算子。 -/
theorem keyed_get (p : Op → Bool) (key : Op → String) (t : String) :
    ∀ ops : Ops, (ops.keyed p key)[t]? = ops.find? (fun o => p o && key o == t)
  | [] => by simp [Ops.keyed]
  | o :: ops => by
    have ih := keyed_get p key t ops
    simp only [Ops.keyed, List.foldr_cons] at ih ⊢
    rw [List.find?_cons]
    by_cases hp : p o <;> simp only [hp, Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true]
    · rw [HashMap.getElem?_insert]
      by_cases hk : key o = t
      · simp [hk]
      · rw [show (key o == t) = false from by simpa using hk]; simp [ih]
    · exact ih

theorem insertAll_contains (t : String) (s : HashSet String) :
    ∀ ns : List String, (ns.foldr (fun n s => s.insert n) s).contains t = (ns.contains t || s.contains t)
  | [] => by simp
  | n :: ns => by
    simp only [List.foldr_cons, HashSet.contains_insert, insertAll_contains t s ns, List.contains_cons]
    rw [Bool.or_assoc]; by_cases h : n = t
    · simp [h]
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-- 語の集合に入っていることは、条件に合う演算子のどれかに出ること。 -/
theorem wordSet_contains (p : Op → Bool) (words : Op → List String) (t : String) :
    ∀ ops : Ops, (ops.wordSet p words).contains t = ops.any (fun o => p o && (words o).contains t)
  | [] => by simp [Ops.wordSet]
  | o :: ops => by
    have ih := wordSet_contains p words t ops
    simp only [Ops.wordSet, List.foldr_cons, List.any_cons] at ih ⊢
    rw [← ih]
    by_cases hp : p o <;> simp [hp, insertAll_contains]

theorem index_eq (ops : Ops) : ops.index = ops.lookup := by
  have pre (t : String) := keyed_get (fun o => o.kind == .op && !o.leftOpen) Op.lead t ops
  have inf (t : String) := keyed_get (fun o => o.kind == .op && o.leftOpen) Op.lead t ops
  have rul (t : String) := keyed_get (fun o => o.kind == .rule) Op.lead t ops
  simp only [Ops.index, Ops.lookup, Lookup.mk.injEq]
  refine ⟨funext fun t => ?_, funext fun t => ?_, ?_, funext fun t => ?_, funext fun t => ?_,
    funext fun t => ?_, trivial⟩
  · rw [pre]; simp [Ops.prefixOf, Bool.and_assoc]
  · rw [inf]; simp [Ops.infixOf, Bool.and_assoc]
  · rw [inf]; simp [Ops.juxta, Ops.infixOf, Bool.and_assoc]
  · rw [wordSet_contains]; rfl
  · rw [wordSet_contains]; rfl
  · rw [rul]; rfl

theorem index_fun : Ops.index = Ops.lookup := funext index_eq

/-- 高速化しても意味は変わらない。式の構文解析は、表を `List` で探す版と同じ結果を返す。 -/
theorem parse_eq (ops : Ops) (src : String) : parse ops src = parseWith ops.lookup src := by
  unfold parse; rw [index_eq]

/-- ファイル全体でも同じ。宣言で表が変わるたびに作り直す索引も、`List` で探す版と同じ。 -/
theorem parseProgram_eq (src : String) (ops : Ops) (files : String → Option String) :
    parseProgram src ops files = File.file Ops.lookup files 16 ops src := by
  unfold parseProgram; rw [index_fun]

/-- info: 'Mixfix.parseProgram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseProgram_eq

/-- info: 'Mixfix.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_eq

end Mixfix
