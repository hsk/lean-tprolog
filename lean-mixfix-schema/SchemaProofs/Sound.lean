import MixfixSchema

/-!
# 検査器の健全性

「検査器が `true` を返したら、仕様の意味でも当てはまる」。燃料についての帰納法。
逆（完全性）は `SchemaProofs/Complete.lean`。
-/
namespace Mixfix.Schema

theorem asMany_eq {p q : Pat} (h : asMany p = some q) : p = .node () (.sym "many") [q] := by
  unfold asMany at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

theorem sound_both (g : Grammar) : ∀ fuel,
    (∀ seen p t, check g fuel seen p t = true → Matches g p t) ∧
    (∀ ps ts, checkList g fuel ps ts = true → MatchesList g ps ts) := by
  intro fuel
  induction fuel with
  | zero => constructor <;> intros <;> simp_all [check, checkList]
  | succ fuel ih =>
    obtain ⟨ihc, ihl⟩ := ih
    constructor
    · intro seen ⟨_, l, ps⟩ ⟨_, l', ts⟩ h
      unfold check at h
      split at h
      · -- 形が名前だけ
        rename_i n
        split at h
        · -- 定義した名前
          rename_i as hn
          simp only [Bool.and_eq_true, List.any_eq_true] at h
          obtain ⟨_, a, ha, hc⟩ := h
          exact .defined hn ha (ihc _ _ _ hc)
        · -- 組み込みか、そのままの名前
          rename_i hn
          split at h
          · rename_i s
            split at h
            · rename_i e; subst e; exact .int hn h
            · rename_i hi
              split at h
              · rename_i e; subst e; exact .ident hn h
              · rename_i hd
                simp at h; subst h
                exact .same (fun _ m e => by cases e; exact ⟨hn, hi, hd⟩) .nil
          · simp at h
      · -- 見出しが同じで、子が当てはまる
        rename_i hshape
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨e, hc⟩ := h
        subst e
        exact .same (fun hp m e => absurd hp (hshape m e)) (ihl _ _ hc)
    · intro ps ts h
      cases ps with
      | nil =>
        simp [checkList] at h
        subst h; exact .nil
      | cons p ps =>
        unfold checkList at h
        split at h
        · -- 最後の `many[q]`
          rename_i q hm
          simp only [List.all_eq_true] at h
          rw [asMany_eq hm]
          exact .many fun t ht => ihc _ _ _ (h t ht)
        · rename_i ps _ _ hm
          cases ts with
          | nil => simp at h
          | cons t ts =>
            simp only [Bool.and_eq_true] at h
            have hn : ps = [] → asMany p = none := fun e => by
              cases hq : asMany p with
              | none => rfl
              | some q => exact absurd hq (hm q e)
            exact .cons hn (ihc _ _ _ h.1) (ihl _ _ h.2)

theorem accepts_sound (g : Grammar) (start : String) (t : Pat) (h : accepts g start t = true) :
    Matches g (.node () (.sym start) []) t :=
  (sound_both g _).1 _ _ _ h

end Mixfix.Schema
