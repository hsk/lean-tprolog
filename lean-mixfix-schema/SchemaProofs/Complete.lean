import SchemaProofs.Sound

/-!
# 検査器の完全性

「仕様の意味で当てはまるなら、`accepts` は `true` を返す」。健全性と合わせて
`accepts_iff` になる。

示すことは 2 つある。

1. **循環を避けても困らない。** 検査器は、同じ木に対して展開中の名前をもう一度は
   展開しない。仕様の導出は `a ::= b`、`b ::= a` の循環を回ってもよいが、名前の展開の
   列（`Chain`）から循環を切り取れば、同じ名前が 2 度出ない列が残る（`Chain.nodup`）。
   そのような列の長さは、定義の数を超えない。
2. **燃料が足りる。** 木の 1 段につき、名前の展開（定義の数まで）、見出しの比較（1）、
   子の列（子の数 + 1）を使う。`accepts` の燃料は、これを木の深さの分だけ賄う。
-/
namespace Mixfix.Schema

/-! ## 木の深さと幅 -/

theorem foldl_max_ge : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], _ => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max_ge l (max a b)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with e | hx
    · subst e; omega
    · exact h2 x hx

theorem depth_pos (t : Pat) : 1 ≤ depth t := by
  obtain ⟨a, l, cs⟩ := t
  rw [depth.eq_1]; omega

theorem depth_child {a l} {cs : List Pat} {c : Pat} (h : c ∈ cs) :
    depth c + 1 ≤ depth (.node a l cs) := by
  rw [depth.eq_1 a l cs, Nat.add_comm 1]
  refine Nat.add_le_add_right ?_ 1
  exact (foldl_max_ge _ 0).2 _ (List.mem_map.2 ⟨⟨c, h⟩, List.mem_attach _ _, rfl⟩)

theorem width_child {a l} {cs : List Pat} {c : Pat} (h : c ∈ cs) :
    width c ≤ width (.node a l cs) := by
  rw [width.eq_1 a l cs]
  refine Nat.le_trans ?_ (Nat.le_add_left _ cs.length)
  exact (foldl_max_ge _ 0).2 _ (List.mem_map.2 ⟨⟨c, h⟩, List.mem_attach _ _, rfl⟩)

theorem length_le_width {a l} {cs : List Pat} : cs.length ≤ width (.node a l cs) := by
  rw [width.eq_1 a l cs]; omega

/-! ## 名前の展開の列 -/

/-- 形 `p` から名前を `path` の順に展開すると、木 `t` に当てはまる、名前でない形に着く。 -/
inductive Chain (g : Grammar) (t : Pat) : Pat → List String → Prop where
  | base {p} : Matches g p t → (∀ n, p = .node () (.sym n) [] → g.lookup n = none) →
      Chain g t p []
  | step {n as a path} : g.lookup n = some as → a ∈ as → Chain g t a path →
      Chain g t (.node () (.sym n) []) (n :: path)

theorem chain_of {g : Grammar} : ∀ {p t}, Matches g p t → ∃ path, Chain g t p path
  | _, _, .defined hn ha h =>
    let ⟨_, c⟩ := chain_of h
    ⟨_, .step hn ha c⟩
  | _, _, .int hn hs => ⟨_, .base (.int hn hs) fun n e => by cases e; exact hn⟩
  | _, _, .ident hn hs => ⟨_, .base (.ident hn hs) fun n e => by cases e; exact hn⟩
  | _, _, .same hp hl => ⟨_, .base (.same hp hl) fun n e => by cases e; exact (hp rfl n rfl).1⟩

/-- 列の途中の名前からも、残りの列で着ける。 -/
theorem Chain.suffix {g : Grammar} {t : Pat} {n : String} {ys : List String} :
    ∀ (xs : List String) {p}, Chain g t p (xs ++ n :: ys) →
      Chain g t (.node () (.sym n) []) (n :: ys)
  | [], _, h => by cases h; exact .step (by assumption) (by assumption) (by assumption)
  | _ :: xs, _, h => by cases h; exact Chain.suffix xs (by assumption)

/-- 循環を切り取れば、同じ名前が 2 度出ない列が残る。 -/
theorem Chain.nodup {g : Grammar} {t : Pat} {p : Pat} {path : List String}
    (h : Chain g t p path) : ∃ path', path'.Nodup ∧ Chain g t p path' := by
  induction h with
  | base hm hp => exact ⟨[], .nil, .base hm hp⟩
  | @step n as a path hn ha _ ih =>
    obtain ⟨path', hd, hc⟩ := ih
    by_cases hmem : n ∈ path'
    · obtain ⟨xs, ys, e⟩ := List.append_of_mem hmem
      subst e
      exact ⟨n :: ys, hd.sublist (List.sublist_append_right _ _), hc.suffix xs⟩
    · exact ⟨n :: path', List.nodup_cons.2 ⟨hmem, hd⟩, .step hn ha hc⟩

theorem mem_keys_of_lookup {β} (k : String) (v : β) :
    ∀ l : List (String × β), l.lookup k = some v → k ∈ l.map Prod.fst
  | [], h => by simp at h
  | (k', v') :: l, h => by
    simp only [List.lookup_cons] at h
    cases hk : k == k'
    · rw [hk] at h; exact List.mem_cons_of_mem _ (mem_keys_of_lookup k v l h)
    · rw [beq_iff_eq] at hk; subst hk; exact List.mem_cons_self ..

theorem Chain.keys {g : Grammar} {t p path} (h : Chain g t p path) :
    ∀ m ∈ path, m ∈ g.map Prod.fst := by
  induction h with
  | base => simp
  | @step n as _ _ hn _ _ ih =>
    intro m hm
    rcases List.mem_cons.1 hm with e | hm
    · subst e; exact mem_keys_of_lookup _ _ _ hn
    · exact ih m hm

theorem Chain.length_le {g : Grammar} {t p path} (h : Chain g t p path) (hd : path.Nodup) :
    path.length ≤ g.length := by
  have := hd.length_le_of_subset h.keys
  simpa using this

/-! ## 燃料が足りること -/

/-- 名前の展開の列をたどる。名前でない形に着いたら `base` に任せる。 -/
theorem chain_check (g : Grammar) (t : Pat) (X : Nat)
    (base : ∀ p seen F, Matches g p t → (∀ n, p = .node () (.sym n) [] → g.lookup n = none) →
      X ≤ F → check g F seen p t = true) :
    ∀ {p path}, Chain g t p path → ∀ seen F, path.Nodup → (∀ m ∈ path, m ∉ seen) →
      X + path.length ≤ F → check g F seen p t = true := by
  intro p path h
  induction h with
  | base hm hp => intro seen F _ _ hF; exact base _ seen F hm hp (by simpa using hF)
  | @step n as a path hn ha _ ih =>
    intro seen F hd hs hF
    obtain ⟨hn', hd⟩ := List.nodup_cons.1 hd
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hF; omega⟩
    obtain ⟨⟨⟩, l', ts⟩ := t
    have hns : n ∉ seen := hs n List.mem_cons_self
    have hc := ih (n :: seen) F hd (fun m hm hm' => by
      rcases List.mem_cons.1 hm' with e | hm'
      · subst e; exact hn' hm
      · exact hs m (List.mem_cons_of_mem _ hm) hm') (by simp at hF; omega)
    unfold check
    simp only [hn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    exact ⟨by simpa using hns, a, ha, hc⟩

/-- 子の列。子のそれぞれが燃料 `B` で通るなら、列は `B + 子の数 + 1` で通る。 -/
theorem checkList_of (g : Grammar) (B : Nat) : ∀ (ts ps : List Pat), MatchesList g ps ts →
    (∀ t ∈ ts, ∀ p F, Matches g p t → B ≤ F → check g F [] p t = true) →
    ∀ F, B + ts.length + 1 ≤ F → checkList g F ps ts = true := by
  intro ts
  induction ts with
  | nil =>
    intro ps h _ F hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    cases h with
    | nil => simp [checkList]
    | many => simp [checkList, asMany]
  | cons t ts ih =>
    intro ps h hc F hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [List.length_cons] at hF
    cases h with
    | many hm =>
      simp only [checkList, asMany, List.all_eq_true]
      exact fun u hu => hc u hu _ _ (hm u hu) (by omega)
    | @cons p ps _ _ hmany hp hl =>
      unfold checkList
      split
      · rename_i _ _ q hq; exact absurd hq (by rw [hmany rfl]; simp)
      · rename_i ps _ _ _
        simp only [Bool.and_eq_true]
        exact ⟨hc t List.mem_cons_self _ _ hp (by omega),
          ih ps hl (fun u hu => hc u (List.mem_cons_of_mem _ hu)) F (by omega)⟩

/-- 深さ `d` までの木は、燃料 `d * (定義の数 + 幅 + 2) + 定義の数 + 1` で通る。 -/
theorem complete_depth (g : Grammar) (W : Nat) : ∀ d (t p : Pat) F,
    depth t ≤ d → width t ≤ W → Matches g p t →
    d * (g.length + W + 2) + g.length + 1 ≤ F → check g F [] p t = true := by
  intro d
  induction d with
  | zero => intro t _ _ ht; have := depth_pos t; omega
  | succ d ih =>
    intro t p F hd hw hm hF
    -- 名前でない形から始まる場合
    have base : ∀ p seen F, Matches g p t →
        (∀ n, p = .node () (.sym n) [] → g.lookup n = none) →
        (d + 1) * (g.length + W + 2) + 1 ≤ F → check g F seen p t = true := by
      intro p seen F hm hp hF
      obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      cases hm with
      | defined hn => simp [hp _ rfl] at hn
      | int hn hs => simp [check, hn, hs]
      | ident hn hs => simp [check, hn, hs]
      | @same l ps ts hplain hl =>
        by_cases hleaf : ∃ n, l = .sym n ∧ ps = []
        · obtain ⟨n, rfl, rfl⟩ := hleaf
          obtain ⟨h1, h2, h3⟩ := hplain rfl n rfl
          cases hl
          simp [check, h1, h2, h3]
        · have hlen : ts.length ≤ W := Nat.le_trans length_le_width hw
          have hl' := checkList_of g (d * (g.length + W + 2) + g.length + 1) ts ps hl
            (fun u hu q F hq hF => ih u q F
              (by have := depth_child (a := ()) (l := l) hu; omega)
              (Nat.le_trans (width_child hu) hw) hq hF) F
            (by rw [Nat.succ_mul] at hF; omega)
          unfold check
          split
          · exact absurd ⟨_, rfl, rfl⟩ hleaf
          · simp [hl']
    obtain ⟨path, hc⟩ := chain_of hm
    obtain ⟨path, hd', hc⟩ := hc.nodup
    exact chain_check g t _ base hc [] F hd' (by simp)
      (by have := hc.length_le hd'; omega)

/-- **完全性.** 定義 `start` に当てはまる木は、`accepts` が受け付ける。 -/
theorem accepts_complete (g : Grammar) (start : String) (t : Pat)
    (h : Matches g (.node () (.sym start) []) t) : accepts g start t = true := by
  unfold accepts
  apply complete_depth g (width t) (depth t) t _ _ (Nat.le_refl _) (Nat.le_refl _) h
  have := Nat.mul_le_mul_left (depth t)
    (show g.length + width t + 2 ≤ 2 * g.length + width t + 2 by omega)
  rw [Nat.succ_mul]
  omega

theorem accepts_iff (g : Grammar) (start : String) (t : Pat) :
    accepts g start t = true ↔ Matches g (.node () (.sym start) []) t :=
  ⟨accepts_sound g start t, accepts_complete g start t⟩

end Mixfix.Schema
