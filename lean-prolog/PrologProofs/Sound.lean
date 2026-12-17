import Prolog.Solve

/-!
# 健全性

`solve` が返した置き換えを適用すると、どのゴールも節から導ける。
-/
namespace Prolog
open Term

/-- 節と組み込みから導けるゴール。 -/
inductive Derives (P : Program) : Term → Prop where
  | clause {c} (ρ : Nat → Term) : c ∈ P → (∀ b ∈ c.body, Derives P (b.sub ρ)) →
      Derives P (c.head.sub ρ)
  | truth {sp} : Derives P (.node sp (.sym "true") [])
  | conj {sp a b} : Derives P a → Derives P b → Derives P (.node sp (.mix "_,_") [a, b])
  | inl {sp a b} : Derives P a → Derives P (.node sp (.mix "_|_") [a, b])
  | inr {sp a b} : Derives P b → Derives P (.node sp (.mix "_|_") [a, b])
  | eq {sp a b} : a.strip = b.strip → Derives P (.node sp (.mix "_=_") [a, b])
  | neq {sp a b} : a.ground = true → b.ground = true → a.strip ≠ b.strip →
      Derives P (.node sp (.mix "_!=_") [a, b])
  | is {sp a e n} : eval e = some n → a.strip = (int n).strip →
      Derives P (.node sp (.mix "_is_") [a, e])
  | cmp {sp m f a b x y} : compare? m = some f → eval a = some x → eval b = some y →
      f x y = true → Derives P (.node sp (.mix m) [a, b])
  | isInt {sp a n} : toInt? a = some n → Derives P (.node sp (.sym "integer") [a])
  | isAtom {sp a} : isAtom a = true → Derives P (.node sp (.sym "atom") [a])
  | cut {sp} : Derives P (.node sp (.sym "!") [])
  /-- 否定については何も主張しない（失敗が「偽」を意味することは示さない）。 -/
  | naf {sp a} : Derives P (.node sp (.mix "\\+_") [a])
  /-- 位置だけが違うゴールは同じ。 -/
  | congr {a b} : a.strip = b.strip → Derives P a → Derives P b

/-! ## 置き換えの性質 -/

/-- 項の構造に沿った帰納法。 -/
theorem Term.induct' {p : Term → Prop} (var : ∀ n, p (.var n))
    (node : ∀ sp l as, (∀ a ∈ as, p a) → p (.node sp l as)) : ∀ t, p t :=
  fun t => Term.rec (motive_1 := p) (motive_2 := fun as => ∀ a ∈ as, p a) var node
    (by simp) (fun _ _ h hs => by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hs a ha) t

theorem sub_sub (ρ τ : Nat → Term) (t : Term) : (t.sub ρ).sub τ = t.sub (fun n => (ρ n).sub τ) := by
  induction t using Term.induct' with
  | var n => simp [sub]
  | node sp l as ih =>
    simp only [sub, List.map_map, node.injEq, true_and]
    exact List.map_congr_left fun a ha => ih a ha

theorem sub_var (t : Term) : t.sub .var = t := by
  induction t using Term.induct' with
  | var n => simp [sub]
  | node sp l as ih =>
    simp only [sub, node.injEq, true_and]
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun a ha => ih a ha

theorem single_eq_sub (x : Nat) (u t : Term) :
    Term.single x u t = t.sub (fun n => if n = x then u else .var n) := by
  induction t using Term.induct' with
  | var n => simp [single, sub]
  | node sp l as ih =>
    simp only [single, sub, node.injEq, true_and]
    exact List.map_congr_left fun a ha => ih a ha

/-- 置き換えの列は、1 回の置き換えと同じ。 -/
theorem apply_eq_sub (σ : Subst) (t : Term) : σ.apply t = t.sub (fun n => σ.apply (.var n)) := by
  induction σ generalizing t with
  | nil => simp only [Subst.apply]; exact (sub_var t).symm
  | cons b σ ih =>
    obtain ⟨x, u⟩ := b
    simp only [Subst.apply]
    rw [ih, single_eq_sub, sub_sub]
    congr 1
    funext n
    have e : (if n = x then u else Term.var n) = Term.single x u (.var n) := by simp [single]
    rw [e]
    exact (ih _).symm

theorem apply_append (σ τ : Subst) (t : Term) : Subst.apply (σ ++ τ) t = τ.apply (σ.apply t) := by
  induction σ generalizing t with
  | nil => rfl
  | cons b σ ih => obtain ⟨x, u⟩ := b; exact ih _

theorem strip_sub (ρ : Nat → Term) (t : Term) :
    (t.sub ρ).strip = t.strip.sub (fun n => (ρ n).strip) := by
  induction t using Term.induct' with
  | var n => simp [sub, strip]
  | node sp l as ih =>
    simp only [sub, strip, List.map_map, node.injEq, true_and]
    exact List.map_congr_left fun a ha => ih a ha

theorem strip_apply {s t : Term} (σ : Subst) (h : s.strip = t.strip) :
    (σ.apply s).strip = (σ.apply t).strip := by
  rw [apply_eq_sub σ s, apply_eq_sub σ t, strip_sub, strip_sub, h]

theorem strip_rename (base sp) (t : Term) :
    (rename base sp t).strip = (t.sub (fun n => .var (base + n))).strip := by
  induction t using Term.induct' with
  | var n => simp [rename, sub]
  | node sp' l as ih =>
    simp only [rename, sub, strip, List.map_map, node.injEq, true_and]
    exact List.map_congr_left fun a ha => ih a ha

/-! ## 単一化 -/

theorem single_not_occurs (x : Nat) (u t : Term) (h : t.occurs x = false) : Term.single x u t = t := by
  induction t using Term.induct' with
  | var n =>
    have : n ≠ x := by simpa [occurs] using h
    simp [single, this]
  | node sp l as ih =>
    simp only [occurs, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at h
    simp only [single, node.injEq, true_and]
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun a ha => ih a ha (by simpa using h a ha)

theorem map_strip_of_zip (f : Term → Term) : ∀ (as bs : List Term), as.length = bs.length →
    (∀ p ∈ as.zip bs, (f p.1).strip = (f p.2).strip) →
    (as.map f).map strip = (bs.map f).map strip := by
  intro as
  induction as with
  | nil => intro bs h _; cases bs <;> simp_all
  | cons a as ih =>
    intro bs h hp
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hp (a, b) (by simp), ih bs (by simpa using h) fun p m => hp p (by simp [m])⟩

theorem unify_sound : ∀ fuel eqs σ, unifyList fuel eqs = .ok σ →
    ∀ p ∈ eqs, (σ.apply p.1).strip = (σ.apply p.2).strip := by
  intro fuel
  induction fuel with
  | zero => intro eqs σ h; simp [unifyList] at h
  | succ fuel ih =>
    intro eqs σ h
    cases eqs with
    | nil => simp
    | cons e eqs =>
      obtain ⟨s, t⟩ := e
      -- 変数に項を入れる場合
      have bind : ∀ x u σ, u.occurs x = false →
          unifyList fuel (eqs.map fun (a, b) => (Term.single x u a, Term.single x u b)) = .ok σ →
          Subst.apply ((x, u) :: σ) (.var x) = Subst.apply ((x, u) :: σ) u ∧
          ∀ p ∈ eqs, (Subst.apply ((x, u) :: σ) p.1).strip = (Subst.apply ((x, u) :: σ) p.2).strip := by
        intro x u σ ho hr
        refine ⟨?_, ?_⟩
        · simp only [Subst.apply]
          rw [single_not_occurs x u u ho]
          simp [single]
        · intro p hp
          exact ih _ _ hr (Term.single x u p.1, Term.single x u p.2)
            (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have finish : ∀ x u, (∀ τ : Subst, (Subst.apply τ s).strip = (Subst.apply τ t).strip ↔
            (Subst.apply τ (.var x)).strip = (Subst.apply τ u).strip) →
          (if u.occurs x then UResult.fail else
            match unifyList fuel (eqs.map fun (a, b) => (Term.single x u a, Term.single x u b)) with
            | .ok σ => .ok ((x, u) :: σ)
            | r => r) = .ok σ →
          ∀ p ∈ (s, t) :: eqs, (σ.apply p.1).strip = (σ.apply p.2).strip := by
        intro x u hiff h
        split at h
        · simp at h
        · rename_i ho
          split at h
          · rename_i σ' hr
            injection h with h; subst h
            obtain ⟨h1, h2⟩ := bind x u σ' (by simpa using ho) hr
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact (hiff _).mpr (by rw [h1])
            · exact h2 p hp
          · rename_i hne
            exact absurd h (hne σ)
      unfold unifyList at h
      simp only at h
      split at h
      · rename_i x y
        split at h
        · rename_i e
          subst e
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rfl
          · exact ih _ _ h p hp
        · exact finish x (.var y) (fun _ => Iff.rfl) h
      · exact finish _ _ (fun _ => Iff.rfl) h
      · exact finish _ _ (fun _ => eq_comm) h
      · rename_i sp l as sp' l' bs
        split at h
        · rename_i c
          obtain ⟨el, len⟩ := c
          subst el
          have hall := ih _ _ h
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · simp only [apply_eq_sub σ (.node _ _ _), sub, strip, node.injEq, true_and]
            refine map_strip_of_zip _ _ _ len fun q hq => ?_
            rw [← apply_eq_sub, ← apply_eq_sub]
            exact hall q (List.mem_append_left _ hq)
          · exact hall p (List.mem_append_right _ hp)
        · simp at h

/-! ## 実行 -/

/-- 答え `θ` は、どのゴールも導ける形にする。 -/
def Good (P : Program) (goals : List (Nat × Term)) (θ : Subst) : Prop :=
  ∀ g ∈ goals, Derives P (Subst.apply θ g.2)

theorem collect_good {α} (limit d : Nat) (f : α → Result) (Q : Subst → Prop) :
    ∀ (l : List α) (acc : Result), (∀ θ ∈ acc.answers, Q θ) → (∀ a ∈ l, ∀ θ ∈ (f a).answers, Q θ) →
    ∀ θ ∈ (collect limit d f l acc).answers, Q θ := by
  intro l
  induction l with
  | nil => intro acc h _; exact h
  | cons a as ih =>
    intro acc h hf
    unfold collect
    split
    · exact h
    · refine ih _ ?_ fun x hx => hf x (List.mem_cons_of_mem _ hx)
      intro θ hθ
      rcases List.mem_append.mp hθ with m | m
      · exact h θ m
      · exact hf a (by simp) θ m

theorem apply_node (θ : Subst) (sp l as) :
    θ.apply (.node sp l as) = .node sp l (as.map θ.apply) := by
  rw [apply_eq_sub]
  simp only [sub, node.injEq, true_and]
  exact List.map_congr_left fun a _ => (apply_eq_sub θ a).symm

theorem ground_sub (ρ : Nat → Term) (t : Term) (h : t.ground = true) : t.sub ρ = t := by
  induction t using Term.induct' with
  | var n => simp [ground] at h
  | node sp l as ih =>
    simp only [ground, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
    simp only [sub, node.injEq, true_and]
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun a ha => ih a ha (h a ha)

theorem ground_apply (θ : Subst) (t : Term) (h : t.ground = true) : θ.apply t = t := by
  rw [apply_eq_sub]; exact ground_sub _ _ h

theorem eval_ground (t : Term) : ∀ n, eval t = some n → t.ground = true := by
  induction t using Term.induct' with
  | var n => simp [eval]
  | node sp l as ih =>
    intro n h
    have : ∀ a ∈ as, ∃ m, eval a = some m := by
      unfold eval at h
      split at h
      · simp at *
      · rename_i e; injection e with _ _ e; subst e; simp
      · rename_i e; injection e with _ _ e; subst e
        intro a ha
        rw [Option.map_eq_some_iff] at h
        obtain ⟨m, hm, _⟩ := h
        simp at ha; subst ha; exact ⟨m, hm⟩
      · rename_i e; injection e with _ _ e; subst e
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, _⟩ := h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨x, hx⟩
        · simp at ha; subst ha; exact ⟨y, hy⟩
      · simp at h
    simp only [ground, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
    intro a ha
    obtain ⟨m, hm⟩ := this a ha
    exact ih a ha m hm

theorem same_strip (s : Term) : ∀ t, s.strip = t.strip → s.same t = true := by
  induction s using Term.induct' with
  | var n => intro t h; cases t <;> simp_all [strip, same]
  | node sp l as ih =>
    intro t h
    cases t with
    | var => simp [strip] at h
    | node sp' l' bs =>
      simp only [strip, node.injEq, true_and] at h
      obtain ⟨hl, hs⟩ := h
      simp only [same, hl, decide_true, Bool.true_and]
      clear hl
      induction as generalizing bs with
      | nil => cases bs <;> simp_all [same.sameList]
      | cons a as ih2 =>
        cases bs with
        | nil => simp at hs
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hs
          simp only [same.sameList, Bool.and_eq_true]
          exact ⟨ih a (by simp) b hs.1, ih2 (fun x hx => ih x (by simp [hx])) bs hs.2⟩

/-- ゴール `g` の読み方 `r` が、`g` の形を正しく言い当てている。 -/
def Shape (g : Term) : Goal → Prop
  | .truth => ∃ sp, g = .node sp (.sym "true") []
  | .conj a b => ∃ sp, g = .node sp (.mix "_,_") [a, b]
  | .disj a b => ∃ sp, g = .node sp (.mix "_|_") [a, b]
  | .eq a b => ∃ sp, g = .node sp (.mix "_=_") [a, b]
  | .neq a b => ∃ sp, g = .node sp (.mix "_!=_") [a, b]
  | .is a e => ∃ sp, g = .node sp (.mix "_is_") [a, e]
  | .cmp f a b => ∃ sp m, compare? m = some f ∧ g = .node sp (.mix m) [a, b]
  | .isInt a => ∃ sp, g = .node sp (.sym "integer") [a]
  | .isAtom a => ∃ sp, g = .node sp (.sym "atom") [a]
  | .cut => ∃ sp, g = .node sp (.sym "!") []
  | .naf a => ∃ sp, g = .node sp (.mix "\\+_") [a]
  | _ => True

theorem classify_shape (g : Term) : Shape g (classify g) := by
  unfold classify
  split
  · exact ⟨_, rfl⟩
  · trivial
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · split
      · rename_i f hf
        exact ⟨_, _, hf, rfl⟩
      · trivial
  · trivial

theorem solve_sound (P : Program) : ∀ depth limit next goals,
    ∀ θ ∈ (solve P limit depth next goals).answers, Good P goals θ := by
  intro depth
  induction depth with
  | zero =>
    intro limit next goals θ h
    cases goals with
    | nil => intro g hg; simp at hg
    | cons => simp [solve] at h
  | succ depth ih =>
    intro limit next goals
    cases goals with
    | nil => intro θ _ g hg; simp at hg
    | cons bg rest =>
      obtain ⟨barrier, g⟩ := bg
      -- 先頭のゴールが導けることと、残りが良いことから、全体が良い
      have cons : ∀ θ b, Derives P (Subst.apply θ g) → Good P rest θ → Good P ((b, g) :: rest) θ := by
        intro θ b h1 h2 x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact h2 x hx
      -- 単一化してから続きを解く場合
      have unifyThen : ∀ next' s t (more : List (Nat × Term)) θ,
          θ ∈ (match unify s t with
            | .ok σ => (solve P limit depth next'
                ((more ++ rest).map fun (b, t) => (b, σ.apply t))).map (σ ++ ·)
            | .fail => {}
            | .outOfFuel => { truncated := true } : Result).answers →
          (Subst.apply θ s).strip = (Subst.apply θ t).strip ∧ Good P (more ++ rest) θ := by
        intro next' s t more θ h
        split at h
        · rename_i σ hu
          simp only [Result.map, List.mem_map] at h
          obtain ⟨θ', hθ', e⟩ := h
          subst e
          refine ⟨?_, ?_⟩
          · rw [apply_append, apply_append]
            exact strip_apply θ' (unify_sound _ _ _ hu (s, t) (by simp))
          · intro x hx
            rw [apply_append]
            exact ih _ _ _ θ' hθ' (x.1, Subst.apply σ x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
        · simp at h
        · simp at h
      intro θ h
      have shape := classify_shape g
      have go := ih limit next rest θ
      unfold solve at h
      simp only at h
      split at h <;> rename_i e <;> rw [e] at shape <;> simp only [Shape] at shape
      · obtain ⟨sp, rfl⟩ := shape
        exact cons θ _ (by rw [apply_node]; exact .truth) (go h)
      · simp at h
      · rename_i a b
        obtain ⟨sp, rfl⟩ := shape
        have G := ih _ _ _ θ h
        refine cons θ _ ?_ fun x hx => G x (by simp [hx])
        rw [apply_node]
        exact .conj (G (barrier, a) (by simp)) (G (barrier, b) (by simp))
      · rename_i a b
        obtain ⟨sp, rfl⟩ := shape
        refine collect_good limit _ _ (Good P ((barrier, _) :: rest)) [a, b] {} (by simp) ?_ θ h
        intro x hx θ hθ
        have G := ih _ _ _ θ hθ
        refine cons θ _ ?_ fun y hy => G y (by simp [hy])
        rw [apply_node]
        have gx := G (barrier, x) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inl gx
        · exact .inr gx
      · rename_i a b
        obtain ⟨sp, rfl⟩ := shape
        obtain ⟨he, G⟩ := unifyThen _ a b [] θ h
        exact cons θ _ (by rw [apply_node]; exact .eq he) G
      · rename_i a b
        obtain ⟨sp, rfl⟩ := shape
        split at h
        · rename_i hg
          simp only [Bool.and_eq_true] at hg
          split at h
          · simp at h
          · rename_i hs
            refine cons θ _ ?_ (go h)
            rw [apply_node]
            simp only [List.map_cons, List.map_nil, ground_apply θ a hg.1, ground_apply θ b hg.2]
            exact .neq hg.1 hg.2 fun c => hs (same_strip a b c)
        · simp at h
      · rename_i a ex
        obtain ⟨sp, rfl⟩ := shape
        split at h
        · rename_i n hn
          obtain ⟨he, G⟩ := unifyThen _ a (int n) [] θ h
          refine cons θ _ ?_ G
          rw [apply_node]
          simp only [List.map_cons, List.map_nil, ground_apply θ ex (eval_ground ex n hn)]
          rw [ground_apply θ (int n) (by simp [int, ground])] at he
          exact .is hn he
        · simp at h
      · rename_i f a b
        obtain ⟨sp, m, hm, rfl⟩ := shape
        split at h
        · rename_i x y hx hy
          split at h
          · rename_i hf
            refine cons θ _ ?_ (go h)
            rw [apply_node]
            simp only [List.map_cons, List.map_nil, ground_apply θ a (eval_ground a x hx),
              ground_apply θ b (eval_ground b y hy)]
            exact .cmp hm hx hy hf
          · simp at h
        · simp at h
      · rename_i a
        obtain ⟨sp, rfl⟩ := shape
        split at h
        · rename_i hi
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hi
          refine cons θ _ ?_ (go h)
          have ha : a.ground = true := by
            unfold toInt? at hn
            split at hn
            · simp [ground]
            · simp at hn
          rw [apply_node]
          simp only [List.map_cons, List.map_nil, ground_apply θ a ha]
          exact .isInt hn
        · simp at h
      · rename_i a
        obtain ⟨sp, rfl⟩ := shape
        split at h
        · rename_i hi
          refine cons θ _ ?_ (go h)
          have ha : a.ground = true := by
            unfold isAtom at hi
            split at hi
            · simp [ground]
            · simp at hi
          rw [apply_node]
          simp only [List.map_cons, List.map_nil, ground_apply θ a ha]
          exact .isAtom hi
        · simp at h
      · obtain ⟨sp, rfl⟩ := shape
        exact cons θ _ (by rw [apply_node]; exact .cut) (go h)
      · rename_i a
        obtain ⟨sp, rfl⟩ := shape
        split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · exact cons θ _ (by rw [apply_node]; exact .naf) (go h)
      · split at h
        · simp at h
        · have leave : ∀ r : Result, (r.leave (depth + 1)).answers = r.answers := by
            intro r; unfold Result.leave; split <;> rfl
          rw [leave] at h
          refine collect_good limit _ _ (Good P ((barrier, g) :: rest)) P {} (by simp) ?_ θ h
          intro c hc θ hθ
          split at hθ
          · obtain ⟨he, G⟩ := unifyThen _ g _ _ θ hθ
            refine cons θ _ ?_ fun x hx => G x (List.mem_append_right _ hx)
            -- 節の変数の番号をずらしてから `θ` を適用する置き換え
            have key : ∀ t : Term,
                (Subst.apply θ (rename next (inputPos g) t)).strip =
                  (t.sub (fun n => Subst.apply θ (.var (next + n)))).strip := by
              intro t
              rw [strip_apply θ (t := t.sub fun n => .var (next + n)) (strip_rename _ _ t),
                apply_eq_sub, sub_sub]
              simp only [sub]
            have body : ∀ b ∈ c.body,
                Derives P (b.sub fun n => Subst.apply θ (.var (next + n))) :=
              fun b hb => .congr (key b)
                (G (depth + 1, rename next (inputPos g) b)
                  (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)))
            exact .congr ((he.trans (key c.head)).symm) (.clause _ hc body)
          · simp at hθ

end Prolog
