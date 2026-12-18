import MixfixTransform
import SchemaProofs.Sound

/-!
# 型の保存

型の検査（`wellTyped`）を通った変換の出力は、必ず出力のスキーマに当てはまる。
入力がどんな木でも成り立つので、出力を実行のたびに調べなくてよい。
-/
namespace Mixfix.Schema

/-- 値と型が、同じ順に対応している。 -/
inductive EnvOk (g : Grammar) : Env → Ctx → Prop where
  | nil : EnvOk g [] []
  | cons {x u M env Γ} : Matches g (leaf M) u → EnvOk g env Γ → EnvOk g ((x, u) :: env) ((x, M) :: Γ)

theorem EnvOk.append {g e Γ e' Γ'} (h : EnvOk g e Γ) (h' : EnvOk g e' Γ') :
    EnvOk g (e ++ e') (Γ ++ Γ') := by
  induction h with
  | nil => exact h'
  | cons m _ ih => exact .cons m ih

theorem EnvOk.lookup {g e Γ} (h : EnvOk g e Γ) (x M : String) (hx : Γ.lookup x = some M) :
    ∃ u, e.lookup x = some u ∧ Matches g (leaf M) u := by
  induction h with
  | nil => simp at hx
  | @cons y u N env Γ m _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    cases hxy : x == y
    · simp [hxy] at hx ⊢; exact ih hx
    · simp [hxy] at hx ⊢; subst hx; exact m

theorem sub_sound (g : Grammar) (M : String) (u : Pat) (hu : Matches g (leaf M) u) :
    ∀ fuel p, sub g M fuel p = true → Matches g p u := by
  intro fuel
  induction fuel with
  | zero => intro p h; simp [sub] at h
  | succ fuel ih =>
    intro p h
    unfold sub at h
    split at h
    · contradiction
    · rename_i f _ n e
      injection e with e
      subst e
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · subst h; exact hu
      · split at h
        · rename_i as hn
          simp only [List.any_eq_true] at h
          obtain ⟨a, ha, hs⟩ := h
          exact .defined hn ha (ih _ hs)
        · simp at h
    · simp at h

theorem subst_node (env : Env) (l : Label) (cs : List Pat) (h : ¬ ∃ x, l = .sym x ∧ cs = []) :
    subst env (.node () l cs) = .node () l (cs.map (subst env)) := by
  unfold subst
  split
  · rename_i e
    injection e with _ e1 e2
    exact absurd ⟨_, e1, e2⟩ h
  · rename_i e
    injection e with _ e1 e2
    subst e1; subst e2
    simp

theorem mem_of_lookup {β} (k : String) (v : β) :
    ∀ l : List (String × β), l.lookup k = some v → (k, v) ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨k', v'⟩ := a
    intro h
    simp only [List.lookup_cons] at h
    cases hk : k == k'
    · rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hk] at h; rw [beq_iff_eq] at hk
      injection h with h; subst h; subst hk; exact List.mem_cons_self ..

theorem typed_both (g : Grammar) (Γ : Ctx) (env : Env) (ok : EnvOk g env Γ)
    (nobody : ∀ x, Γ.lookup x = none → env.lookup x = none) : ∀ fuel,
    (∀ p tm, typed g Γ fuel p tm = true → Matches g p (subst env tm)) ∧
    (∀ ps ts, typedList g Γ fuel ps ts = true → MatchesList g ps (ts.map (subst env))) := by
  intro fuel
  induction fuel with
  | zero => constructor <;> intros <;> simp_all [typed, typedList]
  | succ fuel ih =>
    obtain ⟨ihc, ihl⟩ := ih
    constructor
    · intro ⟨_, l, ps⟩ ⟨_, l', ts⟩ h
      unfold typed at h
      split at h
      · -- 型紙が変数
        rename_i M hv
        split at hv
        · rename_i x
          obtain ⟨u, hu, m⟩ := ok.lookup x M hv
          have : subst env (.node () (.sym x) []) = u := by simp [subst, hu]
          rw [this]
          exact sub_sound g M u m _ _ h
        · simp at hv
      · rename_i hv
        simp only at h
        split at h
        · -- 形が名前だけ
          rename_i n
          split at h
          · rename_i as hn
            simp only [List.any_eq_true] at h
            obtain ⟨a, ha, hc⟩ := h
            exact .defined hn ha (ihc _ _ hc)
          · rename_i hn
            split at h
            · rename_i s
              have hs : subst env (.node () (.sym s) []) = .node () (.sym s) [] := by
                simp [subst, nobody s hv]
              rw [hs]
              split at h
              · rename_i e; subst e; exact .int hn h
              · split at h
                · rename_i e; subst e; exact .ident hn h
                · rename_i hd
                  simp at h; subst h
                  exact .same (fun _ m e => by cases e; exact ⟨hn, by assumption, hd⟩) .nil
            · simp at h
        · -- 同じ見出し
          rename_i hshape
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨e, hc⟩ := h
          subst e
          by_cases hleaf : ∃ x, l = .sym x ∧ ts = []
          · obtain ⟨x, e1, e2⟩ := hleaf
            subst e1; subst e2
            have hx : Γ.lookup x = none := hv
            have hs : subst env (.node () (.sym x) []) = .node () (.sym x) [] := by
              simp [subst, nobody x hx]
            rw [hs]
            exact .same (fun hp m e => absurd hp (hshape m e)) (by simpa using ihl _ _ hc)
          · rw [subst_node env l ts hleaf]
            exact .same (fun hp m e => absurd hp (hshape m e)) (ihl _ _ hc)
    · intro ps ts h
      cases ps with
      | nil =>
        simp [typedList] at h
        subst h; exact .nil
      | cons p ps =>
        unfold typedList at h
        split at h
        · -- 最後の `many[q]`
          rename_i q hm
          simp only [List.all_eq_true] at h
          rw [asMany_eq hm]
          exact .many fun u hu => by
            obtain ⟨t, ht, e⟩ := List.mem_map.1 hu
            subst e; exact ihc _ _ (h t ht)
        · rename_i ps _ _ hm
          cases ts with
          | nil => simp at h
          | cons t ts =>
            simp only [Bool.and_eq_true] at h
            have hn : ps = [] → asMany p = none := fun e => by
              cases hq : asMany p with
              | none => rfl
              | some q => exact absurd hq (hm q e)
            exact .cons hn (ihc _ _ h.1) (ihl _ _ h.2)

theorem EnvOk.none {g e Γ} (h : EnvOk g e Γ) (x : String) (hx : Γ.lookup x = .none) :
    e.lookup x = .none := by
  induction h with
  | nil => rfl
  | @cons y u N env Γ _ _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    cases hxy : x == y
    · simp [hxy] at hx ⊢; simpa using ih (by simpa using hx)
    · simp [hxy] at hx

/-- 型の検査を通った変換の出力は、宣言した型に当てはまる。

`Run` と `MatchPat` と `MatchList` は互いに参照するので、帰納法の原理 `Run.rec` に
3 つの性質（`motive_1` から `motive_3`）を渡して、規則ごとに示す。 -/
theorem preserve (g : Grammar) (tr : Trans) (wt : wellTyped g tr = true)
    {T t u} (h : Run tr T t u) : ∀ N, outOf tr T = some N → Matches g (leaf N) u := by
  have hw := wt
  simp only [wellTyped, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hw
  refine Run.rec
    (motive_1 := fun T _ u _ => ∀ N, outOf tr T = some N → Matches g (leaf N) u)
    (motive_2 := fun p _ env _ => ∀ fuel Γ, ctxOf tr fuel p = some Γ → EnvOk g env Γ)
    (motive_3 := fun ps _ env _ => ∀ fuel Γ,
      ps.foldr (init := some []) (fun c acc => do
        let a ← ctxOf tr fuel c
        let b ← acc
        return a ++ b) = some Γ → EnvOk g env Γ)
    ?rule ?int ?ident ?var ?node ?nil ?cons h
  case rule =>
    intro T N' rs r t env hT hr _ ih N hN
    have e : N' = N := by simpa [outOf, hT] using hN
    subst e
    have hv := mem_of_lookup T _ tr hT
    have hrules := hw.2 _ hv
    simp only [hT, List.all_eq_true] at hrules
    have hok := hrules r hr
    unfold ruleOk at hok
    split at hok
    · rename_i Γ hΓ
      have ok := ih _ _ hΓ
      exact (typed_both g Γ env ok (fun x => ok.none x) _).1 _ _ hok
    · simp at hok
  case int =>
    intro s hn hs N hN
    simp [outOf, hn, builtin] at hN; subst hN
    exact .int hw.1.1 hs
  case ident =>
    intro s hn hs N hN
    simp [outOf, hn, builtin] at hN; subst hN
    exact .ident hw.1.2 hs
  case var =>
    intro p x T t u hv _ ih fuel Γ hΓ
    cases fuel with
    | zero => simp [ctxOf] at hΓ
    | succ fuel =>
      simp only [ctxOf, hv, Option.map_eq_some_iff] at hΓ
      obtain ⟨M, hM, e⟩ := hΓ
      subst e
      exact .cons (ih _ hM) .nil
  case node =>
    intro l ps ts env hv _ ih fuel Γ hΓ
    cases fuel with
    | zero => simp [ctxOf] at hΓ
    | succ fuel =>
      simp only [ctxOf, hv] at hΓ
      exact ih fuel Γ hΓ
  case nil =>
    intro fuel Γ hΓ
    simp at hΓ; subst hΓ; exact .nil
  case cons =>
    intro p ps t ts e es _ _ ihp ihl fuel Γ hΓ
    simp only [List.foldr_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hΓ
    obtain ⟨a, ha, b, hb, eq⟩ := hΓ
    subst eq
    exact (ihp fuel a ha).append (ihl fuel b (by simpa using hb))

/-! ## 実行との関係 -/

theorem run_both (tr : Trans) : ∀ fuel,
    (∀ T t u, run tr fuel T t = some u → Run tr T t u) ∧
    (∀ p t env, matchPat tr fuel p t = some env → MatchPat tr p t env) ∧
    (∀ ps ts env, matchList tr fuel ps ts = some env → MatchList tr ps ts env) := by
  intro fuel
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [run, matchPat, matchList]
  | succ fuel ih =>
    obtain ⟨ihr, ihp, ihl⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro T ⟨_, l, cs⟩ u h
      simp only [run] at h
      split at h
      · rename_i N rs hT
        obtain ⟨r, hr, hm⟩ := List.exists_of_findSome?_eq_some h
        rw [Option.map_eq_some_iff] at hm
        obtain ⟨env, he, e⟩ := hm
        subst e
        exact .rule hT hr (ihp _ _ _ he)
      · rename_i hT
        split at h
        · split at h
          · rename_i s hc
            injection h with h; subst h
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨e, hs⟩ | ⟨e, hs⟩
            · subst e; exact .int hT hs
            · subst e; exact .ident hT hs
          · simp at h
        · simp at h
    · intro p ⟨_, l', ts⟩ env h
      simp only [matchPat] at h
      split at h
      · rename_i x T hv
        rw [Option.map_eq_some_iff] at h
        obtain ⟨u, hu, e⟩ := h
        subst e
        exact .var hv (ihr _ _ _ hu)
      · rename_i hv
        obtain ⟨_, l, ps⟩ := p
        simp only at h
        split at h
        · rename_i e; subst e; exact .node hv (ihl _ _ _ h)
        · simp at h
    · intro ps ts env h
      cases ps with
      | nil =>
        cases ts with
        | nil => simp [matchList] at h; subst h; exact .nil
        | cons t ts => simp [matchList] at h
      | cons p ps =>
        cases ts with
        | nil => simp [matchList] at h
        | cons t ts =>
          simp only [matchList, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨e, he, es, hes, eq⟩ := h
          subst eq
          exact .cons (ihp _ _ _ he) (ihl _ _ _ hes)

/-- 型の検査を通った変換を実行して得た出力は、宣言した型に当てはまる。 -/
theorem transform_preserves (g : Grammar) (tr : Trans) (wt : wellTyped g tr = true)
    (T N : String) (t u : Pat) (hN : outOf tr T = some N) (h : transform tr T t = some u) :
    Matches g (leaf N) u :=
  preserve g tr wt ((run_both tr _).1 _ _ _ h) N hN

end Mixfix.Schema
