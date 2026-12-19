import UDep.Kernel

/-! # 部分型の健全性

宣言的な部分型 `SubD`（閉じた型の上。仮定 `H` は再帰する値の型のため）を定義し、
`SubD env [] A B` なら、`A` に入る項は `B` にも入ることを示す。

仮定は余帰納的に使う（`even <: nat` を調べる途中で `even <: nat` を仮定する）。
これが健全なのは、項は有限で `Mem` は帰納的だから。証明は、`Mem` の導出の高さ（`MemH`）についての強い帰納法。 -/
namespace UDep.Sem
open Prolog (Term)

/-! ## 高さ付きの `Mem` -/

inductive MemH (env : Env) : Nat → Term → Term → Prop where
  | unionL : shape env T = .union A B → MemH env n t A → MemH env (n + 1) t T
  | unionR : shape env T = .union A B → MemH env n t B → MemH env (n + 1) t T
  | inter : shape env T = .inter A B → MemH env n t A → MemH env n t B → MemH env (n + 1) t T
  | top : shape env T = .top → closed t → MemH env (n + 1) t T
  | data : shape env T = .data d us → MemH env n t (unfold d us) → MemH env (n + 1) t T
  | con : shape env T = .con l Ts → ts.length = Ts.length →
      (∀ i (h : i < ts.length) (h' : i < Ts.length), MemH env n ts[i] Ts[i]) →
      MemH env (n + 1) (.node sp l ts) T
  | rule : shape env T = .fam f us → k ∈ env.ktors → symName k.result = some f →
      args.length = k.nimpl + k.args.length → k.implTypes.length = k.nimpl →
      (∀ i (h : i < k.nimpl) (h' : i < args.length), (σ i).strip = args[i].strip) →
      (k.result.sub σ).strip = T.strip →
      (∀ i (h : i < k.args.length) (h' : k.nimpl + i < args.length),
        MemH env n args[k.nimpl + i] (k.args[i].sub σ)) →
      (∀ i (h : i < k.nimpl) (h' : i < args.length) (h'' : i < k.implTypes.length),
        MemH env n args[i] (k.implTypes[i].sub σ)) →
      MemH env (n + 1) (.node sp (.sym k.name) args) T

theorem MemH.succ {env : Env} {n t T} (h : MemH env n t T) : MemH env (n + 1) t T := by
  induction h with
  | unionL hs _ ih => exact .unionL hs ih
  | unionR hs _ ih => exact .unionR hs ih
  | inter hs _ _ ih1 ih2 => exact .inter hs ih1 ih2
  | top hs hc => exact .top hs hc
  | data hs _ ih => exact .data hs ih
  | con hs hlen _ ih => exact .con hs hlen ih
  | rule hs hk hf hlen hil hσ hres _ _ ih1 ih2 => exact .rule hs hk hf hlen hil hσ hres ih1 ih2

theorem MemH.mono {env : Env} {n m t T} (h : MemH env n t T) (hle : n ≤ m) : MemH env m t T := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem MemH.toMem {env : Env} {n t T} (h : MemH env n t T) : Mem env t T := by
  induction h with
  | unionL hs _ ih => exact .unionL hs ih
  | unionR hs _ ih => exact .unionR hs ih
  | inter hs _ _ ih1 ih2 => exact .inter hs ih1 ih2
  | top hs hc => exact .top hs hc
  | data hs _ ih => exact .data hs ih
  | con hs hlen _ ih => exact .con hs hlen ih
  | rule hs hk hf hlen hil hσ hres _ _ ih1 ih2 => exact .rule hs hk hf hlen hil hσ hres ih1 ih2

/-- 有限個の「ある高さで成り立つ」から、共通の高さを取る。 -/
theorem exists_bound {P : Nat → Nat → Prop} (mono : ∀ n m i, n ≤ m → P n i → P m i) :
    ∀ L, (∀ i, i < L → ∃ n, P n i) → ∃ N, ∀ i, i < L → P N i := by
  intro L
  induction L with
  | zero => intro _; exact ⟨0, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ L ih =>
    intro h
    obtain ⟨N, hN⟩ := ih fun i hi => h i (by omega)
    obtain ⟨M, hM⟩ := h L (by omega)
    refine ⟨max N M, fun i hi => ?_⟩
    by_cases hiL : i < L
    · exact mono _ _ _ (Nat.le_max_left _ _) (hN i hiL)
    · have : i = L := by omega
      subst this
      exact mono _ _ _ (Nat.le_max_right _ _) hM

theorem Mem.toH {env : Env} {t T} (h : Mem env t T) : ∃ n, MemH env n t T := by
  induction h with
  | unionL hs _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .unionL hs h⟩
  | unionR hs _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .unionR hs h⟩
  | inter hs _ _ ih1 ih2 =>
    obtain ⟨n, h1⟩ := ih1; obtain ⟨m, h2⟩ := ih2
    exact ⟨_, .inter hs (h1.mono (Nat.le_max_left n m)) (h2.mono (Nat.le_max_right n m))⟩
  | top hs hc => exact ⟨1, .top hs hc⟩
  | data hs _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .data hs h⟩
  | @con T l Ts ts sp hs hlen _ ih =>
    obtain ⟨N, hN⟩ := exists_bound
      (P := fun n i => ∀ (h : i < ts.length) (h' : i < Ts.length), MemH env n ts[i] Ts[i])
      (fun n m i hle hp h h' => (hp h h').mono hle) ts.length
      (fun i hi => by
        obtain ⟨n, hn⟩ := ih i hi (hlen ▸ hi)
        exact ⟨n, fun h h' => hn⟩)
    exact ⟨_, .con hs hlen fun i h h' => hN i h h h'⟩
  | @rule T f us k σ args sp hs hk hf hlen hil hσ hres _ _ ih1 ih2 =>
    obtain ⟨N1, h1⟩ := exists_bound
      (P := fun n i => ∀ (h : i < k.args.length) (h' : k.nimpl + i < args.length),
        MemH env n args[k.nimpl + i] (k.args[i].sub σ))
      (fun n m i hle hp h h' => (hp h h').mono hle) k.args.length
      (fun i hi => by
        obtain ⟨n, hn⟩ := ih1 i hi (by omega)
        exact ⟨n, fun h h' => hn⟩)
    obtain ⟨N2, h2⟩ := exists_bound
      (P := fun n i => ∀ (h : i < k.nimpl) (h' : i < args.length) (h'' : i < k.implTypes.length),
        MemH env n args[i] (k.implTypes[i].sub σ))
      (fun n m i hle hp h h' h'' => (hp h h' h'').mono hle) k.nimpl
      (fun i hi => by
        by_cases ha : i < args.length
        · by_cases hb : i < k.implTypes.length
          · obtain ⟨n, hn⟩ := ih2 i hi ha hb
            exact ⟨n, fun h h' h'' => hn⟩
          · exact ⟨0, fun _ _ h'' => absurd h'' hb⟩
        · exact ⟨0, fun _ h' _ => absurd h' ha⟩)
    exact ⟨_, .rule hs hk hf hlen hil hσ hres
      (fun i h h' => (h1 i h h h').mono (Nat.le_max_left N1 N2))
      (fun i h h' h'' => (h2 i h h h' h'').mono (Nat.le_max_right N1 N2))⟩

/-! ## 型の位置を無視する -/

theorem map_strip_getElem {as bs : List Term} (h : as.map Term.strip = bs.map Term.strip) :
    as.length = bs.length ∧ ∀ i (h1 : i < as.length) (h2 : i < bs.length), as[i].strip = bs[i].strip := by
  have hl : as.length = bs.length := by simpa using congrArg List.length h
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have := congrArg (·[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

def _root_.UDep.Shape.smap (f : Term → Term) : Shape → Shape
  | .union a b => .union (f a) (f b)
  | .inter a b => .inter (f a) (f b)
  | .top => .top
  | .bot => .bot
  | .data d as => .data d (as.map f)
  | .fam n as => .fam n (as.map f)
  | .con l as => .con l (as.map f)
  | .var x => .var x

theorem shape_map (env : Env) (f : Term → Term) (sp sp' : Option Mixfix.Span) (l : Mixfix.Label)
    (as : List Term) : shape env (.node sp l (as.map f)) = (shape env (.node sp' l as)).smap f := by
  rcases l with n | s | s
  · have gen : ∀ sp (xs : List Term), (n ≠ "top" ∨ xs ≠ []) → (n ≠ "bot" ∨ xs ≠ []) →
        shape env (.node sp (.sym n) xs) =
          match env.datas.find? (·.name == n) with
          | some d => if d.params == xs.length then .data d xs else .con (.sym n) xs
          | none => if env.fams.any (·.name == n) then .fam n xs else .con (.sym n) xs := by
      intro sp xs h1 h2
      unfold shape
      split
      all_goals (try simp_all)
      all_goals (rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := heq; try simp)
      all_goals (cases hf : List.find? (fun x => x.name == n) env.datas <;> simp only [hf] <;>
        (try split) <;> (try split) <;> simp_all)
    by_cases ht : n = "top" ∧ as = []
    · obtain ⟨rfl, rfl⟩ := ht; simp [shape, Shape.smap]
    by_cases hb : n = "bot" ∧ as = []
    · obtain ⟨rfl, rfl⟩ := hb; simp [shape, Shape.smap]
    have ht' : n ≠ "top" ∨ as ≠ [] := by
      by_cases h : n = "top" <;> simp_all
    have hb' : n ≠ "bot" ∨ as ≠ [] := by
      by_cases h : n = "bot" <;> simp_all
    rw [gen sp _ (by simpa using ht') (by simpa using hb'), gen sp' _ ht' hb']
    split <;> (try split) <;> simp_all [Shape.smap]
  · by_cases h1 : s = "_|_"
    · subst h1
      rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, Shape.smap]
    · by_cases h2 : s = "_&_"
      · subst h2
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, Shape.smap]
      · have key : ∀ sp xs, shape env (.node sp (.mix s) xs) = .con (.mix s) xs := by
          intro sp xs
          rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, h1, h2]
        rw [key, key]; rfl
  · simp [shape, Shape.smap]

theorem shape_strip (env : Env) : (T : Term) →
    shape env T.strip = (shape env T).smap Term.strip
  | .var x => by simp [Term.strip, shape, Shape.smap]
  | .node sp l as => by simp only [Term.strip]; exact shape_map env _ _ _ _ _

theorem strip_strip : (t : Term) → t.strip.strip = t.strip
  | .var _ => by simp [Term.strip]
  | .node sp l as => by
    simp only [Term.strip, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact strip_strip a

theorem shape_strip_eq {env : Env} {T T' : Term} (h : T.strip = T'.strip) :
    (shape env T').smap Term.strip = (shape env T).smap Term.strip := by
  rw [← shape_strip, ← shape_strip, h]

theorem sub_strip_congr {σ σ' : Nat → Term} :
    (t : Term) → (∀ v ∈ t.vars, (σ v).strip = (σ' v).strip) → (t.sub σ).strip = (t.sub σ').strip
  | .var x, h => by simpa [Term.sub, Term.vars] using h
  | .node sp l as, h => by
    simp only [Term.sub, Term.strip, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact sub_strip_congr a fun v hv => h v (by
      simp only [Term.vars, List.mem_flatMap]; exact ⟨⟨a, ha⟩, by simp, hv⟩)

theorem unfold_strip {d : DataDef} {us us' : List Term} (h : us.map Term.strip = us'.map Term.strip) :
    (unfold d us).strip = (unfold d us').strip := by
  obtain ⟨hl, hi⟩ := map_strip_getElem h
  apply sub_strip_congr
  intro v _
  by_cases hv : v < us.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
      List.getElem?_eq_getElem (hl ▸ hv : v < us'.length), hi v hv (hl ▸ hv)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv),
      List.getElem?_eq_none (hl ▸ Nat.le_of_not_lt hv : us'.length ≤ v)]

theorem MemH.of_stripT {env : Env} {n : Nat} {t T : Term} (h : MemH env n t T) :
    ∀ {T' : Term}, T.strip = T'.strip → MemH env n t T' := by
  induction h with
  | unionL hs _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .unionL h' (ih this.1.symm)
  | unionR hs _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .unionR h' (ih this.2.symm)
  | inter hs _ _ ih1 ih2 =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .inter h' (ih1 this.1.symm) (ih2 this.2.symm)
  | top hs hc =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .top h' hc
  | data hs _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    obtain ⟨rfl, hus⟩ := this
    exact .data h' (ih (unfold_strip hus.symm))
  | con hs hlen _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    obtain ⟨rfl, hTs⟩ := this
    obtain ⟨hl, hi⟩ := map_strip_getElem hTs.symm
    exact .con h' (by omega) fun i h1 h2 => ih i h1 (by omega) (hi i (by omega) h2)
  | rule hs hk hf hlen hil hσ hres h1 h2 _ _ =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    obtain ⟨rfl, -⟩ := this
    exact .rule h' hk hf hlen hil hσ (hres.trans e) h1 h2

theorem Mem.of_stripT {env : Env} {t T T' : Term} (h : Mem env t T) (e : T.strip = T'.strip) :
    Mem env t T' := by
  obtain ⟨n, hn⟩ := h.toH
  exact (hn.of_stripT e).toMem


/-! ## 宣言的な部分型 -/

inductive SubD (env : Env) : List (Term × Term) → Term → Term → Prop where
  /-- 仮定（再帰する値の型）。 -/
  | hyp : (a, b) ∈ H → a.strip = A.strip → b.strip = B.strip → SubD env H A B
  /-- 同じ型（位置は無視）。 -/
  | refl : A.strip = B.strip → SubD env H A B
  | bot : shape env A = .bot → SubD env H A B
  | top : shape env B = .top → SubD env H A B
  | unionL : shape env A = .union a1 a2 → SubD env H a1 B → SubD env H a2 B → SubD env H A B
  | unionR1 : shape env B = .union b1 b2 → SubD env H A b1 → SubD env H A B
  | unionR2 : shape env B = .union b1 b2 → SubD env H A b2 → SubD env H A B
  | interL1 : shape env A = .inter a1 a2 → SubD env H a1 B → SubD env H A B
  | interL2 : shape env A = .inter a1 a2 → SubD env H a2 B → SubD env H A B
  | interR : shape env B = .inter b1 b2 → SubD env H A b1 → SubD env H A b2 → SubD env H A B
  /-- 左の値の型を開く。開く前の組を仮定に足す。 -/
  | dataL : shape env A = .data d us → SubD env ((A, B) :: H) (unfold d us) B → SubD env H A B
  | dataR : shape env A = .con l as → shape env B = .data d us → SubD env H A (unfold d us) →
      SubD env H A B
  | con : shape env A = .con l as → shape env B = .con l bs → as.length = bs.length →
      (∀ i (h : i < as.length) (h' : i < bs.length), SubD env H as[i] bs[i]) → SubD env H A B
  /-- 同じ判断（索引も同じ）。 -/
  | fam : shape env A = .fam f us → shape env B = .fam f vs → A.strip = B.strip → SubD env H A B

/-- 仮定が、高さ `n` 以下の導出について正しい。 -/
def Inv (env : Env) (H : List (Term × Term)) (n : Nat) : Prop :=
  ∀ a b, (a, b) ∈ H → ∀ m t, m ≤ n → MemH env m t a → Mem env t b

theorem MemH.closed {env : Env} {n t T} (h : MemH env n t T) : closed t := by
  induction h with
  | unionL _ _ ih | unionR _ _ ih | inter _ _ _ ih _ | data _ _ ih => exact ih
  | top _ hc => exact hc
  | @con T l Ts ts n sp hs hlen _ ih =>
    simp only [UDep.Sem.closed, Term.ground] at *
    rw [List.all_eq_true]
    intro ⟨a, ha⟩ _
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ih i hi (hlen ▸ hi)
  | @rule T f us k σ args n sp hs hk hf hlen hil hσ hres _ _ ih1 ih2 =>
    simp only [UDep.Sem.closed, Term.ground] at *
    rw [List.all_eq_true]
    intro ⟨a, ha⟩ _
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    by_cases hlt : i < k.nimpl
    · exact ih2 i hlt hi (by omega)
    · have := ih1 (i - k.nimpl) (by omega) (by omega)
      simp only [show k.nimpl + (i - k.nimpl) = i by omega] at this
      exact this

theorem subD_sound_h (env : Env) : ∀ n, ∀ H A B, SubD env H A B → ∀ t,
    MemH env n t A → Inv env H n → Mem env t B := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n outer H A B d
  induction d with
  | hyp hm ha hb =>
    intro t ht hinv
    exact (hinv _ _ hm n t (Nat.le_refl n) (ht.of_stripT ha.symm)).of_stripT hb
  | refl e => intro t ht _; exact (ht.of_stripT e).toMem
  | bot hs =>
    intro t ht _
    cases ht <;> simp_all
  | top hs => intro t ht _; exact .top hs ht.closed
  | unionL hs d1 d2 _ _ =>
    intro t ht hinv
    cases ht with
    | unionL hs' h =>
      rw [hs] at hs'; cases hs'
      exact outer _ (by omega) _ _ _ d1 t h (fun a b hm m t' hle => hinv a b hm m t' (by omega))
    | unionR hs' h =>
      rw [hs] at hs'; cases hs'
      exact outer _ (by omega) _ _ _ d2 t h (fun a b hm m t' hle => hinv a b hm m t' (by omega))
    | _ => simp_all
  | unionR1 hs _ ih => intro t ht hinv; exact .unionL hs (ih t ht hinv)
  | unionR2 hs _ ih => intro t ht hinv; exact .unionR hs (ih t ht hinv)
  | interL1 hs d1 _ =>
    intro t ht hinv
    cases ht with
    | inter hs' h1 _ =>
      rw [hs] at hs'; cases hs'
      exact outer _ (by omega) _ _ _ d1 t h1 (fun a b hm m t' hle => hinv a b hm m t' (by omega))
    | _ => simp_all
  | interL2 hs d2 _ =>
    intro t ht hinv
    cases ht with
    | inter hs' _ h2 =>
      rw [hs] at hs'; cases hs'
      exact outer _ (by omega) _ _ _ d2 t h2 (fun a b hm m t' hle => hinv a b hm m t' (by omega))
    | _ => simp_all
  | interR hs _ _ ih1 ih2 => intro t ht hinv; exact .inter hs (ih1 t ht hinv) (ih2 t ht hinv)
  | dataL hs d' _ =>
    intro t ht hinv
    cases ht with
    | data hs' h =>
      rw [hs] at hs'; cases hs'
      refine outer _ (by omega) _ _ _ d' t h ?_
      intro a b hm m t' hle hm'
      rcases List.mem_cons.mp hm with heq | hm
      · cases heq
        exact outer m (by omega) _ _ _ (.dataL hs d') t'
          hm' (fun a b hm m' t'' hle' => hinv a b hm m' t'' (by omega))
      · exact hinv a b hm m t' (by omega) hm'
    | _ => simp_all
  | dataR _ hs _ ih => intro t ht hinv; exact .data hs (ih t ht hinv)
  | con hsA hsB hlen ds _ =>
    intro t ht hinv
    cases ht with
    | con hs' hlen' hts =>
      rw [hsA] at hs'; cases hs'
      refine .con hsB (by omega) fun i h h' => ?_
      exact outer _ (by omega) _ _ _ (ds i (by omega) h') _ (hts i h (by omega))
        (fun a b hm m t' hle => hinv a b hm m t' (by omega))
    | _ => simp_all
  | fam hsA hsB hstrip =>
    intro t ht _
    cases ht with
    | rule hs' hk hf hlen hil hσ hres hargs himpl =>
      rw [hsA] at hs'; cases hs'
      exact .rule hsB hk hf hlen hil hσ (hres.trans hstrip)
        (fun i h h' => (hargs i h h').toMem) (fun i h h' h'' => (himpl i h h' h'').toMem)
    | _ => simp_all

/-- **部分型の健全性**: `A <: B` が導けて、`t` が `A` に入るなら、`t` は `B` にも入る。 -/
theorem subD_sound (env : Env) {A B t} (d : SubD env [] A B) (ht : Mem env t A) : Mem env t B := by
  obtain ⟨n, hn⟩ := ht.toH
  exact subD_sound_h env n [] A B d t hn (fun _ _ hm => by simp at hm)

end UDep.Sem
