import UDep.Sem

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

/-! ## 宣言的な部分型 -/

inductive SubD (env : Env) : List (Term × Term) → Term → Term → Prop where
  /-- 仮定（再帰する値の型）。 -/
  | hyp : (A, B) ∈ H → SubD env H A B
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
  | hyp hm => intro t ht hinv; exact hinv _ _ hm n t (Nat.le_refl n) ht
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
