import PrologMercury.Sem

/-!
# 単一化の健全性

`ρ` は変数の値。`UTm.unify` が失敗すれば、どんな `ρ` でも 2 つの項の値は等しくない。成功すれば、値を等しくする `ρ` は
できた代入 `s` も満たす。`UTm.same` が真なら、`s` を満たす `ρ` ではいつも値が等しい。
-/
namespace PrologMercury
open Sem

def UTm.val (ρ : Nat → V) : UTm → V
  | .var x => ρ x
  | .fn f as => .mk f (as.map (UTm.val ρ)).toArray
  | .int n => .int n

def Sat (ρ : Nat → V) (s : USub) : Prop := ∀ x t, s[x]? = some t → ρ x = t.val ρ

theorem sat_empty (ρ) : Sat ρ {} := by intro x t h; simp at h

theorem sat_insert {ρ s x t} (h : Sat ρ s) (e : ρ x = t.val ρ) : Sat ρ (s.insert x t) := by
  intro y u hy
  rw [Std.HashMap.getElem?_insert] at hy
  split at hy
  · rename_i hxy; simp at hxy; subst hxy; cases hy; exact e
  · exact h y u hy

theorem val_walk {ρ s} (h : Sat ρ s) : ∀ n t, (UTm.walk s n t).val ρ = t.val ρ
  | 0, t => by simp [UTm.walk]
  | n + 1, .var x => by
    simp only [UTm.walk]
    split
    · rename_i t ht; rw [val_walk h n t, UTm.val, h x t ht]
    · rfl
  | n + 1, .fn .. => by simp [UTm.walk]
  | n + 1, .int _ => by simp [UTm.walk]

theorem size_child {f : Nat} {as : List UTm} {ρ} {a : UTm} (h : a ∈ as) :
    sizeOf (a.val ρ) < sizeOf (UTm.val ρ (.fn f as)) := by
  have : a.val ρ ∈ (as.map (UTm.val ρ)).toArray := by simp; exact ⟨a, h, rfl⟩
  have := Array.sizeOf_lt_of_mem this
  rw [UTm.val]; simp only [V.mk.sizeOf_spec]; omega

theorem occurs_size {ρ s x} (h : Sat ρ s) : ∀ n t, UTm.occurs s x n t = true → sizeOf (ρ x) ≤ sizeOf (t.val ρ)
  | 0, t, o => by simp [UTm.occurs] at o
  | n + 1, t, o => by
    rw [← val_walk h n t]
    simp only [UTm.occurs] at o
    split at o
    · rename_i y e; rw [e]; simp at o; subst o; simp [UTm.val]
    · rename_i f as e; rw [e]
      obtain ⟨a, ha, oa⟩ := List.any_eq_true.1 o
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (occurs_size h n a oa) (size_child ha))
    · simp at o

/-- 変数でない項の中に出てくる変数は、その項と等しくならない。 -/
theorem occurs_ne {ρ s x n} {t : UTm} (h : Sat ρ s) (o : UTm.occurs s x n t = true)
    (nv : ∀ y, t ≠ .var y) : ρ x ≠ t.val ρ := by
  intro e
  match n, t, o with
  | 0, _, o => simp [UTm.occurs] at o
  | n + 1, .var y, _ => exact nv y rfl
  | n + 1, .int _, o => cases n <;> simp [UTm.occurs, UTm.walk] at o
  | n + 1, .fn f as, o =>
    have w : UTm.walk s n (.fn f as) = .fn f as := by cases n <;> simp [UTm.walk]
    simp only [UTm.occurs, w] at o
    obtain ⟨a, ha, oa⟩ := List.any_eq_true.1 o
    have h1 := occurs_size h n a oa
    have h2 := size_child (f := f) (ρ := ρ) ha
    rw [e] at h1; omega

/-- `foldlM` の健全性を、1 歩ずつの健全性から出す。 -/
theorem foldlM_sat {ρ : Nat → V} {α} (f : USub → α → Option USub) (P : α → Prop)
    (hf : ∀ s a, Sat ρ s → P a → ∃ s', f s a = some s' ∧ Sat ρ s') :
    ∀ (xs : List α) s, Sat ρ s → (∀ a ∈ xs, P a) → ∃ s', xs.foldlM f s = some s' ∧ Sat ρ s'
  | [], s, h, _ => ⟨s, by simp, h⟩
  | x :: xs, s, h, hp => by
    obtain ⟨s1, e1, h1⟩ := hf s x h (hp x (by simp))
    obtain ⟨s2, e2, h2⟩ := foldlM_sat f P hf xs s1 h1 (fun a ha => hp a (by simp [ha]))
    exact ⟨s2, by simp [List.foldlM_cons, e1, e2], h2⟩

theorem zip_val {ρ} : ∀ {as bs : List UTm}, as.map (UTm.val ρ) = bs.map (UTm.val ρ) →
    ∀ ab ∈ as.zip bs, ab.1.val ρ = ab.2.val ρ
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: as, b :: bs, h => by
    simp at h
    intro ab m
    simp at m
    rcases m with m | m
    · subst m; exact h.1
    · exact zip_val (by simpa using h.2) ab m

theorem unify_sound {ρ} : ∀ n s a b, Sat ρ s → a.val ρ = b.val ρ →
    ∃ s', UTm.unify n s a b = some s' ∧ Sat ρ s'
  | 0, s, a, b, h, _ => ⟨s, by simp [UTm.unify], h⟩
  | n + 1, s, a, b, h, e => by
    rw [← val_walk h n a, ← val_walk h n b] at e
    simp only [UTm.unify]
    generalize UTm.walk s n a = a at e
    generalize UTm.walk s n b = b at e
    split
    · rename_i x y
      split
      · exact ⟨s, rfl, h⟩
      · exact ⟨_, rfl, sat_insert h (by simpa [UTm.val] using e)⟩
    · rename_i x t nv
      split
      · rename_i o; exact absurd (by simpa [UTm.val] using e) (occurs_ne h o (fun y hy => nv y hy))
      · exact ⟨_, rfl, sat_insert h (by simpa [UTm.val] using e)⟩
    · rename_i t x nv
      split
      · rename_i o; exact absurd (by simpa [UTm.val] using e.symm) (occurs_ne h o (fun y hy => nv y hy))
      · exact ⟨_, rfl, sat_insert h (by simpa [UTm.val] using e.symm)⟩
    · simp [UTm.val] at e; simp [e, h]
    · rename_i f as g bs
      simp only [UTm.val, V.mk.injEq] at e
      have e2 : as.map (UTm.val ρ) = bs.map (UTm.val ρ) := by simpa using e.2
      have l : as.length = bs.length := by simpa using congrArg List.length e2
      simp only [e.1, l, and_self, ite_true]
      exact foldlM_sat _ (fun ab => ab.1.val ρ = ab.2.val ρ) (fun s ab hs he => unify_sound n s _ _ hs he)
        _ s h (zip_val e2)
    · rename_i h1 h2 h3 h4 h5
      cases a <;> cases b <;> simp_all [UTm.val]
      exact h5 _ _ _ _ rfl rfl rfl rfl

theorem unifyAll_sound {ρ s xs} (h : Sat ρ s) (hx : ∀ ab ∈ xs, ab.1.val ρ = ab.2.val ρ) :
    ∃ s', unifyAll s xs = some s' ∧ Sat ρ s' :=
  foldlM_sat _ (fun ab => ab.1.val ρ = ab.2.val ρ) (fun s _ hs he => unify_sound fuel s _ _ hs he) xs s h hx

theorem map_val_eq {ρ} : ∀ {as bs : List UTm}, as.length = bs.length →
    (∀ ab ∈ as.zip bs, ab.1.val ρ = ab.2.val ρ) → as.map (UTm.val ρ) = bs.map (UTm.val ρ)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, l, h => by
    simp only [List.map_cons]
    rw [h (a, b) (by simp), map_val_eq (by simpa using l) (fun ab m => h ab (by simp [m]))]
  | [], _ :: _, l, _ => by simp at l
  | _ :: _, [], l, _ => by simp at l

theorem same_sound {ρ s} (h : Sat ρ s) : ∀ n a b, UTm.same s n a b = true → a.val ρ = b.val ρ
  | 0, a, b, e => by simp [UTm.same] at e
  | n + 1, a, b, e => by
    rw [← val_walk h n a, ← val_walk h n b]
    simp only [UTm.same] at e
    split at e
    · rename_i h1 h2; rw [h1, h2]; simp at e; rw [e]
    · rename_i h1 h2; rw [h1, h2]; simp at e; rw [e]
    · rename_i h1 h2; rw [h1, h2]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at e
      obtain ⟨⟨e1, e2⟩, e3⟩ := e
      rw [UTm.val, UTm.val, e1, map_val_eq e2 (fun ab m => same_sound h n _ _ (e3 ab m))]
    · simp at e

/-! ## 形と式の値 -/

def evalP (σ : Env) : Pat → V
  | .bind r | .test r => σ r
  | .fn f ps => .mk f (ps.map (evalP σ))
  | .int n => .int n

theorem val_ofV (ρ) : (v : V) → (UTm.ofV v).val ρ = v
  | .int n => by simp [UTm.ofV, UTm.val]
  | .mk f as => by
    simp only [UTm.ofV, UTm.val, V.mk.injEq, true_and]
    apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    conv => rhs; rw [← List.map_id as.toList]
    exact List.map_congr_left fun a ha => val_ofV ρ a
termination_by v => sizeOf v
decreasing_by have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); simp only [V.mk.sizeOf_spec]; omega

theorem val_ofPat (ρ k) : (p : Pat) → (UTm.ofPat k p).val ρ = evalP (fun r => ρ (side k r)) p
  | .bind r => by simp [UTm.ofPat, UTm.val, evalP]
  | .test r => by simp [UTm.ofPat, UTm.val, evalP]
  | .int n => by simp [UTm.ofPat, UTm.val, evalP]
  | .fn f ps => by
    simp only [UTm.ofPat, UTm.val, evalP, V.mk.injEq, true_and]
    apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    exact List.map_congr_left fun a ha => val_ofPat ρ k a
termination_by p => sizeOf p
decreasing_by have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); simp only [Pat.fn.sizeOf_spec]; omega

theorem val_ofExp (ρ k) : (e : Exp) → (UTm.ofExp k e).val ρ = evalE (fun r => ρ (side k r)) e
  | .reg r => by simp [UTm.ofExp, UTm.val, evalE]
  | .const v => by simp [UTm.ofExp, evalE, val_ofV]
  | .fn f ps => by
    simp only [UTm.ofExp, UTm.val, evalE, V.mk.injEq, true_and]
    apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    exact List.map_congr_left fun a ha => val_ofExp ρ k a
termination_by e => sizeOf e
decreasing_by have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); simp only [Exp.fn.sizeOf_spec]; omega

end PrologMercury
