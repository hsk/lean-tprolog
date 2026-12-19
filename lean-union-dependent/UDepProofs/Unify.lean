import UDepProofs.Clause

/-!
# 単一化（宣言的な規則）

網羅性の場合分けで、判断の型の索引を合わせるのに使う。等式の列 `eqs` を、
消す・分解する・入れ替える・変数を消去する、の規則で解く（Martelli–Montanari の形）。

- `mgu_factor`: 等式を満たす値 `θ` は、解いた結果 `s` を通る（`s` で写してから `θ` で閉じても同じ）
- `clash_sound`: 衝突する等式を満たす値はない

検査器の単一化（`unifySt`）がこの規則に従うことは、まだ示していない。
等しさは位置を無視して比べる。
-/
namespace UDep.Sem
open Prolog (Term)

/-- 変数 `x` だけを `t` にする。 -/
def sing (x : Nat) (t : Term) : Nat → Term := fun v => if v = x then t else .var v

def Unifies (θ : Nat → Term) (eqs : List (Term × Term)) : Prop :=
  ∀ e ∈ eqs, (e.1.sub θ).strip = (e.2.sub θ).strip

def mapEqs (s : Nat → Term) (eqs : List (Term × Term)) : List (Term × Term) :=
  eqs.map fun e => (e.1.sub s, e.2.sub s)

inductive MGU : List (Term × Term) → (Nat → Term) → Prop where
  | nil : MGU [] .var
  | delete : a.strip = b.strip → MGU eqs s → MGU ((a, b) :: eqs) s
  | decompose : as.length = bs.length → MGU (as.zip bs ++ eqs) s →
      MGU ((.node sp l as, .node sp' l bs) :: eqs) s
  | swap : MGU ((b, a) :: eqs) s → MGU ((a, b) :: eqs) s
  | elim {x : Nat} {t : Term} {eqs : List (Term × Term)} {s : Nat → Term} :
      MGU (mapEqs (sing x t) eqs) s → MGU ((.var x, t) :: eqs) (fun v => (sing x t v).sub s)

inductive Clash : List (Term × Term) → Prop where
  | label : (l ≠ l' ∨ as.length ≠ bs.length) → Clash ((.node sp l as, .node sp' l' bs) :: eqs)
  | decompose : as.length = bs.length → Clash (as.zip bs ++ eqs) →
      Clash ((.node sp l as, .node sp' l bs) :: eqs)
  | swap : Clash ((b, a) :: eqs) → Clash ((a, b) :: eqs)
  | elim : Clash (mapEqs (sing x t) eqs) → Clash ((.var x, t) :: eqs)
  | skip : Clash eqs → Clash (e :: eqs)

theorem unifies_decompose {θ : Nat → Term} {sp sp' : Option Mixfix.Span} {l : Mixfix.Label}
    {as bs : List Term} (h : ((Term.node sp l as).sub θ).strip = ((Term.node sp' l bs).sub θ).strip) :
    Unifies θ (as.zip bs) := by
  simp only [Term.sub, Term.strip, Term.node.injEq, List.map_map, true_and] at h
  obtain ⟨hl, hi⟩ := map_strip_getElem (as := as.map (·.sub θ)) (bs := bs.map (·.sub θ))
    (by simpa [List.map_map] using h)
  intro e he
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem he
  simp only [List.length_zip, List.length_map] at hi' hl
  simp only [List.getElem_zip]
  have := hi i (by simp; omega) (by simp; omega)
  simpa using this

/-- 変数を消去しても、`θ` は解のまま（`θ x` が `t` を閉じたものと同じなら）。 -/
theorem sing_sub_strip {θ : Nat → Term} {x : Nat} {t : Term} (hx : (θ x).strip = (t.sub θ).strip)
    (v : Nat) : ((sing x t v).sub θ).strip = (θ v).strip := by
  simp only [sing]
  split
  · subst v; exact hx.symm
  · simp [Term.sub]

theorem unifies_map {θ : Nat → Term} {x : Nat} {t : Term} (hx : (θ x).strip = (t.sub θ).strip)
    {eqs : List (Term × Term)} (h : Unifies θ eqs) : Unifies θ (mapEqs (sing x t) eqs) := by
  intro e he
  simp only [mapEqs, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  simp only [sub_sub]
  rw [sub_strip_congr e'.1 (fun v _ => sing_sub_strip hx v),
    sub_strip_congr e'.2 (fun v _ => sing_sub_strip hx v)]
  exact h e' he'

/-- 解は、単一化の結果を通る。 -/
theorem mgu_factor {eqs : List (Term × Term)} {s : Nat → Term} (d : MGU eqs s) :
    ∀ θ, Unifies θ eqs → ∀ v, ((s v).sub θ).strip = (θ v).strip := by
  induction d with
  | nil => intro θ _ v; simp [Term.sub]
  | delete _ _ ih => intro θ h v; exact ih θ (fun e he => h e (.tail _ he)) v
  | decompose hl _ ih =>
    intro θ h v
    refine ih θ (fun e he => ?_) v
    rcases List.mem_append.1 he with he | he
    · exact unifies_decompose (h _ (.head _)) e he
    · exact h e (.tail _ he)
  | swap _ ih =>
    intro θ h v
    refine ih θ (fun e he => ?_) v
    rcases List.mem_cons.1 he with rfl | he
    · exact (h _ (.head _)).symm
    · exact h e (.tail _ he)
  | @elim x t eqs s _ ih =>
    intro θ h v
    have hx : (θ x).strip = (t.sub θ).strip := by simpa [Term.sub] using h _ (.head _)
    have ih' := ih θ (unifies_map hx fun e he => h e (.tail _ he))
    rw [sub_sub, sub_strip_congr _ (fun w _ => ih' w)]
    exact sing_sub_strip hx v

theorem clash_sound {eqs : List (Term × Term)} (d : Clash eqs) : ∀ θ, ¬ Unifies θ eqs := by
  induction d with
  | label hne =>
    intro θ h
    have := h _ (.head _)
    simp only [Term.sub, Term.strip, Term.node.injEq] at this
    obtain ⟨-, rfl, hm⟩ := this
    rcases hne with hne | hne
    · exact hne rfl
    · exact hne (by simpa using congrArg List.length hm)
  | decompose hl _ ih =>
    intro θ h
    refine ih θ fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact unifies_decompose (h _ (.head _)) e he
    · exact h e (.tail _ he)
  | swap _ ih =>
    intro θ h
    refine ih θ fun e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact (h _ (.head _)).symm
    · exact h e (.tail _ he)
  | elim _ ih =>
    intro θ h
    have hx := h _ (.head _)
    simp only [Term.sub] at hx
    exact ih θ (unifies_map hx fun e he => h e (.tail _ he))
  | skip _ ih => intro θ h; exact ih θ fun e he => h e (.tail _ he)

/-! ## 決まる変数 -/

theorem Det.var_of_mem {D : List Nat} {v : Nat} (hv : v ∈ D) : Det D (.var v) :=
  fun θ1 θ2 hag => by simp [Term.sub, hag v hv]

theorem Det.mem {D : List Nat} {x : Nat} (h : Det D (.var x)) : x ∈ D := by
  refine Classical.byContradiction fun hx => ?_
  have := h (fun _ => top) (fun v => if v = x then .var x else top) (fun v hv => by
    have : v ≠ x := fun e => hx (e ▸ hv)
    simp [this])
  simp [Term.sub, top] at this

theorem Det.args {D : List Nat} {sp : Option Mixfix.Span} {l : Mixfix.Label} {as : List Term}
    (h : Det D (.node sp l as)) : ∀ a ∈ as, Det D a := by
  intro a ha θ1 θ2 hag
  have := h θ1 θ2 hag
  simp only [Term.sub, Term.node.injEq, true_and] at this
  exact (List.map_inj_left.1 this) a ha

theorem Det.sub {D : List Nat} {t : Term} {s : Nat → Term} (ht : Det D t)
    (hs : ∀ v ∈ D, Det D (s v)) : Det D (t.sub s) := by
  intro θ1 θ2 hag
  rw [sub_sub, sub_sub]
  exact ht _ _ fun v hv => hs v hv θ1 θ2 hag

theorem Det.sing {D : List Nat} {x : Nat} {t : Term} (ht : Det D t) :
    ∀ v ∈ D, Det D (sing x t v) := by
  intro v hv
  simp only [UDep.Sem.sing]
  split
  · exact ht
  · exact Det.var_of_mem hv

/-- 等式が `D` で決まるなら、単一化の結果も `D` で決まる。 -/
theorem mgu_det {eqs : List (Term × Term)} {s : Nat → Term} (d : MGU eqs s) {D : List Nat} :
    (∀ e ∈ eqs, Det D e.1 ∧ Det D e.2) → ∀ v ∈ D, Det D (s v) := by
  induction d with
  | nil => intro _ v hv; exact Det.var_of_mem hv
  | delete _ _ ih => intro h; exact ih fun e he => h e (.tail _ he)
  | decompose hl _ ih =>
    intro h
    refine ih fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2⟩ := h _ (.head _)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_zip]
      simp only [List.length_zip] at hi
      exact ⟨h1.args _ (List.getElem_mem _), h2.args _ (List.getElem_mem _)⟩
    · exact h e (.tail _ he)
  | swap _ ih =>
    intro h
    refine ih fun e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact (h _ (.head _)).symm
    · exact h e (.tail _ he)
  | @elim x t eqs s _ ih =>
    intro h
    obtain ⟨hx, ht⟩ := h _ (.head _)
    have hsing := Det.sing (x := x) ht
    have ih' := ih fun e he => by
      simp only [mapEqs, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨h1, h2⟩ := h e' (.tail _ he')
      exact ⟨h1.sub hsing, h2.sub hsing⟩
    intro v hv
    exact (hsing v hv).sub ih'

end UDep.Sem
