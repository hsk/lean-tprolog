import UDepProofs.Unify
import UDepProofs.Pattern

/-!
# 網羅性

入力の列 `qs`（開いた項）と、その変数の型 `Δ` から始めて、変数を型で場合分けしていき、
どの葉でも、ある節の頭 `h ∈ hs` が `qs` より一般的（`h` を写すと `qs`）なら、
型に入るどの入力にも、合う節がある（`covD_sound`）。

場合分けは、検査器の `cover` と同じく型の形で決まる。
- union は左右、交差は両方を文脈に足す、値の型は開く、`bot` は場合がない
- 構成子の形 `l[Ts]` は、新しい変数 `ys` で `x := l[ys]` とする
- 判断の型は、規則ごとに、結論と型の索引を単一化する。衝突すれば場合はない（`Clash`）。
  単一化できれば、その結果 `s` で写して続ける（`MGU`）
-/
namespace UDep.Sem
open Prolog (Term)

/-! ## 型の逆転 -/

theorem mem_union_inv {env : Env} {t U A B : Term} (h : Mem env t U) (hs : shape env U = .union A B) :
    Mem env t A ∨ Mem env t B := by
  cases h with
  | unionL hs' h1 => rw [hs] at hs'; cases hs'; exact .inl h1
  | unionR hs' h1 => rw [hs] at hs'; cases hs'; exact .inr h1
  | _ => simp_all

theorem mem_inter_inv {env : Env} {t U A B : Term} (h : Mem env t U) (hs : shape env U = .inter A B) :
    Mem env t A ∧ Mem env t B := by
  cases h with
  | inter hs' h1 h2 => rw [hs] at hs'; cases hs'; exact ⟨h1, h2⟩
  | _ => simp_all

theorem mem_data_inv {env : Env} {t U : Term} {d us} (h : Mem env t U) (hs : shape env U = .data d us) :
    Mem env t (unfold d us) := by
  cases h with
  | data hs' h1 => rw [hs] at hs'; cases hs'; exact h1
  | _ => simp_all

theorem mem_bot_inv {env : Env} {t U : Term} (h : Mem env t U) (hs : shape env U = .bot) : False := by
  cases h <;> simp_all

theorem mem_con_inv {env : Env} {t U : Term} {l Ts} (h : Mem env t U) (hs : shape env U = .con l Ts) :
    ∃ sp ts, t = .node sp l ts ∧ ts.length = Ts.length ∧
      ∀ i (h : i < ts.length) (h' : i < Ts.length), Mem env ts[i] Ts[i] := by
  cases h with
  | con hs' hlen hall => rw [hs] at hs'; cases hs'; exact ⟨_, _, rfl, hlen, hall⟩
  | _ => simp_all

theorem mem_fam_inv {env : Env} {t U : Term} {f us} (h : Mem env t U) (hs : shape env U = .fam f us) :
    ∃ (k : Ktor) (σ : Nat → Term) (sp : Option Mixfix.Span) (args : List Term), t = .node sp (.sym k.name) args ∧ k ∈ env.ktors ∧
      symName k.result = some f ∧ args.length = k.nimpl + k.args.length ∧
      k.implTypes.length = k.nimpl ∧
      (∀ i (h : i < k.nimpl) (h' : i < args.length), (σ i).strip = args[i].strip) ∧
      (k.result.sub σ).strip = U.strip ∧
      (∀ i (h : i < k.args.length) (h' : k.nimpl + i < args.length),
        Mem env args[k.nimpl + i] (k.args[i].sub σ)) ∧
      (∀ i (h : i < k.nimpl) (h' : i < args.length) (h'' : i < k.implTypes.length),
        Mem env args[i] (k.implTypes[i].sub σ)) := by
  cases h with
  | rule hs' hk hf hlen hil hσ hres h1 h2 =>
    rw [hs] at hs'; cases hs'
    exact ⟨_, _, _, _, rfl, hk, hf, hlen, hil, hσ, hres, h1, h2⟩
  | _ => simp_all

/-! ## 決まる変数と型の形 -/

theorem det_shape {env : Env} {D : List Nat} {A : Term} {s : Shape} (h : Det D A)
    (hs : shape env A = s) (hv : ∀ x, s ≠ .var x) {θ1 θ2 : Nat → Term}
    (hag : ∀ v ∈ D, θ1 v = θ2 v) : s.subst θ1 = s.subst θ2 := by
  rw [← shape_subst_of hs hv, ← shape_subst_of hs hv, h θ1 θ2 hag]

theorem Det.sub_all {D : List Nat} {t : Term} {s : Nat → Term} (hs : ∀ v, Det D (s v)) :
    Det D (t.sub s) := by
  intro θ1 θ2 hag
  rw [sub_sub, sub_sub]
  congr 1
  funext v
  exact hs v θ1 θ2 hag

theorem Det.top {D : List Nat} : Det D UDep.Sem.top := fun _ _ _ => by simp [UDep.Sem.top, Term.sub]

theorem det_list {D : List Nat} {ts : List Term} (h : ∀ t ∈ ts, Det D t) {θ1 θ2 : Nat → Term}
    (hag : ∀ v ∈ D, θ1 v = θ2 v) : ts.map (·.sub θ1) = ts.map (·.sub θ2) :=
  List.map_congr_left fun t ht => h t ht θ1 θ2 hag

theorem det_of_list {D : List Nat} {ts : List Term}
    (h : ∀ θ1 θ2 : Nat → Term, (∀ v ∈ D, θ1 v = θ2 v) → ts.map (·.sub θ1) = ts.map (·.sub θ2)) :
    ∀ t ∈ ts, Det D t :=
  fun t ht θ1 θ2 hag => (List.map_inj_left.1 (h θ1 θ2 hag)) t ht

theorem det_unfold {env : Env} (hwf : WF env) {D : List Nat} {A : Term} {d us}
    (h : Det D A) (hs : shape env A = .data d us) : Det D (unfold d us) := by
  obtain ⟨hd, hlen⟩ := shape_data hs
  intro θ1 θ2 hag
  have := det_shape h hs (by simp) hag
  simp [Shape.subst] at this
  rw [← unfold_sub θ1 hlen (hwf _ hd), ← unfold_sub θ2 hlen (hwf _ hd), List.map_congr_left this]

/-! ## 入れ替えた入力が、元の入力と同じになる -/

theorem goal_shift {D : List Nat} {q c : Term} {x : Nat} {θ θ' : Nat → Term} (hq : Det D q)
    (hx : x ∈ D) (hag : ∀ v ∈ D, v ≠ x → θ' v = θ v) (hc : (c.sub θ').strip = (θ x).strip) :
    ((q.sub (sing x c)).sub θ').strip = (q.sub θ).strip := by
  let φ : Nat → Term := fun v => if v = x then θ x else θ' v
  rw [sub_sub]
  have e1 : (q.sub fun v => (sing x c v).sub θ').strip = (q.sub φ).strip := by
    apply sub_strip_congr
    intro v _
    simp only [sing, φ]
    split
    · exact hc
    · simp [Term.sub]
  rw [e1, hq φ θ fun v hv => by
    simp only [φ]
    split
    · subst v; rfl
    · exact hag v hv (by assumption)]

theorem strip_map_sub {as bs : List Term} (θ : Nat → Term) (h : as.map Term.strip = bs.map Term.strip) :
    (as.map (·.sub θ)).map Term.strip = (bs.map (·.sub θ)).map Term.strip := by
  obtain ⟨hl, hi⟩ := map_strip_getElem h
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map]
  exact strip_eq_sub θ (hi i (by simpa using h1) (by simpa using h2))

/-! ## 網羅の木 -/

/-- 型に入るどの入力にも、合う頭があり、頭の文脈を満たす。 -/
def Covers (env : Env) (hs : List (List Term × List (Nat × Term))) (qs : List Term)
    (Δ : List (Nat × Term)) : Prop :=
  ∀ θ : Nat → Term, (∀ v, closed (θ v)) → Sat env θ Δ →
    ∃ h ∈ hs, ∃ θc : Nat → Term, (∀ v, closed (θc v)) ∧
      (h.1.map (·.sub θc)).map Term.strip = (qs.map (·.sub θ)).map Term.strip ∧ Sat env θc h.2

/-- 枝が空であること（`refutedB` の意味）。 -/
def Refuted (env : Env) (s : Nat → Term) (Γ : List (Nat × Term)) : Prop :=
  ∃ fuel, refutedB env fuel s Γ = true

/-- 構成子 `l` の項が `T` に入るなら、`conIn` は真。 -/
theorem mem_conIn {env : Env} {t T : Term} (h : Mem env t T) :
    ∀ fuel sp l ts, t = .node sp l ts → conIn env fuel T l ts.length = true := by
  induction h with
  | unionL hs _ ih =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f => simp [conIn, hs, ih f sp l ts ht]
  | unionR hs _ ih =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f => simp [conIn, hs, ih f sp l ts ht]
  | inter hs _ _ ih1 ih2 =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f => simp [conIn, hs, ih1 f sp l ts ht, ih2 f sp l ts ht]
  | top hs _ =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f => simp [conIn, hs]
  | data hs _ ih =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f => simp [conIn, hs, ih f sp l ts ht]
  | con hs hlen _ _ =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f =>
      simp only [Term.node.injEq] at ht
      obtain ⟨_, rfl, rfl⟩ := ht
      simp [conIn, hs, hlen]
  | rule hs =>
    intro fuel sp l ts ht
    cases fuel with
    | zero => simp [conIn]
    | succ f => simp [conIn, hs]

inductive CovD (env : Env) (hs : List (List Term × List (Nat × Term))) :
    List Nat → List Term → List (Nat × Term) → Prop where
  /-- 葉: 頭 `h` を `s` で写すと入力の列になり、頭の文脈 `Γ0` の型が、場合分けの文脈 `Δ` から付く。 -/
  | leaf {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {h : List Term}
      {Γ0 : List (Nat × Term)} {s : Nat → Term} :
      (h, Γ0) ∈ hs → (h.map (·.sub s)).map Term.strip = qs.map Term.strip →
      (∀ y B, (y, B) ∈ Γ0 → HasD env Δ (s y) (B.sub s)) → CovD env hs D qs Δ
  | union {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {x : Nat} {A : Term} {A1 A2 : Term} :
      (x, A) ∈ Δ → shape env A = .union A1 A2 →
      CovD env hs D qs ((x, A1) :: Δ) → CovD env hs D qs ((x, A2) :: Δ) → CovD env hs D qs Δ
  | inter {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {x : Nat} {A : Term} {A1 A2 : Term} :
      (x, A) ∈ Δ → shape env A = .inter A1 A2 →
      CovD env hs D qs ((x, A1) :: (x, A2) :: Δ) → CovD env hs D qs Δ
  | data {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {x : Nat} {A : Term} {d : DataDef} {us : List Term} :
      (x, A) ∈ Δ → shape env A = .data d us →
      CovD env hs D qs ((x, unfold d us) :: Δ) → CovD env hs D qs Δ
  | bot {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {x : Nat} {A : Term} :
      (x, A) ∈ Δ → shape env A = .bot → CovD env hs D qs Δ
  | con {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {x : Nat} {A : Term} {l : Mixfix.Label} {Ts : List Term} {ys : List Nat} :
      (x, A) ∈ Δ → shape env A = .con l Ts → ys.length = Ts.length → ys.Nodup →
      (∀ y ∈ ys, y ∉ D) →
      CovD env hs (ys ++ D) (qs.map (·.sub (sing x (.node none l (ys.map .var)))))
        (ys.zip Ts ++ mapCtx (sing x (.node none l (ys.map .var))) Δ) →
      CovD env hs D qs Δ
  | fam {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} {x : Nat} {A : Term} {f : String} {us : List Term}
      (zsF wsF : Ktor → List Nat) (sF : Ktor → Nat → Term) :
      (x, A) ∈ Δ → shape env A = .fam f us →
      (∀ k ∈ env.ktors, symName k.result = some f →
        (zsF k).length = k.nall ∧ (wsF k).length = k.args.length ∧ (zsF k ++ wsF k).Nodup ∧
        (∀ y ∈ zsF k ++ wsF k, y ∉ D) ∧
        (Clash (famEq k (zsF k) A) ∨ MGU (famEq k (zsF k) A) (sF k))) →
      (∀ k ∈ env.ktors, symName k.result = some f → ¬ Clash (famEq k (zsF k) A) →
        ¬ Refuted env (sF k) (famCtx k (zsF k) (wsF k) Δ) →
        CovD env hs (zsF k ++ wsF k ++ D)
          ((qs.map (·.sub (sing x (famNode k (zsF k) (wsF k))))).map (·.sub (sF k)))
          (mapCtxR (sF k) (famCtx k (zsF k) (wsF k) Δ))) →
      CovD env hs D qs Δ


/-! ## 健全性 -/

theorem sat_cons {env : Env} {θ : Nat → Term} {x : Nat} {A : Term} {Δ : List (Nat × Term)}
    (hm : Mem env (θ x) (A.sub θ)) (h : Sat env θ Δ) : Sat env θ ((x, A) :: Δ) := by
  intro y B hy
  rcases List.mem_cons.1 hy with e | hy
  · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact hm
  · exact h y B hy

theorem wfc_cons {D : List Nat} {x : Nat} {A : Term} {Δ : List (Nat × Term)}
    (hx : x ∈ D) (hA : Det D A) (h : WFC D Δ) : WFC D ((x, A) :: Δ) := by
  intro y B hy
  rcases List.mem_cons.1 hy with e | hy
  · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨hx, hA⟩
  · exact h y B hy

theorem wfc_mono {D D' : List Nat} {Δ : List (Nat × Term)} (h : WFC D Δ) (hs : ∀ v ∈ D, v ∈ D') :
    WFC D' Δ := fun y B hy => ⟨hs _ (h y B hy).1, (h y B hy).2.mono hs⟩

theorem sat_agree {env : Env} {D : List Nat} {Δ : List (Nat × Term)} {θ θ' : Nat → Term}
    (hw : WFC D Δ) (hag : ∀ v ∈ D, θ' v = θ v) (h : Sat env θ Δ) : Sat env θ' Δ := by
  intro y B hy
  obtain ⟨hyD, hB⟩ := hw y B hy
  rw [hag y hyD, hB θ' θ hag]
  exact h y B hy

theorem upd_closed {θ : Nat → Term} {outs : List Nat} {ys : List Term} (hθ : ∀ v, closed (θ v))
    (hys : ∀ y ∈ ys, closed y) : ∀ v, closed (upd θ outs ys v) := by
  intro v
  simp only [upd]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases hg : ys[outs.idxOf v]? with
    | none => exact top_closed
    | some y => exact hys y (List.mem_of_getElem? hg)
  · exact hθ v

theorem det_two {env : Env} {D : List Nat} {A a b : Term} (h : Det D A)
    (hs : shape env A = .union a b ∨ shape env A = .inter a b) : Det D a ∧ Det D b := by
  rcases hs with hs | hs <;>
  · refine ⟨fun θ1 θ2 hag => ?_, fun θ1 θ2 hag => ?_⟩ <;>
    · have := det_shape h hs (by simp) hag
      simp [Shape.subst] at this
      first | exact this.1 | exact this.2

theorem det_con {env : Env} {D : List Nat} {A : Term} {l Ts} (h : Det D A)
    (hs : shape env A = .con l Ts) : ∀ T ∈ Ts, Det D T :=
  det_of_list fun θ1 θ2 hag => by
    have := det_shape h hs (by simp) hag
    simp only [Shape.subst, Shape.con.injEq, true_and] at this
    exact this

theorem det_vars {D : List Nat} {sp l} {zs : List Nat} (h : ∀ z ∈ zs, z ∈ D) :
    Det D (.node sp l (zs.map Term.var)) := by
  intro θ1 θ2 hag
  simp only [Term.sub, List.map_map, Term.node.injEq, true_and]
  exact List.map_congr_left fun z hz => by simp [Term.sub, hag z (h z hz)]

theorem covD_sound {env : Env} (hwf : WF env) (hwfk : WFK env)
    {hs : List (List Term × List (Nat × Term))}
    {D : List Nat} {qs : List Term} {Δ : List (Nat × Term)} (d : CovD env hs D qs Δ) :
    (∀ q ∈ qs, Det D q) → WFC D Δ → Covers env hs qs Δ := by
  induction d with
  | @leaf D qs Δ h Γ0 s hh hm hty =>
    intro _ _ θ hθ hsat
    refine ⟨(h, Γ0), hh, fun v => (s v).sub θ, fun v => closed_sub hθ _, ?_, ?_⟩
    · have := strip_map_sub θ hm
      simpa only [List.map_map, Function.comp_def, sub_sub] using this
    · intro y B hy
      have := hasD_sound hwf hθ hsat (hty y B hy)
      simpa only [sub_sub] using this
  | @union D qs Δ x A A1 A2 hx hsA _ _ ih1 ih2 =>
    intro hq hw θ hθ hsat
    obtain ⟨hxD, hA⟩ := hw x A hx
    obtain ⟨h1, h2⟩ := det_two hA (.inl hsA)
    rcases mem_union_inv (hsat x A hx) (shape_subst_of hsA (by simp)) with hm | hm
    · exact ih1 hq (wfc_cons hxD h1 hw) θ hθ (sat_cons hm hsat)
    · exact ih2 hq (wfc_cons hxD h2 hw) θ hθ (sat_cons hm hsat)
  | @inter D qs Δ x A A1 A2 hx hsA _ ih =>
    intro hq hw θ hθ hsat
    obtain ⟨hxD, hA⟩ := hw x A hx
    obtain ⟨h1, h2⟩ := det_two hA (.inr hsA)
    obtain ⟨m1, m2⟩ := mem_inter_inv (hsat x A hx) (shape_subst_of hsA (by simp))
    exact ih hq (wfc_cons hxD h1 (wfc_cons hxD h2 hw)) θ hθ (sat_cons m1 (sat_cons m2 hsat))
  | @data D qs Δ x A d us hx hsA _ ih =>
    intro hq hw θ hθ hsat
    obtain ⟨hxD, hA⟩ := hw x A hx
    obtain ⟨hd, hlen⟩ := shape_data hsA
    have hm := mem_data_inv (hsat x A hx) (shape_subst_of hsA (by simp))
    rw [unfold_sub θ hlen (hwf _ hd)] at hm
    exact ih hq (wfc_cons hxD (det_unfold hwf hA hsA) hw) θ hθ (sat_cons hm hsat)
  | @bot D qs Δ x A hx hsA =>
    intro _ _ θ _ hsat
    exact (mem_bot_inv (hsat x A hx) (shape_subst_of hsA (by simp))).elim
  | @con D qs Δ x A l Ts ys hx hsA hlen hnd hfresh _ ih =>
    intro hq hw θ hθ hsat
    obtain ⟨hxD, hA⟩ := hw x A hx
    obtain ⟨sp, ts, hxt, htl, hall⟩ := mem_con_inv (hsat x A hx) (shape_subst_of hsA (by simp))
    simp only [List.length_map] at htl
    have hTs := det_con hA hsA
    let θ' := upd θ ys ts
    have hag : ∀ v ∈ D, θ' v = θ v := fun v hv => upd_not fun hy => hfresh v hy hv
    have hts : ∀ t ∈ ts, closed t := by
      have : closed (θ x) := hθ x
      rw [hxt] at this
      simp only [closed, Term.ground, List.all_eq_true] at this
      intro t ht
      exact this ⟨t, ht⟩ (List.mem_attach _ _)
    have hθ'y : ∀ i (h1 : i < ys.length) (h2 : i < ts.length), θ' ys[i] = ts[i] :=
      fun i h1 h2 => upd_out hnd i h1 h2
    have hsub : ∀ v ∈ D, v ∈ ys ++ D := fun v hv => List.mem_append_right _ hv
    have hc : (Term.node none l (ys.map Term.var)).sub θ' = .node none l ts := by
      simp only [Term.sub, List.map_map, Term.node.injEq, true_and]
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      simp only [List.getElem_map, Function.comp_apply, Term.sub]
      exact hθ'y i (by simpa using h1) h2
    obtain ⟨h, hh, θc, hθc, heq, hsc⟩ := ih
      (by
        intro q' hq'
        obtain ⟨q, hq0, rfl⟩ := List.mem_map.1 hq'
        exact Det.sub ((hq q hq0).mono hsub)
          (Det.sing (det_vars fun z hz => List.mem_append_left _ hz)))
      (by
        intro y B hy
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
          simp only [List.getElem_zip, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨List.mem_append_left _ (List.getElem_mem _),
            (hTs _ (List.getElem_mem _)).mono hsub⟩
        · simp only [mapCtx, List.mem_map] at hy
          obtain ⟨⟨y0, B0⟩, hy0, e⟩ := hy
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨h1', h2'⟩ := hw y0 B0 hy0
          exact ⟨hsub y0 h1', Det.sub (h2'.mono hsub)
            (Det.sing (det_vars fun z hz => List.mem_append_left _ hz))⟩)
      θ' (upd_closed hθ hts)
      (by
        intro y B hy
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
          simp only [List.getElem_zip, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          simp only [List.length_zip] at hi
          rw [hθ'y i (by omega) (by omega), (hTs _ (List.getElem_mem _)) θ' θ hag]
          have := hall i (by omega) (by simp; omega)
          simpa using this
        · simp only [mapCtx, List.mem_map] at hy
          obtain ⟨⟨y0, B0⟩, hy0, e⟩ := hy
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨h1', h2'⟩ := hw y0 B0 hy0
          have hm := hsat y0 B0 hy0
          rw [← hag y0 h1'] at hm
          refine hm.of_stripT ?_
          exact (goal_shift h2' hxD (fun v hv _ => hag v hv) (by rw [hc, hxt]; simp [Term.strip])).symm)
    refine ⟨h, hh, θc, hθc, heq.trans ?_, hsc⟩
    simp only [List.map_map]
    apply List.map_congr_left
    intro q hq0
    exact goal_shift (hq q hq0) hxD (fun v hv _ => hag v hv) (by rw [hc, hxt]; simp [Term.strip])
  | @fam D qs Δ x A f us zsF wsF sF hx hsA hbr _ ih =>
    intro hq hw θ hθ hsat
    obtain ⟨hxD, hA⟩ := hw x A hx
    obtain ⟨k, σ, sp, args, hxt, hk, hf, hlen, hil, hσ, hres, h1, h2⟩ :=
      mem_fam_inv (hsat x A hx) (shape_subst_of hsA (by simp))
    obtain ⟨hzl, hwl, hnd, hfresh, hcm⟩ := hbr k hk hf
    obtain ⟨hni, hrv, hav, hiv⟩ := hwfk.1 k hk
    have hzl' : (zsF k).length = k.nall := hzl
    have hwl' : (wsF k).length = k.args.length := hwl
    have hσc : ∀ i, i < k.nimpl → closed (σ i) := by
      intro i hi
      have hxc : closed (θ x) := hθ x
      rw [hxt] at hxc
      simp only [closed, Term.ground, List.all_eq_true] at hxc
      have := hxc ⟨args[i]'(by omega), List.getElem_mem _⟩ (List.mem_attach _ _)
      show (σ i).ground = true
      rw [← ground_strip, hσ i hi (by omega), ground_strip]
      exact this
    have hargsc : ∀ a ∈ args, closed a := by
      have hxc : closed (θ x) := hθ x
      rw [hxt] at hxc
      simp only [closed, Term.ground, List.all_eq_true] at hxc
      intro a ha
      exact hxc ⟨a, ha⟩ (List.mem_attach _ _)
    let σ0 : Nat → Term := fun i => if i < k.nimpl then σ i else top
    let vals := (List.range k.nall).map σ0 ++ args.drop k.nimpl
    let θ' := upd θ (zsF k ++ wsF k) vals
    have hvl : (zsF k ++ wsF k).length = vals.length := by
      simp only [vals, List.length_append, List.length_map, List.length_range, List.length_drop, hzl', hwl']
      omega
    have hvl' : vals.length = k.nall + k.args.length := by
      simp only [vals, List.length_append, List.length_map, List.length_range, List.length_drop]
      omega
    have hag : ∀ v ∈ D, θ' v = θ v := fun v hv => upd_not fun hy => hfresh v hy hv
    have hθ'z : ∀ i (h : i < (zsF k).length), θ' (zsF k)[i] = σ0 i := by
      intro i h
      have e := upd_out (θ := θ) (ys := vals) hnd i
        (by simp only [List.length_append]; omega) (by omega)
      simp only [List.getElem_append_left h] at e
      show upd θ (zsF k ++ wsF k) vals (zsF k)[i] = σ0 i
      rw [e]
      simp only [vals]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    have hθ'w : ∀ j (h : j < (wsF k).length),
        θ' (wsF k)[j] = args[k.nimpl + j]'(by omega) := by
      intro j h
      have e := upd_out (θ := θ) (ys := vals) hnd ((zsF k).length + j)
        (by simp only [List.length_append]; omega) (by omega)
      rw [List.getElem_append_right (by omega)] at e
      simp only [Nat.add_sub_cancel_left] at e
      show upd θ (zsF k ++ wsF k) vals (wsF k)[j] = _
      rw [e]
      simp only [vals]
      rw [List.getElem_append_right (by simp; omega)]
      simp [hzl']
    have hren : ∀ i, i < k.nimpl → (renOf (zsF k) i).sub θ' = σ i := by
      intro i hi
      simp only [renOf, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < (zsF k).length), Option.map_some,
        Option.getD_some, Term.sub]
      rw [hθ'z i (by omega)]
      simp [σ0, hi]
    have hU : Unifies θ' (famEq k (zsF k) A) := by
      intro e he
      simp only [famEq, List.mem_singleton] at he
      subst he
      simp only
      rw [sub_sub, sub_congr (σ := fun v => (renOf (zsF k) v).sub θ') (θ := σ) _
        (fun v hv => hren v (hrv v hv)), hres, hA θ' θ hag]
    have hmgu : MGU (famEq k (zsF k) A) (sF k) := hcm.resolve_left fun hc => clash_sound hc θ' hU
    have hfac := mgu_factor hmgu θ' hU
    have hsub : ∀ v ∈ D, v ∈ zsF k ++ wsF k ++ D := fun v hv => List.mem_append_right _ hv
    have hrenD : ∀ v, Det (zsF k ++ wsF k ++ D) (renOf (zsF k) v) := by
      intro v
      simp only [renOf, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hz : (zsF k)[v]? with
      | none => exact Det.top
      | some z =>
        exact Det.var_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hz)))
    have hsD := mgu_det hmgu (D := zsF k ++ wsF k ++ D) (by
      intro e he
      simp only [famEq, List.mem_singleton] at he
      subst he
      exact ⟨Det.sub_all hrenD, hA.mono hsub⟩)
    have hcD : Det (zsF k ++ wsF k ++ D) (famNode k (zsF k) (wsF k)) := by
      intro θ1 θ2 hag'
      simp only [famNode, Term.sub, List.map_append, List.map_map, Term.node.injEq, true_and]
      congr 1
      · exact List.map_congr_left fun z hz => by
          simp [Term.sub, hag' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hz)))]
      · exact List.map_congr_left fun z hz => by
          simp [Term.sub, hag' z (List.mem_append_left _ (List.mem_append_right _ hz))]
    -- 新しい文脈の、置き換える前の型
    have hctx : ∀ y B, (y, B) ∈ famCtx k (zsF k) (wsF k) Δ →
        y ∈ zsF k ++ wsF k ++ D ∧ Det (zsF k ++ wsF k ++ D) B ∧ Mem env (θ' y) (B.sub θ') := by
      intro y B hy
      simp only [famCtx, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · split at hy
        · rename_i hn
          obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
          simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          simp only [List.length_zip, List.length_take, List.length_map] at hi
          simp only [List.getElem_take]
          refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _)),
            Det.sub_all hrenD, ?_⟩
          rw [hθ'z i (by omega), sub_sub, sub_congr (θ := σ) _
            (fun v hv => hren v (by have := hiv _ (List.getElem_mem _) v hv; omega))]
          simp only [σ0, show i < k.nimpl by omega, if_true]
          refine (h2 i (by omega) (by omega) (by omega)).of_strip ?_
          exact (hσ i (by omega) (by omega)).symm
        · simp at hy
      · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hy
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [List.length_zip, List.length_map] at hj
        refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _)),
          Det.sub_all hrenD, ?_⟩
        rw [hθ'w j (by omega), sub_sub, sub_congr (θ := σ) _
          (fun v hv => hren v (hav _ (List.getElem_mem _) v hv))]
        exact h1 j (by omega) (by omega)
      · obtain ⟨hyD, hB⟩ := hw y B hy
        refine ⟨hsub y hyD, hB.mono hsub, ?_⟩
        rw [hag y hyD, hB θ' θ hag]
        exact hsat y B hy
    have hθ'c : ∀ v, closed (θ' v) := by
      refine upd_closed hθ fun y hy => ?_
      simp only [vals, List.mem_append, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, _, rfl⟩ | hy
      · simp only [σ0]
        split
        · exact hσc i (by assumption)
        · exact top_closed
      · exact hargsc y (List.mem_of_mem_drop hy)
    -- 枝は空でない: 文脈の項目の値は型に入るので、型に入らない構成子にはならない
    have hnr : ¬ Refuted env (sF k) (famCtx k (zsF k) (wsF k) Δ) := by
      rintro ⟨fuel, hr⟩
      simp only [refutedB, List.any_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨y, B⟩, hyB, hg, hc⟩ := hr
      obtain ⟨_, _, hm⟩ := hctx y B hyB
      rw [sub_closed B hg] at hm
      split at hc
      · rename_i sp l as hs'
        have hv := hfac y
        rw [hs'] at hv
        have hm' := hm.of_strip hv.symm
        have := mem_conIn hm' fuel sp l (as.map (·.sub θ')) (by simp [Term.sub])
        simp only [List.length_map] at this
        simp [this] at hc
      · simp at hc
    obtain ⟨h, hh, θc, hθc, heq, hsc⟩ := ih k hk hf (fun hc => clash_sound hc θ' hU) hnr
      (by
        intro q' hq'
        simp only [List.map_map, List.mem_map] at hq'
        obtain ⟨q, hq0, rfl⟩ := hq'
        exact Det.sub (Det.sub ((hq q hq0).mono hsub) (Det.sing hcD)) hsD)
      (by
        intro y B hy
        simp only [mapCtxR, mapCtx, List.mem_append, List.mem_filterMap, List.mem_map] at hy
        rcases hy with ⟨⟨y0, B0⟩, hy0, e⟩ | ⟨⟨y0, B0⟩, hy0, e⟩
        · -- 変数が別の変数に移った項目
          obtain ⟨h1', h2', _⟩ := hctx y0 B0 hy0
          split at e
          · rename_i y' hs'
            split at e
            · simp at e
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            have hd := hsD y0 h1'
            rw [hs'] at hd
            exact ⟨Det.mem hd, h2'.sub hsD⟩
          · simp at e
        · simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨h1', h2', _⟩ := hctx y0 B0 hy0
          exact ⟨h1', h2'.sub hsD⟩)
      θ' hθ'c
      (by
        intro y B hy
        simp only [mapCtxR, mapCtx, List.mem_append, List.mem_filterMap, List.mem_map] at hy
        rcases hy with ⟨⟨y0, B0⟩, hy0, e⟩ | ⟨⟨y0, B0⟩, hy0, e⟩
        · obtain ⟨_, _, hm⟩ := hctx y0 B0 hy0
          split at e
          · rename_i y' hs'
            split at e
            · simp at e
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            -- 移った先の変数の値は、元の変数の値と同じ
            have hv : (θ' y0).strip = (θ' y').strip := by
              have := hfac y0
              rw [hs'] at this
              simpa [Term.sub] using this.symm
            refine (hm.of_strip hv).of_stripT ?_
            rw [sub_sub]
            exact (sub_strip_congr _ fun v _ => hfac v).symm
          · simp at e
        · simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨_, _, hm⟩ := hctx y0 B0 hy0
          refine hm.of_stripT ?_
          rw [sub_sub]
          exact (sub_strip_congr _ fun v _ => hfac v).symm)
    refine ⟨h, hh, θc, hθc, heq.trans ?_, hsc⟩
    simp only [List.map_map]
    apply List.map_congr_left
    intro q hq0
    simp only [Function.comp_apply]
    rw [sub_sub (sF k) θ', sub_strip_congr _ fun v _ => hfac v]
    refine goal_shift (hq q hq0) hxD (fun v hv _ => hag v hv) ?_
    rw [hxt]
    simp only [famNode, Term.sub, Term.strip, List.map_append, List.map_map]
    congr 1
    conv => rhs; rw [← List.take_append_drop k.nimpl args, List.map_append]
    congr 1
    · apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      simp only [List.length_map, List.length_take] at h1
      simp only [List.getElem_map, List.getElem_take, Function.comp_apply, Term.sub]
      rw [hθ'z i (by omega)]
      simp only [σ0, show i < k.nimpl by omega, if_true]
      exact hσ i (by omega) (by omega)
    · apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      simp only [List.length_map] at h1
      simp only [List.getElem_map, List.getElem_drop, Function.comp_apply, Term.sub]
      rw [hθ'w j h1]

/-! ## 述語の健全性（網羅の木から） -/

/-- 節の場合: 節と、頭の入力・出力、述語の型の変数の写し、頭の文脈。 -/
structure CaseOf where
  c : Prolog.Clause
  D0 : List Nat
  ρ : Nat → Term
  ins : List Term
  outs : List Term
  Γ0 : List (Nat × Term)

theorem det_of_vars {D : List Nat} {t : Term} (h : ∀ v ∈ t.vars, v ∈ D) : Det D t :=
  fun θ1 θ2 hag => sub_congr t fun v hv => hag v (h v hv)

/-- 述語の健全性。網羅性も、頭の文脈も、場合分けの木 `CovD` で確かめる。仮定は
1. 呼ぶのは群の外の述語か、入力が小さくなる群の中の述語（結論は `Covered`。`valid_of_group` で証明になる）
2. 入力には名前があり、述語の型の変数は `V` にある（読み込みで決まること）
3. 各場合は `ClauseD` を満たす
4. 根の文脈から、各場合の頭（`V` の写し）と文脈に届く網羅の木がある -/
theorem covered_of_cover {env : Env} (hwf : WF env) (hwfk : WFK env) {P : Prolog.Program} (p : Sig)
    (G : List (Sig × (List Term → Nat))) (others : List Sig) (μ : List Term → Nat)
    (V : List Nat) (hV : ∀ v ∈ V, (p.outs.all fun a => a.binder != some v) = true)
    (himplV : ∀ v ∈ p.impl, v ∈ V)
    (houtV : ∀ a ∈ p.outs, ∀ v ∈ a.ty.vars, v ∈ V ∨ (p.outs.all fun a => a.binder != some v) = false)
    (hins : ∀ a ∈ p.ins, ∀ v ∈ a.ty.vars, v ∈ V)
    (hinb : ∀ i (h : i < p.ins.length), ∃ b, p.ins[i].binder = some b ∧ b ∈ V)
    (himplT : ∀ a ∈ p.implTypes, ∀ v ∈ a.vars, v ∈ V)
    (hpar : ∀ e ∈ sigPars p, e.1 ∈ V ∧ ∀ v ∈ predOuter e.2, v ∈ V)
    (cls : List CaseOf)
    (hcls : ∀ cl ∈ cls, cl.c ∈ P ∧ (∀ t ∈ cl.ins, Det cl.D0 t) ∧ (∀ v ∈ V, Det cl.D0 (cl.ρ v)) ∧
      cl.ins.length = p.ins.length ∧
      (∀ i (h : i < p.ins.length) (h' : i < cl.ins.length), binds cl.ρ p.ins[i] cl.ins[i]) ∧
      WFC cl.D0 cl.Γ0 ∧
      ClauseD env (G.map (·.1) ++ others ++ parSigs p) (CallsP env P G others (sigPars p) μ cl.ins cl.ρ) p cl.c
        cl.D0 cl.Γ0 cl.ρ cl.ins cl.outs)
    (hcov : CovD env (cls.map fun cl => (V.map cl.ρ, cl.Γ0)) V (V.map .var) (inCtx p)) :
    Covered env P G others p μ := by
  refine ⟨V, hV, himplV, houtV, hpar, ?_⟩
  intro σ xs hσc hxc hlen hbi hmi hmimpl
  have hwfc : WFC V (inCtx p) := by
    intro y B hy
    simp only [inCtx, List.mem_append, List.mem_filterMap] at hy
    rcases hy with ⟨a, ha, e⟩ | hy
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨b, hb, hbV⟩ := hinb i hi
      rw [hb] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hbV, det_of_vars (fun v hv => hins _ (List.getElem_mem _) v (semTy_vars _ v hv))⟩
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
      simp only [List.getElem_zip, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨himplV _ (List.getElem_mem _), det_of_vars (himplT _ (List.getElem_mem _))⟩
  have hsat : Sat env σ (inCtx p) := by
    intro y B hy
    simp only [inCtx, List.mem_append, List.mem_filterMap] at hy
    rcases hy with ⟨a, ha, e⟩ | hy
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      cases hb : p.ins[i].binder with
      | none => rw [hb] at e; simp at e
      | some b =>
        rw [hb] at e
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact (hmi i hi (by omega)).of_strip (hbi i hi (by omega) _ hb).symm
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
      simp only [List.getElem_zip, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [List.length_zip] at hi
      exact hmimpl i (by omega) (by omega)
  obtain ⟨h, hh, θc, hθc, heq, hsc⟩ := covD_sound hwf hwfk hcov
    (by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
      exact Det.var_of_mem hv)
    hwfc σ hσc hsat
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hh
  obtain ⟨hcP, hdins, hdρ, hilen, hbinds, hwfc0, hcd⟩ := hcls cl hcl
  have hvV : ∀ v ∈ V, ((cl.ρ v).sub θc).strip = (σ v).strip := by
    simp only [List.map_map] at heq
    intro v hv
    have := (List.map_inj_left.1 heq) v hv
    simpa [Term.sub] using this
  refine ⟨cl.c, hcP, cl.D0, cl.Γ0, cl.ρ, cl.ins, cl.outs, θc, hcd, hθc, hwfc0, hsc, hdins, ?_,
    fun v hv => ⟨hdρ v hv, hvV v hv⟩⟩
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  simp only [List.getElem_map]
  obtain ⟨b, hb, hbV⟩ := hinb i (by omega)
  rw [← strip_eq_sub θc (hbinds i (by omega) h1 b hb), hvV b hbV, hbi i (by omega) h2 b hb]

end UDep.Sem
