import Union
import PrologProofs.Sound

/-!
# 型の健全性

型検査を通ったプログラムから導けるゴールは、入力が型に合えば、出力も型に合う
（`call_sound`）。問い合わせの変数の値は、検査で分かった型に入る（`query_sound`）。
-/
namespace Union
open Mixfix (Label Span)
open Mixfix.Schema (Grammar Pat)
open Prolog (Term Clause Derives isBuiltin isExtra toInt? isAtom classify)
open Prolog.Term (strip sub)

/-! ## 型は位置を見ない -/

theorem strip_strip (t : Term) : t.strip.strip = t.strip := by
  induction t using Prolog.Term.induct' with
  | var => simp [strip]
  | node _ _ _ ih =>
    simp only [strip, List.map_map, Prolog.Term.node.injEq, true_and]
    exact List.map_congr_left fun a ha => ih a ha

theorem zip_map_snd {α β γ} (f : β → γ) {Ts : List α} {ts : List β} {p : α × γ}
    (h : p ∈ Ts.zip (ts.map f)) : ∃ t, (p.1, t) ∈ Ts.zip ts ∧ p.2 = f t := by
  rw [List.zip_map_right, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.2, hq, rfl⟩

theorem hasType_strip (g : Grammar) (t : Term) : ∀ T, HasType g T t.strip ↔ HasType g T t := by
  induction t using Prolog.Term.induct' with
  | var n => simp [strip]
  | node sp l as ih =>
    intro T
    simp only [strip]
    constructor
    · intro h
      generalize hm : as.map strip = m at h
      cases h with
      | int a b => rw [List.map_eq_nil_iff.mp hm]; exact .int a b
      | num n a => rw [List.map_eq_nil_iff.mp hm]; exact .num n a
      | atom a b => rw [List.map_eq_nil_iff.mp hm]; exact .atom a b
      | node a b c =>
        subst hm
        refine .node a (by simpa using b) fun p hp => ?_
        exact (ih _ (List.of_mem_zip hp).2 _).mp (c (p.1, p.2.strip)
          (by rw [List.zip_map_right]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    · intro h
      cases h with
      | int a b => exact .int a b
      | num n a => exact .num n a
      | atom a b => exact .atom a b
      | node a b c =>
        refine .node a (by simpa using b) fun p hp => ?_
        obtain ⟨t, ht, e⟩ := zip_map_snd _ hp
        rw [e]
        exact (ih _ (List.of_mem_zip ht).2 _).mpr (c _ ht)

/-! ## 部分型 -/

mutual
theorem peq_eq : ∀ a b : Pat, peq a b = true → a = b
  | .node () l as, .node () l' bs => by
    simp only [peq, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨rfl, h⟩
    rw [peqList_eq as bs h]
theorem peqList_eq : ∀ a b : List Pat, peqList a b = true → a = b
  | [], [] => fun _ => rfl
  | a :: as, b :: bs => by
    simp only [peqList, Bool.and_eq_true]
    rintro ⟨h, hs⟩
    rw [peq_eq a b h, peqList_eq as bs hs]
  | [], _ :: _ => by simp [peqList]
  | _ :: _, [] => by simp [peqList]
end

theorem inR_cases {R A B} (h : inR R A B = true) : A = B ∨ (A, B) ∈ R := by
  simp only [inR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨p, hp, h1, h2⟩
  · exact .inl (peq_eq _ _ h)
  · rw [← peq_eq _ _ h1, ← peq_eq _ _ h2]; exact .inr hp

theorem closed_sound (g : Grammar) (R) (hc : closed g R = true) {A : Pat} {t : Term}
    (h : HasType g A t) : ∀ B, inR R A B = true → HasType g B t := by
  have cov : ∀ A B, (A, B) ∈ R → ∀ s ∈ shapesOf g A, covered R (shapesOf g B) s = true := by
    intro A B hm
    simp only [closed, List.all_eq_true] at hc
    exact hc (A, B) hm
  induction h with
  | @int A sp s hs hn =>
    intro B hB
    rcases inR_cases hB with rfl | hm
    · exact .int hs hn
    · have := cov _ _ hm _ hs
      simp only [covered, List.any_eq_true] at this
      obtain ⟨s', hs', e⟩ := this
      cases s' <;> simp at e
      exact .int hs' hn
  | @num A sp n hs =>
    intro B hB
    rcases inR_cases hB with rfl | hm
    · exact .num n hs
    · have := cov _ _ hm _ hs
      simp only [covered, List.any_eq_true] at this
      obtain ⟨s', hs', e⟩ := this
      cases s' <;> simp at e
      exact .num n hs'
  | @atom A sp s hs hn =>
    intro B hB
    rcases inR_cases hB with rfl | hm
    · exact .atom hs hn
    · have := cov _ _ hm _ hs
      simp only [covered, List.any_eq_true] at this
      obtain ⟨s', hs', e⟩ := this
      cases s' <;> simp at e
      exact .atom hs' hn
  | @node A sp l Ts ts hs hl hc' ih =>
    intro B hB
    rcases inR_cases hB with rfl | hm
    · exact .node hs hl hc'
    · have := cov _ _ hm _ hs
      simp only [covered, List.any_eq_true] at this
      obtain ⟨s', hs', e⟩ := this
      cases s' with
      | int =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at e
        obtain ⟨rfl, e⟩ := e
        cases ts with
        | cons => simp at hl
        | nil =>
          cases l <;> simp at e
          exact .int hs' e
      | atom =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at e
        obtain ⟨rfl, e⟩ := e
        cases ts with
        | cons => simp at hl
        | nil =>
          cases l <;> simp at e
          exact .atom hs' (by simpa using e)
      | node l' Us =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at e
        obtain ⟨⟨rfl, hlen⟩, hall⟩ := e
        refine .node hs' (by omega) fun p hp => ?_
        obtain ⟨i, hi, hp'⟩ := List.mem_iff_getElem.mp hp
        simp only [List.length_zip, Nat.lt_min] at hi
        rw [List.getElem_zip] at hp'
        subst hp'
        have hT : i < Ts.length := by omega
        have m1 : (Ts[i], ts[i]'hi.2) ∈ Ts.zip ts :=
          List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
        have m2 : (Ts[i], Us[i]'hi.1) ∈ Ts.zip Us :=
          List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
        exact ih _ m1 _ (hall _ m2)

theorem subtype_sound {g A B t} (h : subtype g A B = true) (ht : HasType g A t) :
    HasType g B t := by
  simp only [subtype, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [← peq_eq _ _ h]; exact ht
  · split at h
    · rename_i R _
      simp only [Bool.and_eq_true] at h
      exact closed_sound g R h.2 ht B h.1
    · simp at h

theorem HasType.mono {g A B t} (h : ∀ s ∈ shapesOf g A, s ∈ shapesOf g B) (d : HasType g A t) :
    HasType g B t := by
  cases d with
  | int a b => exact .int (h _ a) b
  | num n a => exact .num n (h _ a)
  | atom a b => exact .atom (h _ a) b
  | node a b c => exact .node (h _ a) b c

theorem shapesOf_union (g : Grammar) (a b : Pat) :
    shapesOf g (orType a b) = shapesOf g a ++ shapesOf g b := by
  simp [shapesOf, orType, shapes]

/-! ## 変数の型 -/

def EnvOk (g : Grammar) (θ : Nat → Term) (Γ : Env) : Prop := ∀ p ∈ Γ, HasType g p.2 (θ p.1)

def Typed (g : Grammar) (Ts : List Pat) (ts : List Term) : Prop :=
  Ts.length = ts.length ∧ ∀ p ∈ Ts.zip ts, HasType g p.1 p.2

theorem EnvOk.cons {g θ Γ x T} (h : HasType g T (θ x)) (e : EnvOk g θ Γ) :
    EnvOk g θ ((x, T) :: Γ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact e p hp

theorem zip_attach_mem {α β} : ∀ {Ts : List α} {as : List β} {q : α × β}, q ∈ Ts.zip as →
    ∃ h : q.2 ∈ as, (q.1, (⟨q.2, h⟩ : {x // x ∈ as})) ∈ Ts.zip as.attach := by
  intro Ts as q hq
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, Nat.lt_min] at hi
  rw [List.getElem_zip] at e
  subst e
  refine ⟨List.getElem_mem hi.2, List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩

theorem has_sound (g : Grammar) (Γ : Env) (θ : Nat → Term) (hΓ : EnvOk g θ Γ) (e : Term) :
    ∀ T, has g Γ T e = true → HasType g T (e.sub θ) := by
  induction e using Prolog.Term.induct' with
  | var x =>
    intro T h
    simp only [has, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, rfl, hs⟩ := h
    exact subtype_sound hs (by simpa only [sub] using hΓ p hp)
  | node sp l as ih =>
    intro T h
    unfold has at h
    rw [List.any_eq_true] at h
    obtain ⟨s, hs, h⟩ := h
    simp only [sub]
    cases s with
    | int =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases l <;> simp at h
      exact .int hs h
    | atom =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases l <;> simp at h
      exact .atom hs (by simpa using h)
    | node l' Ts =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨rfl, hl⟩, hall⟩ := h
      refine .node hs (by simpa using hl) fun p hp => ?_
      obtain ⟨a, ha, e⟩ := zip_map_snd _ hp
      rw [e]
      obtain ⟨hm, hz⟩ := zip_attach_mem ha
      exact ih a hm _ (hall _ hz)

theorem foldlM_inv {α β ε} {P : β → Prop} {f : β → α → Except ε β} :
    ∀ (L : List α) (b b' : β), (∀ x ∈ L, ∀ a a', f a x = .ok a' → P a → P a') →
      L.foldlM f b = .ok b' → P b → P b' := by
  intro L
  induction L with
  | nil => intro b b' _ h hb; simp [pure, Except.pure] at h; exact h ▸ hb
  | cons x L ih =>
    intro b b' hf h hb
    rw [List.foldlM_cons] at h
    cases e : f b x with
    | error => rw [e] at h; cases h
    | ok c =>
      rw [e] at h
      exact ih c b' (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h
        (hf x List.mem_cons_self b c e hb)

theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {c : β} (h : x >>= f = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem join_sound {g θ x y} (h : EnvOk g θ x ∨ EnvOk g θ y) : EnvOk g θ (join g x y) := by
  intro r hr
  simp only [join, List.mem_filterMap] at hr
  obtain ⟨p, hp, hf⟩ := hr
  obtain ⟨q, hq, e⟩ := List.exists_of_findSome?_eq_some hf
  split at e
  · rename_i hv
    split at e
    · rename_i hs
      simp only [Option.some.injEq] at e
      subst e
      rcases h with h | h
      · exact subtype_sound hs (h p hp)
      · show HasType g q.2 (θ p.1)
        rw [← hv]; exact h q hq
    · split at e
      · rename_i hs
        simp only [Option.some.injEq] at e
        subst e
        rcases h with h | h
        · exact h p hp
        · exact subtype_sound hs (by rw [← hv]; exact h q hq)
      · simp only [Option.some.injEq] at e
        subst e
        rcases h with h | h
        · exact HasType.mono (fun s hs => by rw [shapesOf_union]; exact List.mem_append_left _ hs)
            (h p hp)
        · exact HasType.mono (fun s hs => by rw [shapesOf_union]; exact List.mem_append_right _ hs)
            (show HasType g q.2 (θ p.1) by rw [← hv]; exact h q hq)
  · simp at e

theorem bind_sound (g : Grammar) (θ : Nat → Term) (pat : Term) : ∀ Γ T Γ',
    Union.bind g Γ T pat = .ok Γ' → HasType g T (pat.sub θ) → EnvOk g θ Γ → EnvOk g θ Γ' := by
  induction pat using Prolog.Term.induct' with
  | var x =>
    intro Γ T Γ' h ht hΓ
    simp only [Union.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    split
    · exact hΓ
    · exact hΓ.cons (by simpa [sub] using ht)
  | node sp l as ih =>
    intro Γ T Γ' h ht hΓ
    unfold Union.bind at h
    split at h
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hΓ
      · cases h
    · rename_i hne
      have hne' : as ≠ [] := by simpa using hne
      simp only at h
      split at h
      · cases h
      rename_i Ts rest hf
      simp only [sub] at ht
      have key : ∃ Us, Us ∈ Ts :: rest ∧ Us.length = as.length ∧
          ∀ p ∈ Us.zip (as.map (sub θ)), HasType g p.1 p.2 := by
        generalize hm : as.map (sub θ) = m at ht
        have mne : m ≠ [] := by rw [← hm]; simpa using hne'
        cases ht with
        | int => exact absurd rfl mne
        | num => exact absurd rfl mne
        | atom => exact absurd rfl mne
        | node a b c =>
          refine ⟨_, ?_, by rw [b, ← hm]; simp, c⟩
          rw [← hf]
          exact List.mem_filterMap.mpr ⟨_, a, by simp [b, ← hm]⟩
      obtain ⟨Us, mem, hl, hp⟩ := key
      have good : ∀ Γ1, (Us.zip as.attach).foldlM (fun (Γ : Env) (p : Pat × {x // x ∈ as}) => Union.bind g Γ p.1 p.2.1) Γ = .ok Γ1 →
          EnvOk g θ Γ1 := by
        intro Γ1 h1
        refine foldlM_inv (P := EnvOk g θ) _ _ _ (fun q hq a a' hb ha => ?_) h1 hΓ
        refine ih q.2.1 q.2.2 a q.1 a' hb (hp (q.1, q.2.1.sub θ) ?_) ha
        rw [List.zip_map_right, List.mem_map]
        refine ⟨(q.1, q.2.1), ?_, rfl⟩
        have := List.mem_map_of_mem (f := Prod.map id Subtype.val) hq
        rw [← List.zip_map, List.map_id, List.attach_map_subtype_val] at this
        exact this
      obtain ⟨Γ0, h0, h⟩ := bind_ok h
      have fold : ∀ (L : List (List Pat)) (acc res : Env),
          L.foldlM (fun acc Vs => do
            return join g acc (← (Vs.zip as.attach).foldlM (fun (Γ : Env) (p : Pat × {x // x ∈ as}) => Union.bind g Γ p.1 p.2.1) Γ))
            acc = .ok res →
          EnvOk g θ acc ∨ Us ∈ L → EnvOk g θ res := by
        intro L
        induction L with
        | nil =>
          intro acc res h ok
          cases h
          exact ok.resolve_right (by simp)
        | cons V L ihL =>
          intro acc res h ok
          rw [List.foldlM_cons] at h
          obtain ⟨next, h1, h2⟩ := bind_ok h
          obtain ⟨v, hv, h3⟩ := bind_ok h1
          cases h3
          refine ihL _ _ h2 ?_
          rcases ok with ok | ok
          · exact .inl (join_sound (.inl ok))
          · rcases List.mem_cons.mp ok with rfl | ok
            · exact .inl (join_sound (.inr (good _ hv)))
            · exact .inr ok
      refine fold rest Γ0 Γ' h ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (good _ h0)
      · exact .inr mem

theorem bindAll_sound {g θ Γ Γ' Ts} {es : List Term} (h : bindAll g Γ Ts es = .ok Γ')
    (ht : Typed g Ts (es.map (sub θ))) (hΓ : EnvOk g θ Γ) : EnvOk g θ Γ' := by
  refine foldlM_inv (P := EnvOk g θ) _ _ _ (fun q hq a a' hb ha => ?_) h hΓ
  refine bind_sound g θ q.2 a q.1 a' hb (ht.2 (q.1, q.2.sub θ) ?_) ha
  rw [List.zip_map_right, List.mem_map]
  exact ⟨q, hq, rfl⟩

theorem mapM_some {α β} {f : α → Option β} : ∀ {L : List α} {R : List β}, L.mapM f = some R →
    R.length = L.length ∧ ∀ p ∈ R.zip L, f p.2 = some p.1 := by
  intro L
  induction L with
  | nil => intro R h; simp at h; subst h; simp
  | cons x L ih =>
    intro R h
    rw [List.mapM_cons] at h
    cases hy : f x with
    | none => rw [hy] at h; simp at h
    | some y =>
    cases hys : L.mapM f with
    | none => rw [hy, hys] at h; simp at h
    | some ys =>
    rw [hy, hys] at h
    simp at h
    subst h
    obtain ⟨hl, hp⟩ := ih hys
    refine ⟨by simp [hl], fun p hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hy
    · exact hp p hm

theorem synth_sound (g : Grammar) (Γ : Env) (θ : Nat → Term) (hΓ : EnvOk g θ Γ) (e : Term) :
    ∀ T, synth g Γ e = some T → HasType g T (e.sub θ) := by
  induction e using Prolog.Term.induct' with
  | var x =>
    intro T h
    simp only [synth] at h
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp h
    simp only [sub]
    exact hΓ (x, T) (by simp)
  | node sp l as ih =>
    intro T h
    unfold synth at h
    simp only [sub]
    split at h
    · rename_i he
      have he' : as = [] := by simpa using he
      subst he'
      refine .node (Ts := []) ?_ rfl (by simp)
      split at h
      · split at h
        · simp at h
        · rename_i n hn
          simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true,
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
          obtain ⟨⟨hl, hi⟩, ha⟩ := hn
          simp only [Option.some.injEq] at h
          subst h
          simp [shapesOf, shapes, hl, hi, ha]
      · rename_i hns
        simp only [Option.some.injEq] at h
        subst h
        cases l with
        | sym n => exact absurd rfl (hns n)
        | mix => simp [shapesOf, shapes]
        | rule => simp [shapesOf, shapes]
    · rename_i hne
      split at h
      · cases h
      rename_i hu
      cases hm : as.attach.mapM fun a => synth g Γ a.1 with
      | none => rw [hm] at h; cases h
      | some Ts =>
      rw [hm] at h
      simp at h
      subst h
      obtain ⟨hl, hp⟩ := mapM_some hm
      rw [List.length_attach] at hl
      have tne : Ts ≠ [] := by
        intro e; subst e
        cases as with
        | nil => simp at hne
        | cons => simp at hl
      refine .node (Ts := Ts) ?_ (by simpa using hl) fun p hp' => ?_
      · cases Ts with
        | nil => exact absurd rfl tne
        | cons =>
          cases l with
          | mix m =>
            have : m ≠ "_|_" := fun e => hu (by rw [e])
            simp [shapesOf, shapes, this]
          | _ => simp [shapesOf, shapes]
      · obtain ⟨a, ha, e⟩ := zip_map_snd _ hp'
        rw [e]
        obtain ⟨hm', hz⟩ := zip_attach_mem ha
        exact ih a hm' _ (hp _ hz)


/-! ## ゴールの意味 -/

/-- ゴールが導けたときに、成り立つこと。 -/
def Post (g : Grammar) (sigs : List Sig) : Term → Prop
  | .var _ => True
  | .node _ (.mix "_,_") [a, b] => Post g sigs a ∧ Post g sigs b
  | .node _ (.mix "_|_") [a, b] => Post g sigs a ∨ Post g sigs b
  | .node _ (.mix "_=_") [a, b] => a.strip = b.strip
  | .node _ (.mix "_is_") [a, _] => ∃ n, a.strip = (Prolog.int n).strip
  | .node _ (.mix "when_then_else_") [c, t, e] =>
    (Post g sigs c ∧ Post g sigs t) ∨ Post g sigs e
  | .node _ (.sym "integer") [a] => (toInt? a).isSome = true
  | .node _ (.sym "atom") [a] => isAtom a = true
  | .node _ l args => ∀ s, findSig sigs l args.length = some s →
      Typed g s.ins (args.take s.ins.length) → Typed g s.outs (args.drop s.ins.length)

theorem post_pred {g sigs sp l as} (h : isBuiltin (.node sp l as) = false) (sp' : Option Span)
    (args : List Term) (hl : args.length = as.length) :
    Post g sigs (.node sp' l args) = ∀ s, findSig sigs l args.length = some s →
      Typed g s.ins (args.take s.ins.length) → Typed g s.outs (args.drop s.ins.length) := by
  unfold Post
  split
  all_goals first
    | rfl
    | skip
  all_goals
    injections
    try subst_vars
    try rcases as with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, r⟩⟩⟩⟩ <;> simp_all [isBuiltin, classify]

/-- 組み込みには型が付かない。 -/
theorem findSig_builtin {g sigs l n s} (hd : declOk g sigs = true)
    (h : findSig sigs l n = some s) :
    isBuiltin (.node none l (List.replicate n (.var 0))) = false := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  simp only [declOk, Bool.and_eq_true, List.all_eq_true] at hd
  have := hd.2 s hm
  rw [hp.1, hp.2] at this
  simpa using this

/-! ## ゴール -/

theorem forM_ok {α ε} {f : α → Except ε Unit} : ∀ {L : List α}, L.forM f = .ok () →
    ∀ x ∈ L, f x = .ok () := by
  intro L
  induction L with
  | nil => simp
  | cons y L ih =>
    intro h x hx
    change (f y >>= fun _ => L.forM f) = .ok () at h
    obtain ⟨u, hy, hr⟩ := bind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact ih hr x hx

theorem requireHas_ok {g Γ T e msg} (h : requireHas g Γ T e msg = .ok ()) : has g Γ T e = true := by
  unfold requireHas at h
  split at h
  · assumption
  · cases h

theorem typed_strip (g : Grammar) (θ : Nat → Term) (Ts : List Pat) (es : List Term) :
    Typed g Ts (es.map fun a => (a.sub θ).strip) ↔ Typed g Ts (es.map (sub θ)) := by
  have e : es.map (fun a => (a.sub θ).strip) = (es.map (sub θ)).map strip := by
    rw [List.map_map]; rfl
  rw [e]
  generalize es.map (sub θ) = ts
  constructor
  · intro ⟨hl, h⟩
    refine ⟨by simpa using hl, fun p hp => (hasType_strip g _ _).mp (h (p.1, p.2.strip) ?_)⟩
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · intro ⟨hl, h⟩
    refine ⟨by simpa using hl, fun p hp => ?_⟩
    obtain ⟨t, ht, e⟩ := zip_map_snd _ hp
    rw [e]
    exact (hasType_strip g _ _).mpr (h _ ht)

/-- 入力が型に合うことを確かめた項。 -/
theorem typed_of_has {g Γ θ Ts} {es : List Term} (hl : Ts.length = es.length)
    (h : ∀ p ∈ Ts.zip es, has g Γ p.1 p.2 = true) (hΓ : EnvOk g θ Γ) :
    Typed g Ts (es.map (sub θ)) := by
  refine ⟨by simpa using hl, fun p hp => ?_⟩
  obtain ⟨t, ht, e⟩ := zip_map_snd _ hp
  rw [e]
  exact has_sound g Γ θ hΓ t _ (h _ ht)

theorem call_ok (g : Grammar) (sigs : List Sig) (θ : Nat → Term) (Γ Γ' : Env) (sp l as)
    (h : flow.call g sigs Γ (.node sp l as) = .ok Γ')
    (hp : Post g sigs ((Term.node sp l as).sub θ).strip) (hΓ : EnvOk g θ Γ) : EnvOk g θ Γ' := by
  simp only [flow.call] at h
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i s hs
  obtain ⟨_, hin, hout⟩ := bind_ok h
  have har : s.ins.length + s.outs.length = as.length := by
    have := List.find?_some hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Sig.arity] at this
    exact this.2
  have e : ((Term.node sp l as).sub θ).strip = .node none l (as.map fun a => (a.sub θ).strip) := by
    simp [sub, strip, Function.comp_def]
  rw [e, post_pred (Bool.not_eq_true _ ▸ hb) none _ (by simp)] at hp
  have ins : Typed g s.ins ((as.take s.ins.length).map (sub θ)) := by
    refine typed_of_has (by simp; omega) (fun p hp => requireHas_ok (forM_ok hin p ?_)) hΓ
    rw [List.zip_eq_zip_take_min] at hp ⊢
    simp only [List.length_take] at hp ⊢
    have m : min s.ins.length (min s.ins.length as.length) = min s.ins.length as.length := by omega
    rw [m, List.take_take] at hp
    have m' : min (min s.ins.length as.length) s.ins.length = min s.ins.length as.length := by omega
    rwa [m'] at hp
  have outs := hp s (by simpa using hs) (by rw [← List.map_take, typed_strip]; exact ins)
  rw [← List.map_drop, typed_strip] at outs
  exact bindAll_sound hout outs hΓ

theorem flow_sound (g : Grammar) (sigs : List Sig) (hd : declOk g sigs = true) (θ : Nat → Term) (b : Term) : ∀ Γ Γ',
    flow g sigs Γ b = .ok Γ' → Post g sigs (b.sub θ).strip → EnvOk g θ Γ → EnvOk g θ Γ' := by
  induction b using Prolog.Term.induct' with
  | var n => intro Γ Γ' h; simp [flow] at h
  | node sp l as ih =>
    intro Γ Γ' h hp hΓ
    unfold flow at h
    split at h
    · cases h
    · -- かつ
      rename_i sp' a b e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨Γ1, h1, h2⟩ := bind_ok h
      exact ih b (by simp) _ _ h2 hp.2 (ih a (by simp) _ _ h1 hp.1 hΓ)
    · -- または
      rename_i a b e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨x, h1, h2⟩ := bind_ok h
      obtain ⟨y, h3, h4⟩ := bind_ok h2
      cases h4
      exact join_sound (hp.imp (fun p => ih a (by simp) _ _ h1 p hΓ)
        (fun p => ih b (by simp) _ _ h3 p hΓ))
    · -- 単一化
      rename_i a b e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      have eqv : ∀ T, HasType g T (a.sub θ) ↔ HasType g T (b.sub θ) := by
        intro T
        have s : (a.sub θ).strip = (b.sub θ).strip := by
          rwa [strip_strip, strip_strip] at hp
        rw [← hasType_strip g (a.sub θ), s, hasType_strip]
      cases ha : synth g Γ a with
      | some T =>
        rw [ha] at h
        exact bind_sound g θ b _ _ _ h ((eqv T).mp (synth_sound g Γ θ hΓ a T ha)) hΓ
      | none =>
        rw [ha] at h
        cases hb : synth g Γ b with
        | some T =>
          rw [hb] at h
          exact bind_sound g θ a _ _ _ h ((eqv T).mpr (synth_sound g Γ θ hΓ b T hb)) hΓ
        | none => rw [hb] at h; cases h
    · -- is
      rename_i a ex e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨_, _, h⟩ := bind_ok h
      cases a with
      | var x =>
        obtain ⟨n, hn⟩ := hp
        refine bind_sound g θ _ _ _ _ h ?_ hΓ
        have hg : g.lookup "int" = none := by
          simp only [declOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
          exact hd.1.1
        rw [← hasType_strip]
        have e : ((Term.var x).sub θ).strip = Prolog.int n := by
          rw [strip_strip] at hn
          simpa [Prolog.int, strip] using hn
        rw [e]
        exact .num n (by simp [shapesOf, shapes, intType, hg])
      | node =>
        obtain ⟨_, _, h⟩ := bind_ok h
        cases h
        exact hΓ
    · -- 条件分岐
      rename_i c t el e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨Γc, h1, h2⟩ := bind_ok h
      obtain ⟨x, h3, h4⟩ := bind_ok h2
      obtain ⟨y, h5, h6⟩ := bind_ok h4
      cases h6
      refine join_sound (hp.imp (fun p => ?_) (fun p => ih el (by simp) _ _ h5 p hΓ))
      exact ih t (by simp) _ _ h3 p.2 (ih c (by simp) _ _ h1 p.1 hΓ)
    · -- integer
      rename_i a e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨_, _, h⟩ := bind_ok h
      cases a with
      | var x =>
        cases h
        have hg : g.lookup "int" = none := by
          simp only [declOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
          exact hd.1.1
        refine hΓ.cons ((hasType_strip g _ _).mp ?_)
        simp only [sub] at hp
        unfold toInt? at hp
        split at hp
        · rename_i sp2 n e2
          rw [e2]
          exact .int (by simp [shapesOf, shapes, intType, hg]) hp
        · simp at hp
      | node =>
        cases h
        exact hΓ
    · -- atom
      rename_i a e
      injection e with _ e1 e2
      subst e1 e2
      simp only [sub, strip, List.map_cons, List.map_nil, Post] at hp
      obtain ⟨_, _, h⟩ := bind_ok h
      cases a with
      | var x =>
        cases h
        have hg : g.lookup "atom" = none := by
          simp only [declOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
          exact hd.1.2
        refine hΓ.cons ((hasType_strip g _ _).mp ?_)
        simp only [sub] at hp
        unfold isAtom at hp
        split at hp
        · rename_i sp2 n e2
          rw [e2]
          exact .atom (by simp [shapesOf, shapes, atomType, hg]) hp
        · simp at hp
      | node =>
        cases h
        exact hΓ
    · -- その他
      rename_i sp' l' as' _ _ _ _ _ _ _ e
      injection e with e0 e1 e2
      subst e0 e1 e2
      simp only at h
      split at h
      · cases h; exact hΓ
      · cases h; exact hΓ
      · cases h; exact hΓ
      · cases h; exact hΓ
      · obtain ⟨_, _, h⟩ := bind_ok h
        cases h; exact hΓ
      · obtain ⟨_, _, h⟩ := bind_ok h
        cases h; exact hΓ
      · split at h
        · exact call_ok g sigs θ _ _ _ _ _ h hp hΓ
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; exact hΓ
        · split at h
          · split at h
            · obtain ⟨_, _, h⟩ := bind_ok h
              cases h; exact hΓ
            · exact call_ok g sigs θ _ _ _ _ _ h hp hΓ
          · exact call_ok g sigs θ _ _ _ _ _ h hp hΓ

/-- 組み込みの形のゴールは、型の宣言の対象にならない。 -/
theorem post_builtin {g sigs l} {args : List Term} (hd : declOk g sigs = true)
    (hb : isBuiltin (.node none l (List.replicate args.length (.var 0))) = true) :
    ∀ s, findSig sigs l args.length = some s →
      Typed g s.ins (args.take s.ins.length) → Typed g s.outs (args.drop s.ins.length) := by
  intro s hs
  rw [findSig_builtin hd hs] at hb
  cases hb

theorem derives_post {g sigs P} (hd : declOk g sigs = true)
    (hP : ∀ c ∈ P, checkClause g sigs c = .ok ()) {h : Term} (d : Derives P h) :
    Post g sigs h.strip := by
  induction d with
  | @clause c ρ hc _ ih =>
    have ck := hP c hc
    unfold checkClause at ck
    cases hh : c.head with
    | var => rw [hh] at ck; cases ck
    | node sp l as =>
    rw [hh] at ck
    simp only at ck
    split at ck
    · cases ck
    rename_i hb
    cases hs : findSig sigs l as.length with
    | none => rw [hs] at ck; cases ck
    | some s =>
    rw [hs] at ck
    obtain ⟨Γ1, h1, ck⟩ := bind_ok ck
    obtain ⟨Γ2, h2, h3⟩ := bind_ok ck
    have hb' : isBuiltin (.node sp l as) = false := by simpa using hb
    have e : ((Term.node sp l as).sub ρ).strip = .node none l (as.map fun a => (a.sub ρ).strip) := by
      simp [sub, strip, Function.comp_def]
    rw [e, post_pred hb' none _ (by simp)]
    intro s' hs' hin
    have : s' = s := by
      rw [List.length_map, hs] at hs'
      exact (Option.some.inj hs').symm
    subst this
    rw [← List.map_take, typed_strip] at hin
    have e1 : EnvOk g ρ Γ1 := bindAll_sound h1 hin (by intro p hp; cases hp)
    have e2 : EnvOk g ρ Γ2 :=
      foldlM_inv (P := EnvOk g ρ) _ _ _
        (fun b hb a a' hf ha => flow_sound g sigs hd ρ b a a' hf (ih b hb) ha) h2 e1
    have har : s'.ins.length + s'.outs.length = as.length := by
      have := List.find?_some hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Sig.arity] at this
      exact this.2
    rw [← List.map_drop, typed_strip]
    exact typed_of_has (by simp; omega) (fun p hp => requireHas_ok (forM_ok h3 p hp)) e2
  | truth =>
    simp only [strip, List.map_nil, Post]
    exact post_builtin hd (by simp [isBuiltin, classify])
  | conj _ _ iha ihb =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact ⟨iha, ihb⟩
  | inl _ ih =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inl ih
  | inr _ ih =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inr ih
  | eq h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    rw [h]
  | neq =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact post_builtin (args := [_, _]) hd (by simp [isBuiltin, classify])
  | is _ h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact ⟨_, by rw [strip_strip]; exact h⟩
  | @cmp sp m f a b x y hm =>
    have : m = "_<_" ∨ m = "_>_" ∨ m = "_<=_" ∨ m = "_>=_" ∨ m = "_=:=_" ∨ m = "_=\\=_" := by
      unfold Prolog.compare? at hm
      split at hm <;> simp_all
    simp only [strip, List.map_cons, List.map_nil]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold Post
      exact post_builtin (args := [a.strip, b.strip]) hd
        (by simp [isBuiltin, classify, Prolog.compare?])
  | @isInt sp a n h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    unfold toInt? at h
    split at h
    · simpa [strip, toInt?] using Option.isSome_of_eq_some h
    · simp at h
  | @isAtom sp a h =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    unfold isAtom at h
    split at h
    · simpa [strip, isAtom] using h
    · simp at h
  | cut =>
    simp only [strip, List.map_nil, Post]
    exact post_builtin hd (by simp [isBuiltin, classify])
  | naf =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact post_builtin (args := [_]) hd (by simp [isBuiltin, classify])
  | same =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact post_builtin (args := [_, _]) hd (by simp [isBuiltin, classify])
  | iteThen _ _ ihc iht =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inl ⟨ihc, iht⟩
  | iteElse _ ih =>
    simp only [strip, List.map_cons, List.map_nil, Post]
    exact .inr ih
  | @extra t h =>
    cases t with
    | var => simp [strip, Post]
    | node sp l as =>
      cases l with
      | sym n =>
        simp only [isExtra, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq,
          List.not_mem_nil, or_false, Bool.and_eq_true, beq_iff_eq] at h
        have hb : isBuiltin (.node none (.sym n)
            (List.replicate (as.map strip).length (.var 0))) = true := by
          rcases h with (⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ |
            ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩) | ⟨rfl, hl⟩
          all_goals
            rcases as with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, r⟩⟩⟩⟩ <;>
              first
                | (simp at hl; done)
                | (simp [isBuiltin, classify, List.replicate_succ]; done)
                | (simp [isBuiltin, classify, List.replicate_succ] at hl ⊢; omega)
        have hi : n ≠ "integer" ∧ n ≠ "atom" := by
          constructor <;> intro e <;> subst e <;> simp at h
        simp only [strip]
        unfold Post
        split
        all_goals first
          | (intro s hs; injections; subst_vars; exact post_builtin hd hb s hs)
          | (exfalso; injections; try simp_all)
      | mix n =>
        match as, h with
        | [a, b], h =>
          simp only [isExtra, beq_iff_eq] at h
          subst h
          simp only [strip, List.map_cons, List.map_nil, Post]
          exact post_builtin (args := [_, _]) hd (by simp [isBuiltin, classify])
      | rule => simp [isExtra] at h
  | congr h _ ih => rw [← h]; exact ih

/-! ## まとめ -/

/-- すべての節が型検査を通っている。 -/
structure WellTyped (g : Grammar) (sigs : List Sig) (P : Prolog.Program) : Prop where
  decl : declOk g sigs = true
  clauses : ∀ c ∈ P, checkClause g sigs c = .ok ()

/-- 型の付いたプログラムで導けた述語は、入力が型に合えば、出力も型に合う。 -/
theorem call_sound {g sigs P sp l args s} (w : WellTyped g sigs P)
    (d : Derives P (.node sp l args)) (hb : isBuiltin (.node sp l args) = false)
    (hs : findSig sigs l args.length = some s)
    (hin : Typed g s.ins (args.take s.ins.length)) :
    Typed g s.outs (args.drop s.ins.length) := by
  have p := derives_post w.decl w.clauses d
  have e : (Term.node sp l args).strip = .node none l (args.map strip) := by simp [strip]
  rw [e, post_pred hb none _ (by simp)] at p
  have st : ∀ Ts (es : List Term), Typed g Ts (es.map strip) ↔ Typed g Ts es := by
    intro Ts es
    have := typed_strip g .var Ts es
    simpa only [Prolog.sub_var, List.map_id_fun', id_eq, show sub Term.var = id from
      funext Prolog.sub_var, List.map_id] using this
  have := p s (by simpa using hs) (by rw [← List.map_take, st]; exact hin)
  rwa [← List.map_drop, st] at this

/-- 型の付いた問い合わせが導ければ、検査で分かった型を、変数の値が持つ。 -/
theorem query_sound {g sigs P goal Γ} (w : WellTyped g sigs P)
    (ck : flow g sigs [] goal = .ok Γ) (θ : Nat → Term) (d : Derives P (goal.sub θ)) :
    EnvOk g θ Γ :=
  flow_sound g sigs w.decl θ goal [] Γ ck (derives_post w.decl w.clauses d)
    (by intro p hp; cases hp)

/-- 実行系が返した答えにも、`call_sound` が当てはまる。 -/
theorem answer_sound {g sigs P sp l args s} (w : WellTyped g sigs P)
    (nvars : Nat) (goal : Term) (limit fuel : Nat) (tracing : Bool) (vals : List Term)
    (h : Prolog.Event.answer (.node sp l args) vals false ∈
      (Prolog.solve P nvars goal limit fuel tracing).events)
    (hb : isBuiltin (.node sp l args) = false) (hs : findSig sigs l args.length = some s)
    (hin : Typed g s.ins (args.take s.ins.length)) :
    Typed g s.outs (args.drop s.ins.length) :=
  call_sound w (Prolog.solve_sound P nvars goal limit fuel tracing _ vals h) hb hs hin

end Union
