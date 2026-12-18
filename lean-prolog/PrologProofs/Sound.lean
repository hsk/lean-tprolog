import Prolog.Solve

/-!
# 健全性

`solve` の返す答えは、問い合わせを置き換えたもので、節と組み込みから導ける。
-/
namespace Prolog
open Term

/-- 論理の意味を与えない組み込み。`Derives` は無条件に認めるので、何も主張しない。 -/
def isExtra : Term → Bool
  | .node _ (.sym n) as =>
    (n, as.length) ∈ [("var", 1), ("nonvar", 1), ("findall", 3), ("write", 1), ("nl", 0),
      ("atomChars", 2), ("atomLength", 2), ("throw", 1), ("catch", 3), ("readFile", 2),
      ("writeFile", 2), ("appendFile", 2)] || n == "call" && !as.isEmpty
  | .node _ (.mix n) [_, _] => n == "_\\==_"
  | _ => false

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
  | same {sp a b} : a.strip = b.strip → Derives P (.node sp (.mix "_==_") [a, b])
  | iteThen {sp c t e} : Derives P c → Derives P t →
      Derives P (.node sp (.mix "when_then_else_") [c, t, e])
  /-- 条件が成り立たないことは主張しない。 -/
  | iteElse {sp c t e} : Derives P e → Derives P (.node sp (.mix "when_then_else_") [c, t, e])
  | extra {g} : isExtra g = true → Derives P g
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

theorem isExtra_sub (ρ : Nat → Term) (g : Term) (h : isExtra g = true) :
    isExtra (g.sub ρ) = true := by
  cases g with
  | var => simp [isExtra] at h
  | node sp l as =>
    cases l with
    | sym n => simpa [isExtra, sub] using h
    | mix n =>
      match as, h with
      | [a, b], h => simpa [isExtra, sub] using h
    | rule => simp [isExtra] at h

theorem ground_sub (ρ : Nat → Term) (t : Term) (h : t.ground = true) : t.sub ρ = t := by
  induction t using Term.induct' with
  | var n => simp [ground] at h
  | node sp l as ih =>
    simp only [ground, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
    simp only [sub, node.injEq, true_and]
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun a ha => ih a ha (h a ha)

theorem eval_sub_ground (t : Term) : ∀ n, eval t = some n → t.ground = true := by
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

/-- 導けるゴールは、変数をどう置き換えても導ける。 -/
theorem Derives.sub {P g} (τ : Nat → Term) (h : Derives P g) : Derives P (g.sub τ) := by
  induction h with
  | clause ρ hc _ ih =>
    rw [sub_sub]
    exact .clause _ hc fun b hb => by rw [← sub_sub]; exact ih b hb
  | truth => simp only [Term.sub, List.map_cons, List.map_nil]; exact .truth
  | conj _ _ a b => simp only [Term.sub, List.map_cons, List.map_nil]; exact .conj a b
  | inl _ a => simp only [Term.sub, List.map_cons, List.map_nil]; exact .inl a
  | inr _ a => simp only [Term.sub, List.map_cons, List.map_nil]; exact .inr a
  | eq h => simp only [Term.sub, List.map_cons, List.map_nil]; exact .eq (by rw [strip_sub, strip_sub, h])
  | neq ha hb h =>
    simp only [Term.sub, List.map_cons, List.map_nil]; rw [ground_sub τ _ ha, ground_sub τ _ hb]
    exact .neq ha hb h
  | @is sp a e n he h =>
    simp only [Term.sub, List.map_cons, List.map_nil]; rw [ground_sub τ e (eval_sub_ground _ _ he)]
    refine .is he ?_
    rw [strip_sub, h]
    exact ground_sub _ _ (by simp [int, strip, ground])
  | cmp hm hx hy hf =>
    simp only [Term.sub, List.map_cons, List.map_nil]; rw [ground_sub τ _ (eval_sub_ground _ _ hx), ground_sub τ _ (eval_sub_ground _ _ hy)]
    exact .cmp hm hx hy hf
  | @isInt sp a n h =>
    have ha : a.ground = true := by
      unfold toInt? at h
      split at h
      · simp [ground]
      · simp at h
    simp only [Term.sub, List.map_cons, List.map_nil]; rw [ground_sub τ _ ha]
    exact .isInt h
  | @isAtom sp a h =>
    have ha : a.ground = true := by
      unfold Prolog.isAtom at h
      split at h
      · simp [ground]
      · simp at h
    simp only [Term.sub, List.map_cons, List.map_nil]; rw [ground_sub τ _ ha]
    exact .isAtom h
  | cut => simp only [Term.sub, List.map_cons, List.map_nil]; exact .cut
  | naf => simp only [Term.sub, List.map_cons, List.map_nil]; exact .naf
  | same h => simp only [Term.sub, List.map_cons, List.map_nil]; exact .same (by rw [strip_sub, strip_sub, h])
  | iteThen _ _ a b => simp only [Term.sub, List.map_cons, List.map_nil]; exact .iteThen a b
  | iteElse _ a => simp only [Term.sub, List.map_cons, List.map_nil]; exact .iteElse a
  | extra h => exact .extra (isExtra_sub τ _ h)
  | congr h _ ih => exact .congr (by rw [strip_sub, strip_sub, h]) ih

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

/-! ## 機械の健全性

どの状態も「残りの仕事がすべて成り立てば、今の問い合わせは導ける」を保つ。
選択点も、再開した後の状態について同じことを保つ。`!` は選択点を捨てるだけなので、保たれる。
データベースを書き換えた後の答えについては、何も主張しない。 -/

theorem apply_node (θ : Subst) (sp l as) :
    θ.apply (.node sp l as) = .node sp l (as.map θ.apply) := by
  rw [apply_eq_sub]
  simp only [sub, node.injEq, true_and]
  exact List.map_congr_left fun a _ => (apply_eq_sub θ a).symm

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

theorem same_sound (a : Term) : ∀ b, a.same b = true → a.strip = b.strip := by
  induction a using Term.induct' with
  | var n => intro b h; cases b <;> simp_all [same, strip]
  | node sp l as ih =>
    intro b h
    cases b with
    | var => simp [same] at h
    | node sp' l' bs =>
      simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, hs⟩ := h
      simp only [strip, node.injEq, true_and]
      refine ⟨hl, ?_⟩
      clear hl
      induction as generalizing bs with
      | nil => cases bs <;> simp_all [same.sameList]
      | cons x xs ih2 =>
        cases bs with
        | nil => simp [same.sameList] at hs
        | cons y ys =>
          simp only [same.sameList, Bool.and_eq_true] at hs
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨ih x (by simp) y hs.1, ih2 (fun z hz => ih z (by simp [hz])) ys hs.2⟩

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
  | .ite c t e => ∃ sp, g = .node sp (.mix "when_then_else_") [c, t, e]
  | .same a b => ∃ sp, g = .node sp (.mix "_==_") [a, b]
  | .nsame _ _ | .isVar _ | .nonVar _ | .findall _ _ _ | .write _ | .nl
  | .atomChars _ _ | .atomLength _ _ => isExtra g = true
  | .falsity | .call => True

theorem classify_shape (g : Term) : Shape g (classify g) := by
  unfold classify
  split
  all_goals first
    | exact ⟨_, rfl⟩
    | trivial
    | (simp [Shape, isExtra]; done)
    | skip
  split
  all_goals first
    | exact ⟨_, rfl⟩
    | (simp [Shape, isExtra]; done)
    | skip
  · split
    · rename_i f hf
      exact ⟨_, _, hf, rfl⟩
    · trivial

def Sat (P : Program) (θ : Nat → Term) : Item → Prop
  | .goal _ t => Derives P (t.sub θ)
  | .cutTo _ => True
  | .fail => False
  | .collect _ => False
  | .exitCatch _ => True

/-- `items` がすべて成り立つ置き換えでは、`q` が導ける。 -/
def Cont (P : Program) (items : List Item) (q : Term) : Prop :=
  ∀ θ, (∀ i ∈ items, Sat P θ i) → Derives P (q.sub θ)

def AltOk (P : Program) (q : Term) : Alt → Prop
  | .resume items => Cont P items q
  | .clauses g cs rest => (∀ c ∈ cs, c ∈ P) ∧
      ∀ θ, Derives P (g.sub θ) → (∀ i ∈ rest, Sat P θ i) → Derives P (q.sub θ)
  | .collected _ _ rest => Cont P rest q
  | .catcher _ _ rest => Cont P rest q

def EventOk (P : Program) : Event → Prop
  | .answer q _ false => Derives P q
  | _ => True

structure Inv (P : Program) (m : Machine) : Prop where
  db : m.updated = false → ∀ c ∈ m.db, c ∈ P
  items : m.updated = false → Cont P m.items m.query
  stack : m.updated = false → ∀ cp ∈ m.stack, AltOk P cp.query cp.alt
  events : ∀ e ∈ m.events, EventOk P e

def StepOk (P : Program) : Step → Prop
  | .more m => Inv P m
  | .done m _ => Inv P m

theorem sat_apply (P : Program) (σ : Subst) (θ : Nat → Term) (i : Item) :
    Sat P θ (i.map σ.apply) ↔ Sat P (fun n => (σ.apply (.var n)).sub θ) i := by
  cases i with
  | goal b t => simp only [Item.map, Sat, apply_eq_sub σ t, sub_sub]
  | cutTo => rfl
  | fail => rfl
  | collect => rfl
  | exitCatch => rfl

/-- 単一化して置き換えた状態の正しさ。 -/
theorem cont_unify (P : Program) (fuel : Nat) (s t q : Term) (σ : Subst) (rest : List Item)
    (hu : unifyList fuel [(s, t)] = .ok σ)
    (h : ∀ θ : Nat → Term, (s.sub θ).strip = (t.sub θ).strip →
      (∀ i ∈ rest, Sat P θ i) → Derives P (q.sub θ)) :
    Cont P (rest.map (Item.map σ.apply)) (σ.apply q) := by
  intro θ hs
  have e : ∀ u, (σ.apply u).sub θ = u.sub (fun n => (σ.apply (.var n)).sub θ) := by
    intro u; rw [apply_eq_sub σ u, sub_sub]
  rw [e]
  refine h _ ?_ fun i hi => (sat_apply P σ θ i).mp (hs _ (List.mem_map_of_mem hi))
  have := unify_sound _ _ _ hu (s, t) (by simp)
  simp only at this
  rw [← e, ← e, strip_sub, this, ← strip_sub]

theorem inv_updated (P : Program) (m : Machine) (hu : m.updated = true)
    (he : ∀ e ∈ m.events, EventOk P e) : Inv P m := by
  refine ⟨?_, ?_, ?_, he⟩ <;> intro h <;> rw [hu] at h <;> simp at h

theorem tryClauses_inv (P : Program) (m : Machine) (g : Term) (rest : List Item)
    (cs : List Clause) (hdb : m.updated = false → ∀ c ∈ m.db, c ∈ P)
    (hcs : m.updated = false → ∀ c ∈ cs, c ∈ P)
    (hg : m.updated = false → ∀ θ, Derives P (g.sub θ) → (∀ i ∈ rest, Sat P θ i) →
      Derives P (m.query.sub θ))
    (hst : m.updated = false → ∀ cp ∈ m.stack, AltOk P cp.query cp.alt)
    (hev : ∀ e ∈ m.events, EventOk P e) :
    Inv P (Machine.backtrack.tryClauses m g rest cs) := by
  induction cs with
  | nil =>
    refine ⟨hdb, fun _ θ h => ?_, hst, hev⟩
    exact (h .fail (by simp [Machine.backtrack.tryClauses])).elim
  | cons c cs ih =>
    have ih := ih fun h d hd => hcs h d (List.mem_cons_of_mem _ hd)
    unfold Machine.backtrack.tryClauses
    split
    · simp only
      split
      · rename_i σ hu
        cases hupd : m.updated with
        | true => exact inv_updated P _ rfl hev
        | false =>
          refine ⟨fun _ => hdb hupd, fun _ => ?_, fun _ => ?_, hev⟩
          · refine cont_unify P _ _ _ _ _ _ hu fun θ he hs => ?_
            have key : ∀ t : Term, ((rename m.next (inputPos g) t).sub θ).strip =
                (t.sub (fun n => θ (m.next + n))).strip := by
              intro t
              rw [strip_sub, strip_rename, ← strip_sub, sub_sub]
              simp only [sub]
            have hc : c ∈ P := hcs hupd c (by simp)
            have body : ∀ b ∈ c.body, Derives P (b.sub fun n => θ (m.next + n)) := by
              intro b hb
              have := hs (.goal m.height (rename m.next (inputPos g) b))
                (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
              exact .congr (key b) this
            have head : Derives P (g.sub θ) :=
              .congr ((he.trans (key c.head)).symm) (.clause _ hc body)
            exact hg hupd θ head fun i hi => hs i (List.mem_append_right _ hi)
          · intro cp hcp
            simp only at hcp
            split at hcp
            · rcases List.mem_cons.mp hcp with rfl | hcp
              · exact ⟨fun d hd => hcs hupd d (List.mem_cons_of_mem _ hd), hg hupd⟩
              · exact hst hupd cp hcp
            · exact hst hupd cp hcp
      · exact ih
    · exact ih

theorem backtrack_ok (P : Program) (m : Machine) (hdb : m.updated = false → ∀ c ∈ m.db, c ∈ P)
    (hst : m.updated = false → ∀ cp ∈ m.stack, AltOk P cp.query cp.alt)
    (hev : ∀ e ∈ m.events, EventOk P e) (hit : m.updated = false → Cont P m.items m.query) :
    StepOk P m.backtrack := by
  unfold Machine.backtrack
  split
  · exact ⟨hdb, hit, hst, hev⟩
  · rename_i cp stack hs
    have hcp : m.updated = false → AltOk P cp.query cp.alt :=
      fun h => hst h cp (by rw [hs]; simp)
    have hrest : m.updated = false → ∀ c ∈ stack, AltOk P c.query c.alt :=
      fun h c hc => hst h c (by rw [hs]; exact List.mem_cons_of_mem _ hc)
    simp only
    split
    · rename_i items ha
      exact ⟨hdb, fun h => by have := hcp h; rw [ha] at this; exact this, hrest, hev⟩
    · rename_i g cs rest ha
      refine tryClauses_inv P _ g rest cs hdb (fun h => ?_) (fun h => ?_) hrest hev
      · have := hcp h; rw [ha] at this; exact this.1
      · have := hcp h; rw [ha] at this; exact this.2
    · refine ⟨hdb, fun h θ hs' => ?_, hrest, hev⟩
      exact absurd (hs' .fail (by simp)) (by simp [Sat])
    · rename_i barrier l rest ha
      refine ⟨hdb, fun h θ hs' => ?_, hrest, hev⟩
      have := hcp h; rw [ha] at this
      exact this θ fun i hi => hs' i (List.mem_cons_of_mem _ hi)

/-- 選択点とデータベースと出力が同じで、残りの仕事が正しい状態。 -/
theorem keep {P m} (inv : Inv P m) (items : List Item)
    (h : m.updated = false → Cont P items m.query) : Inv P { m with items } :=
  ⟨inv.db, h, inv.stack, inv.events⟩

theorem cutTo_inv {P m} (inv : Inv P m) (n : Nat) (items : List Item)
    (h : m.updated = false → Cont P items m.query) : Inv P { m.cutTo n with items } := by
  unfold Machine.cutTo
  split
  · exact ⟨inv.db, h, fun u cp hcp => inv.stack u cp (List.mem_of_mem_drop hcp), inv.events⟩
  · exact keep inv items h

theorem push_inv {P m} (inv : Inv P m) (alt : Alt) (items : List Item)
    (ha : m.updated = false → AltOk P m.query alt)
    (h : m.updated = false → Cont P items m.query) : Inv P { m.push alt with items } := by
  refine ⟨inv.db, h, fun u cp hcp => ?_, inv.events⟩
  rcases List.mem_cons.mp hcp with rfl | hcp
  · exact ha u
  · exact inv.stack u cp hcp

theorem unifyThen_ok {P m} (inv : Inv P m) (s t : Term) (rest : List Item)
    (h : m.updated = false → ∀ θ : Nat → Term, (s.sub θ).strip = (t.sub θ).strip →
      (∀ i ∈ rest, Sat P θ i) → Derives P (m.query.sub θ)) :
    StepOk P (m.unifyThen s t rest) := by
  unfold Machine.unifyThen
  split
  · rename_i σ hu
    cases hupd : m.updated with
    | true => exact inv_updated P _ rfl inv.events
    | false =>
      exact ⟨fun _ => inv.db hupd, fun _ => cont_unify P _ _ _ _ _ _ hu (h hupd),
        fun _ => inv.stack hupd, inv.events⟩
  · exact backtrack_ok P m inv.db inv.stack inv.events inv.items
  · exact inv


/-- 例外の巻き戻しでも、正しさは保たれる。 -/
theorem unwind_ok (P : Program) (ball : Term) (active : List Nat) :
    ∀ (stk : List Choice) (m : Machine),
      (m.updated = false → ∀ c ∈ m.db, c ∈ P) →
      (m.updated = false → Cont P m.items m.query) → (∀ e ∈ m.events, EventOk P e) →
      (m.updated = false → ∀ cp ∈ stk, AltOk P cp.query cp.alt) →
      StepOk P (m.unwind ball active stk) := by
  intro stk
  induction stk with
  | nil =>
    intro m hdb hit hev _
    exact ⟨hdb, hit, fun _ cp hcp => by simp at hcp, hev⟩
  | cons cp stack ih =>
    intro m hdb hit hev hst
    have hcp : m.updated = false → AltOk P cp.query cp.alt :=
      fun h => hst h cp (List.mem_cons_self ..)
    have hrest : m.updated = false → ∀ c ∈ stack, AltOk P c.query c.alt :=
      fun h c hc => hst h c (List.mem_cons_of_mem _ hc)
    unfold Machine.unwind
    simp only
    split
    · rename_i c r rest ha
      split
      · rename_i σ hσ
        refine ⟨hdb, fun h => ?_, fun u c hc => hrest u c hc, hev⟩
        have hk := hcp h
        rw [ha] at hk
        have hu : unifyList 100000 [(c, ball)] = .ok σ := by
          unfold unify at *
          split at hσ <;> first | exact hσ | cases hσ
        have := cont_unify P 100000 c ball cp.query σ rest hu
          (fun θ _ hs => hk θ hs)
        intro θ hs
        exact this θ fun i hi => hs i (List.mem_cons_of_mem _ hi)
      · exact ih _ hdb hit hev hrest
    · exact ih _ hdb hit hev hrest

theorem step_ok (P : Program) (limit : Nat) (m : Machine) (inv : Inv P m) :
    StepOk P (step limit m) := by
  unfold step
  split
  · -- 答え
    rename_i hi
    have ev : ∀ e ∈ Event.answer m.query m.vals m.updated :: m.events, EventOk P e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · cases hupd : m.updated with
        | true => exact True.intro
        | false =>
          have := inv.items hupd .var (by rw [hi]; simp)
          rwa [sub_var] at this
      · exact inv.events e he
    simp only
    split
    · exact ⟨inv.db, inv.items, inv.stack, ev⟩
    · exact backtrack_ok P _ inv.db inv.stack ev inv.items
  · exact backtrack_ok P m inv.db inv.stack inv.events inv.items
  · rename_i h rest hi
    refine keep inv rest fun u θ hs => inv.items u θ ?_
    rw [hi]
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact True.intro
    · exact hs i hm
  · rename_i h rest hi
    refine cutTo_inv inv h rest fun u θ hs => inv.items u θ ?_
    rw [hi]
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact True.intro
    · exact hs i hm
  · exact backtrack_ok P _ inv.db inv.stack inv.events inv.items
  · rename_i barrier g rest hi
    -- 先頭のゴールが導けるなら、残りだけで足りる
    have old : m.updated = false → ∀ θ : Nat → Term, Derives P (g.sub θ) →
        (∀ i ∈ rest, Sat P θ i) → Derives P (m.query.sub θ) := by
      intro u θ hg hr
      refine inv.items u θ ?_
      rw [hi]
      intro i hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hg
      · exact hr i hm
    have go : (m.updated = false → ∀ θ : Nat → Term, Derives P (g.sub θ)) →
        StepOk P (.more { m with items := rest }) :=
      fun d => keep inv rest fun u θ hr => old u θ (d u θ) hr
    have back : StepOk P m.backtrack := backtrack_ok P m inv.db inv.stack inv.events inv.items
    have shape := classify_shape g
    have extra : isExtra g = true → m.updated = false → ∀ θ : Nat → Term, Derives P (g.sub θ) :=
      fun h _ θ => .extra (isExtra_sub θ g h)
    simp only
    split <;> rename_i e <;> rw [e] at shape <;> simp only [Shape] at shape
    · obtain ⟨sp, rfl⟩ := shape
      exact go fun _ θ => by simp only [Term.sub, List.map_nil]; exact .truth
    · exact back
    · rename_i a b
      obtain ⟨sp, rfl⟩ := shape
      refine keep inv _ fun u θ hs => old u θ ?_ fun i hm => hs i (by simp [hm])
      simp only [Term.sub, List.map_cons, List.map_nil]
      exact .conj (hs (.goal barrier a) (by simp)) (hs (.goal barrier b) (by simp))
    · rename_i a b
      obtain ⟨sp, rfl⟩ := shape
      refine push_inv inv _ _ (fun u θ hs => ?_) fun u θ hs => ?_
      · refine old u θ ?_ fun i hm => hs i (by simp [hm])
        simp only [Term.sub, List.map_cons, List.map_nil]
        exact .inr (hs (.goal barrier b) (by simp))
      · refine old u θ ?_ fun i hm => hs i (by simp [hm])
        simp only [Term.sub, List.map_cons, List.map_nil]
        exact .inl (hs (.goal barrier a) (by simp))
    · rename_i a b
      obtain ⟨sp, rfl⟩ := shape
      refine unifyThen_ok inv a b rest fun u θ he hr => old u θ ?_ hr
      simp only [Term.sub, List.map_cons, List.map_nil]
      exact .eq he
    · rename_i a b
      obtain ⟨sp, rfl⟩ := shape
      split
      · rename_i hg
        simp only [Bool.and_eq_true] at hg
        split
        · exact back
        · rename_i hs
          refine go fun _ θ => ?_
          simp only [Term.sub, List.map_cons, List.map_nil, ground_sub θ a hg.1, ground_sub θ b hg.2]
          exact .neq hg.1 hg.2 fun c => hs (same_strip a b c)
      · exact inv
    · rename_i a ex
      obtain ⟨sp, rfl⟩ := shape
      split
      · rename_i n hn
        refine unifyThen_ok inv a (int n) rest fun u θ he hr => old u θ ?_ hr
        simp only [Term.sub, List.map_cons, List.map_nil, ground_sub θ ex (eval_sub_ground ex n hn)]
        rw [ground_sub θ (int n) (by simp [int, ground])] at he
        exact .is hn he
      · exact inv
    · rename_i f a b
      obtain ⟨sp, mm, hm, rfl⟩ := shape
      split
      · rename_i x y hx hy
        split
        · rename_i hf
          refine go fun _ θ => ?_
          simp only [Term.sub, List.map_cons, List.map_nil,
            ground_sub θ a (eval_sub_ground a x hx), ground_sub θ b (eval_sub_ground b y hy)]
          exact .cmp hm hx hy hf
        · exact back
      · exact inv
    · rename_i a
      obtain ⟨sp, rfl⟩ := shape
      split
      · rename_i hi'
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hi'
        have ha : a.ground = true := by
          unfold toInt? at hn
          split at hn
          · simp [ground]
          · simp at hn
        refine go fun _ θ => ?_
        simp only [Term.sub, List.map_cons, List.map_nil, ground_sub θ a ha]
        exact .isInt hn
      · exact back
    · rename_i a
      obtain ⟨sp, rfl⟩ := shape
      split
      · rename_i hi'
        have ha : a.ground = true := by
          unfold isAtom at hi'
          split at hi'
          · simp [ground]
          · simp at hi'
        refine go fun _ θ => ?_
        simp only [Term.sub, List.map_cons, List.map_nil, ground_sub θ a ha]
        exact .isAtom hi'
      · exact back
    · obtain ⟨sp, rfl⟩ := shape
      refine cutTo_inv inv barrier rest fun u θ hr => old u θ ?_ hr
      simp only [Term.sub, List.map_nil]
      exact .cut
    · rename_i a
      obtain ⟨sp, rfl⟩ := shape
      refine push_inv inv _ _ (fun u θ hr => old u θ ?_ hr) fun u θ hs => ?_
      · simp only [Term.sub, List.map_cons, List.map_nil]; exact .naf
      · exact (hs .fail (by simp)).elim
    · rename_i c t el
      obtain ⟨sp, rfl⟩ := shape
      refine push_inv inv _ _ (fun u θ hs => ?_) fun u θ hs => ?_
      · refine old u θ ?_ fun i hm => hs i (by simp [hm])
        simp only [Term.sub, List.map_cons, List.map_nil]
        exact .iteElse (hs (.goal barrier el) (by simp))
      · refine old u θ ?_ fun i hm => hs i (by simp [hm])
        simp only [Term.sub, List.map_cons, List.map_nil]
        exact .iteThen (hs (.goal (m.height + 1) c) (by simp)) (hs (.goal barrier t) (by simp))
    · rename_i a b
      obtain ⟨sp, rfl⟩ := shape
      split
      · rename_i hs
        refine go fun _ θ => ?_
        simp only [Term.sub, List.map_cons, List.map_nil]
        exact .same (by rw [strip_sub, strip_sub, same_sound a b hs])
      · exact back
    · split
      · exact back
      · exact go (extra shape)
    · split
      · exact go (extra shape)
      · exact back
    · split
      · exact back
      · exact go (extra shape)
    · -- findall
      refine ⟨inv.db, fun u θ hs => ?_, fun u cp hcp => ?_, inv.events⟩
      · exact (hs (.collect _) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).elim
      · rcases List.mem_cons.mp hcp with rfl | hcp
        · exact fun θ hr => old u θ (extra shape u θ) hr
        · exact inv.stack u cp hcp
    · exact ⟨inv.db, fun u θ hr => old u θ (extra shape u θ) hr, inv.stack,
        fun ev hev => by
          rcases List.mem_cons.mp hev with rfl | hev
          · exact True.intro
          · exact inv.events ev hev⟩
    · exact ⟨inv.db, fun u θ hr => old u θ (extra shape u θ) hr, inv.stack,
        fun ev hev => by
          rcases List.mem_cons.mp hev with rfl | hev
          · exact True.intro
          · exact inv.events ev hev⟩
    · split
      · exact unifyThen_ok inv _ _ rest fun u θ _ hr => old u θ (extra shape u θ) hr
      · split
        · exact unifyThen_ok inv _ _ rest fun u θ _ hr => old u θ (extra shape u θ) hr
        · exact inv
    · split
      · exact unifyThen_ok inv _ _ rest fun u θ _ hr => old u θ (extra shape u θ) hr
      · exact inv
    · -- 呼び出し
      split
      · exact inv
      · rename_i sp f more
        split
        · refine keep inv _ fun u θ hs => old u θ (.extra ?_) fun i hm => hs i (by simp [hm])
          simp [Term.sub, isExtra]
        · exact inv
      · split
        · exact inv
        · exact unwind_ok P _ _ _ m inv.db inv.items inv.events inv.stack
      · refine push_inv inv _ _ (fun u θ hs => ?_) fun u θ hs => ?_
        · exact old u θ (.extra (by simp [Term.sub, isExtra])) hs
        · exact old u θ (.extra (by simp [Term.sub, isExtra])) fun i hm => hs i (by simp [hm])
      · split
        · exact inv
        · split
          · exact unifyThen_ok inv _ _ rest fun u θ _ hr =>
              old u θ (.extra (by simp [Term.sub, isExtra])) hr
          · exact ⟨inv.db, inv.items, inv.stack, inv.events⟩
      · split <;> first
          | exact inv
          | (refine inv_updated P _ rfl fun ev hev => ?_
             rcases List.mem_cons.mp hev with rfl | hev
             · exact True.intro
             · exact inv.events ev hev)
      · split <;> first
          | exact inv
          | (refine inv_updated P _ rfl fun ev hev => ?_
             rcases List.mem_cons.mp hev with rfl | hev
             · exact True.intro
             · exact inv.events ev hev)
      · split
        · exact inv_updated P _ rfl inv.events
        · exact inv
      · split
        · exact inv_updated P _ rfl inv.events
        · exact inv
      · split
        · exact back
        · unfold Machine.unifyThen
          split
          · exact inv_updated P _ rfl inv.events
          · exact backtrack_ok P _ (fun u => by simp at u) (fun u => by simp at u) inv.events
              (fun u => by simp at u)
          · exact inv_updated P _ rfl inv.events
      · split
        · exact inv
        · have ev : ∀ ev ∈ (if m.tracing then { m with events := .trace m.height g :: m.events }
              else m).events, EventOk P ev := by
            intro ev hev
            split at hev
            · rcases List.mem_cons.mp hev with rfl | hev
              · exact True.intro
              · exact inv.events ev hev
            · exact inv.events ev hev
          have same : ∀ m' : Machine, m' = (if m.tracing then
              { m with events := .trace m.height g :: m.events } else m) →
              m'.db = m.db ∧ m'.query = m.query ∧ m'.stack = m.stack ∧ m'.updated = m.updated := by
            intro m' h; subst h; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨hd, hq, hs, hu⟩ := same _ rfl
          show Inv P _
          rw [hd]
          refine tryClauses_inv P _ g rest m.db (fun u => ?_) (fun u => ?_) (fun u => ?_)
            (fun u => ?_) ev
          · rw [hd]; exact inv.db (hu ▸ u)
          · exact inv.db (hu ▸ u)
          · rw [hq]; exact old (hu ▸ u)
          · rw [hs]; exact inv.stack (hu ▸ u)

theorem runSteps_ok (P : Program) (limit : Nat) : ∀ fuel m, Inv P m →
    ∀ e ∈ (runSteps limit fuel m).events, EventOk P e := by
  intro fuel
  induction fuel with
  | zero =>
    intro m inv e he
    exact inv.events e (by simpa [runSteps] using he)
  | succ fuel ih =>
    intro m inv e he
    have ok := step_ok P limit m inv
    unfold runSteps at he
    split at he
    · rename_i m' h
      rw [h] at ok
      exact ih m' ok e he
    · rename_i m' err h
      rw [h] at ok
      exact ok.events e (by simpa using he)

/-- データベースを書き換えずに出た答えは、節と組み込みから導ける。 -/
theorem solve_sound (P : Program) (nvars : Nat) (goal : Term) (limit fuel : Nat) (tracing : Bool)
    (q : Term) (vals : List Term)
    (h : Event.answer q vals false ∈ (solve P nvars goal limit fuel tracing).events) :
    Derives P q := by
  have inv : Inv P (initial P nvars goal tracing) := by
    refine ⟨fun _ c hc => hc, fun _ θ hs => ?_, fun _ cp hcp => ?_, fun e he => ?_⟩
    · exact hs (.goal 0 goal) (by simp [initial])
    · simp [initial] at hcp
    · simp [initial] at he
  exact runSteps_ok P limit fuel _ inv _ h

end Prolog
