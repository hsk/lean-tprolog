import MercuryProofs.Leaf
import PrologMercury.JumpRun

/-!
# Peano の繰り返しをまとめて進めることの正しさ

`jumpOK` が通った手続きで、`k` 回分をまとめて進めた答えは、1 段ずつ繰り返した答え（`Sem.solve`）と同じ。
まとめると燃料を使わないので、意味の方が先に打ち切ることはある（`Upto`）。
-/
namespace PrologMercury.JumpRun
open Sem Fast

/-! ## 関係 `Upto` と燃料 -/

theorem Upto.trans {a b c : Res α} (h : Upto a b) (h' : Upto b c) : Upto a c := by
  rcases h with ⟨n, rfl⟩ | ⟨s, p⟩
  · exact h'
  · refine .inr ⟨s, p.trans ?_⟩
    rcases h' with ⟨_, rfl⟩ | ⟨_, q⟩
    · exact List.prefix_refl _
    · exact q

theorem finish_mono {p : Proc} {r' r : Res (List V)} (h : Upto r' r) : Upto (Sem.finish p r') (Sem.finish p r) := by
  rcases h with ⟨_, rfl⟩ | ⟨s, pre⟩
  · exact Upto.refl _
  · obtain ⟨as', st'⟩ := r'
    obtain ⟨as, st⟩ := r
    simp only at s pre
    subst s
    simp only [Sem.finish, show ¬ (St.stop = St.cut) by simp, ite_false, true_or, ite_true]
    split
    · exact upto_nil _
    · split
      · cases as' with
        | nil => exact upto_nil _
        | cons a as' =>
          obtain ⟨t, rfl⟩ := pre
          exact Upto.refl _
      · exact .inr ⟨rfl, pre⟩

/-- 燃料を 1 つ増やしても、出た答えは変わらない。 -/
theorem solve_succ (ps : Array Proc) : ∀ n q v, Upto (Sem.solve ps n q v) (Sem.solve ps (n + 1) q v)
  | 0, _, _ => upto_nil _
  | n + 1, q, v => by
    rw [Sem.solve, Sem.solve]
    cases ps[q]? with
    | none => exact Upto.refl _
    | some p =>
      simp only
      split
      · exact Upto.refl _
      · exact finish_mono (clauses_upto (to := id) (solve_succ ps n) v (copyCs_refl _))

/-! ## `s` を重ねた項 -/

theorem addS_add (s : Nat) : ∀ a b v, addS s a (addS s b v) = addS s (a + b) v
  | 0, b, v => by simp [addS]
  | a + 1, b, v => by rw [Nat.succ_add]; simp only [addS, addS_add s a b v]

theorem addS_comm (s a b v) : addS s a (addS s b v) = addS s b (addS s a v) := by
  rw [addS_add, addS_add, Nat.add_comm]

theorem addS_nat (z s a n) : addS s a (natV z s n) = natV z s (a + n) := addS_add s a n _

theorem num_sound (z s : Nat) : ∀ v n, num z s v = some n → v = natV z s n := by
  intro v
  fun_induction num z s v with
  | case1 => intro n h; cases h; simp_all [natV, addS]
  | case2 => intro n h; cases h
  | case3 v ih =>
    intro n h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [ih m hm]; rfl
  | case4 => intro n h; cases h
  | case5 => intro n h; cases h

theorem matchP_patS (s : Nat) (σ : Env) (r : Nat) : ∀ n v, matchP σ (addS s n v) (patS s n (.bind r)) = some (σ.set r v)
  | 0, v => by simp [addS, patS, matchP]
  | n + 1, v => by simp [addS, patS, matchP, matchPs, matchP_patS s σ r n v]

theorem evalE_expS (s : Nat) (σ : Env) (r : Nat) : ∀ n, evalE σ (expS s n (.reg r)) = addS s n (σ r)
  | 0 => by simp [addS, expS, evalE]
  | n + 1 => by simp [addS, expS, evalE, evalE_expS s σ r n]

/-! ## 節の頭と、呼び出しの出力 -/

theorem head_step {s : Nat} {args : List V} {f reg : Nat → Nat} {w : Nat → V} : ∀ {ord : List Nat} {σ : Env},
    (ord.map reg).Nodup → (∀ i ∈ ord, args[i]? = some (addS s (f i) (w i))) →
    ∃ τ, headMatch args (ord.map fun i => (i, patS s (f i) (.bind (reg i)))) σ = some τ ∧
      (∀ i ∈ ord, τ (reg i) = w i) ∧ ∀ r, r ∉ ord.map reg → τ r = σ r
  | [], σ, _, _ => ⟨σ, by simp [headMatch], by simp, by simp⟩
  | i :: ord, σ, nd, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨τ, e, h1, h2⟩ := head_step (σ := σ.set (reg i) (w i)) nd.2 (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨τ, ?_, ?_, ?_⟩
    · simp only [List.map_cons, headMatch, h i (by simp), matchP_patS, Option.bind_some, e]
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · rw [h2 _ nd.1]; simp [Env.set]
      · exact h1 k hk
    · intro r hr
      simp only [List.map_cons, List.mem_cons, not_or] at hr
      rw [h2 r hr.2]; simp [Env.set, hr.1]

theorem binds_step : ∀ {rs : List Nat} {os : List V} {σ : Env}, rs.Nodup →
    ∃ τ, matchPs σ os (rs.map .bind) = some τ ∧
      (∀ l, l < rs.length → τ (rs.getD l 0) = os.getD l default) ∧ ∀ r, r ∉ rs → τ r = σ r
  | [], os, σ, _ => ⟨σ, by simp [matchPs], by simp, by simp⟩
  | r :: rs, os, σ, nd => by
    simp only [List.nodup_cons] at nd
    obtain ⟨τ, e, h1, h2⟩ := binds_step (os := os.tail) (σ := σ.set r (os.headD default)) nd.2
    refine ⟨τ, by simp only [List.map_cons, matchPs, matchP, Option.bind_some, e], ?_, ?_⟩
    · intro l hl
      cases l with
      | zero => simp only [List.getD_cons_zero]; rw [h2 _ nd.1]; cases os <;> simp [Env.set]
      | succ l =>
        simp only [List.getD_cons_succ]
        rw [h1 l (by simpa using hl)]
        cases os <;> simp
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      rw [h2 x hx.2]; simp [Env.set, hx.1]

/-! ## 合う節は 1 つだけ -/

theorem chain_only {f : α → Res β} : ∀ {cs : List α} {k : Nat} {c : α}, cs[k]? = some c →
    (∀ (i : Nat) (c' : α), i ≠ k → cs[i]? = some c' → f c' = ⟨[], .done⟩) → chain f cs .done = f c
  | [], _, _, h, _ => by simp at h
  | a :: cs, 0, c, h, n => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have : chain f cs .done = ⟨[], .done⟩ := chain_none fun x hx => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      exact n (i + 1) x (by omega) (by simpa using hi)
    simp only [chain, this, List.append_nil]
    generalize f a = r
    obtain ⟨as, st⟩ := r
    cases st <;> rfl
  | a :: cs, k + 1, c, h, n => by
    have ih := chain_only (f := f) (cs := cs) (k := k) (c := c) (by simpa using h)
      (fun i c' ne hi => n (i + 1) c' (by omega) (by simpa using hi))
    simp only [chain, n 0 a (by omega) (by simp), ih, List.nil_append]

theorem solve_only {ps : Array Proc} {live} (cert : certB ps live = true) {q p} (hp : ps[q]? = some p)
    (ex : p.excl = true) (nu : p.uniq = false) (nf : p.first = false) (nb : p.bad = none) {c} (hc : c ∈ p.clauses.toList)
    {args σ} (hm : headMatch args c.head.toList (fun _ => default) = some σ) (m : Nat) :
    let r := clause (Sem.solve ps m) args c
    Sem.solve ps (m + 1) q args = ⟨r.ans, if r.st = .cut then .done else r.st⟩ := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
  have only : chain (clause (Sem.solve ps m) args) p.clauses.toList .done = clause (Sem.solve ps m) args c := by
    refine chain_only hk fun i c' ne hi => clause_nohead ?_
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · rcases excl_sound cert hp ex (orderedPairs_idx l hi hk) args with h | h
      · exact h
      · rw [hm] at h; cases h
    · rcases excl_sound cert hp ex (orderedPairs_idx l hk hi) args with h | h
      · rw [hm] at h; cases h
      · exact h
  simp only [Sem.solve, hp, nb, Option.isSome_none, Bool.false_eq_true, ite_false, only, Sem.finish, nu, nf]

/-! ## 1 回分 -/

/-- 続きが、上から押さえる側の答えごとにちょうど 1 つ答えるなら、並び全体も答えごとの写し。 -/
theorem chain_to {f' : α → Res β} {R W : Res α} {out : β → γ} {g : α → γ} (h : Upto R W)
    (H : ∀ o ∈ W.ans, ∃ τ, Upto (f' o) ⟨[τ], .done⟩ ∧ out τ = g o) :
    Upto ⟨(chain f' R.ans R.st).ans.map out, (chain f' R.ans R.st).st⟩ ⟨W.ans.map g, W.st⟩ := by
  classical
  let f (o : α) : Res β := if h : o ∈ W.ans then ⟨[Classical.choose (H o h)], .done⟩ else f' o
  have u : Upto (chain f' R.ans R.st) (chain f W.ans W.st) := by
    refine chain_upto (fun o => ?_) h
    simp only [f]
    split
    · rename_i m; exact (Classical.choose_spec (H o m)).1
    · exact Upto.refl _
  have e : ∀ as : List α, (∀ o ∈ as, o ∈ W.ans) →
      (chain f as W.st).ans.map out = as.map g ∧ (chain f as W.st).st = W.st := by
    intro as
    induction as with
    | nil => intro _; simp [chain]
    | cons o as ih =>
      intro hm
      have m := hm o (by simp)
      have ih := ih fun o ho => hm o (List.mem_cons_of_mem _ ho)
      have fo : f o = ⟨[Classical.choose (H o m)], .done⟩ := by simp only [f, m, dite_true]
      simp only [chain, fo, List.cons_append, List.nil_append, List.map_cons, ih.1, ih.2, (Classical.choose_spec (H o m)).2, and_self]
  have u := u.map out
  rw [(e W.ans fun _ h => h).1, (e W.ans fun _ h => h).2] at u
  exact u

/-- 入力の並び: 入力 `i` は `w i` に `s` を `k * f i` 個付けたもの。 -/
def ins (s : Nat) (j : Jump) (f : Nat → Nat) (k : Nat) (w : Nat → V) : List V :=
  (List.range j.nin).map fun i => addS s (k * f i) (w i)

/-- `k` 回分の出力。`am l` は、出力 `l` の 1 回分の増え方。 -/
def grown (s : Nat) (j : Jump) (am : Nat → Nat) (k : Nat) (o : List V) : List V :=
  (List.range j.nout).map fun l => addS s (k * am l) (o.getD l default)

/-- 増え方 `am` が、入力の値 `w` と合っている。 -/
def AmOK (z s : Nat) (j : Jump) (w : Nat → V) (am : Nat → Nat) : Prop :=
  ∀ l, l < j.nout → match j.out l with
    | .const d => am l = d
    | .input i => w i = natV z s (am l)

/-- 入力の値を足す出力は、数でなければならない。 -/
def NumOut (z s : Nat) (j : Jump) (W : Res (List V)) : Prop :=
  ∀ o ∈ W.ans, ∀ l, l < j.nout → ∀ i, j.out l = .input i → ∃ n, o.getD l default = natV z s n

/-- 手続き `q` は足し算。 -/
def Adds (z s : Nat) (ps : Array Proc) (q : Nat) : Prop :=
  ∀ m u v, Upto (Sem.solve ps m q [natV z s u, natV z s v]) ⟨[[natV z s (u + v)]], .done⟩

/-- 足す入力は、繰り返しで変わらない。 -/
theorem input_keep {s : Nat} {ps : Array Proc} {adder : Nat → Bool} {pid : Nat} {j : Jump}
    (ok : jumpOK s ps adder pid j = true) :
    ∀ l, l < j.nout → ∀ i, j.out l = .input i → i < j.nin ∧ j.pe i = 0 ∧ j.gr i = 0 := by
  intro l hl i e
  simp only [jumpOK] at ok
  split at ok
  case h_2 => cases ok
  simp only [Bool.and_eq_true, List.any_eq_true] at ok
  obtain ⟨_, c, _, sc⟩ := ok
  simp only [stepOK] at sc
  split at sc
  case h_2 => cases sc
  simp only [Bool.and_eq_true] at sc
  have hr := sc.2
  unfold restOK at hr
  split at hr
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hr
    have := hr.1 l hl
    simp [e] at this
  · split at hr
    case h_2 => cases hr
    rename_i i' r ej _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have n1 : j.nout = 1 := by simp [Jump.nout, ej]
    have l0 : l = 0 := by omega
    subst l0
    have : i' = i := by simpa [Jump.out, ej] using e
    subst this
    exact ⟨hr.1.1.1.1.2, hr.1.1.1.2, hr.1.1.2⟩
  · cases hr

section
variable {z s : Nat} {ps : Array Proc} {live : List Meet} (cert : certB ps live = true)
  {adder : Nat → Bool} (had : ∀ q, adder q = true → Adds z s ps q) {pid : Nat} {j : Jump} (ok : jumpOK s ps adder pid j = true)
include cert had ok

theorem one_step {m : Nat} {w : Nat → V} {am : Nat → Nat} (ha : AmOK z s j w am) {W : Res (List V)} (hW : NumOut z s j W)
    (nc : W.st ≠ .cut) (h : Upto (Sem.solve ps m pid (ins s j j.gr 1 w)) W) :
    Upto (Sem.solve ps (m + 1) pid (ins s j j.pe 1 w)) ⟨W.ans.map (grown s j am 1), W.st⟩ := by
  simp only [jumpOK] at ok
  split at ok
  case h_2 => cases ok
  rename_i p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, ex⟩, nu⟩, nf⟩, nb⟩, _⟩, _⟩, c, hc, sc⟩ := ok
  simp only [stepOK] at sc
  split at sc
  case h_2 => cases sc
  rename_i q is os rest eb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem] at sc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hh⟩, hi⟩, ho⟩, hl⟩, nd⟩, ord1⟩, ord2⟩, hr⟩ := sc
  generalize c.head.toList.map (·.1) = ord at *
  generalize os.toList.map bound = rs at *
  generalize regOf s c = reg at *
  obtain ⟨nd1, nd2, dis⟩ := List.nodup_append.1 nd
  -- 頭
  obtain ⟨σ, hm, hσ, _⟩ := head_step (s := s) (args := ins s j j.pe 1 w) (f := j.pe) (reg := reg) (w := w)
    (ord := ord) (σ := fun _ => default) nd1 (fun i hi => by
      simp [ins, List.getElem?_range (ord2 i hi)])
  rw [← hh] at hm
  have hargs : is.toList.map (evalE σ) = ins s j j.gr 1 w := by
    rw [hi, ins, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, evalE_expS, Nat.one_mul]
    rw [hσ i (ord1 i (List.mem_range.1 hi))]
  have e := solve_only cert hp ex nu nf nb hc hm m
  simp only at e
  rw [e]
  -- 本体
  have cl : clause (Sem.solve ps m) (ins s j j.pe 1 w) c =
      let b := chain (fun os => match matchPs σ os (rs.map .bind) with
          | some τ => body (Sem.solve ps m) rest τ
          | none => ⟨[], .done⟩) (Sem.solve ps m q (ins s j j.gr 1 w)).ans (Sem.solve ps m q (ins s j j.gr 1 w)).st
      ⟨b.ans.map fun τ => c.outs.toList.map (evalE τ), b.st⟩ := by
    simp only [clause, hm, eb, body, hargs, ho]
    rfl
  have u : Upto (clause (Sem.solve ps m) (ins s j j.pe 1 w) c) ⟨W.ans.map (grown s j am 1), W.st⟩ := by
    rw [cl]
    refine chain_to h fun o hoW => ?_
    obtain ⟨τ, hτ, t1, t2⟩ := binds_step (os := o) (σ := σ) nd2
    simp only [hτ]
    unfold restOK at hr
    split at hr
    · -- 呼んだ結果に `s` を付ける
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hr
      refine ⟨τ, by simp only [body]; exact Upto.refl _, ?_⟩
      rw [hr.2, grown, List.map_map]
      refine List.map_congr_left fun l hl' => ?_
      have hl' := List.mem_range.1 hl'
      simp only [Function.comp, evalE_expS, Nat.one_mul]
      rw [t1 l (by omega)]
      have a := hr.1 l hl'
      have b := ha l hl'
      cases ho' : j.out l with
      | input i => simp [ho'] at a
      | const d => simp only [ho'] at b; simp only [amount, ho', b]
    · -- 呼んだ結果に、入力を足す
      rename_i q' a b t
      split at hr
      case h_2 => cases hr
      rename_i i r ej
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨hq, hin⟩, _⟩, _⟩, hab⟩, hout⟩ := hr
      have n1 : j.nout = 1 := by simp [Jump.nout, ej]
      have o0 : j.out 0 = .input i := by simp [Jump.out, ej]
      obtain ⟨y, hy⟩ := hW o hoW 0 (by omega) i o0
      have hx := ha 0 (by omega)
      simp only [o0] at hx
      have tr : τ r = natV z s y := by rw [← hy]; exact t1 0 (by simp)
      have hio := ord1 i hin
      have ti : τ (reg i) = natV z s (am 0) := by
        rw [t2, hσ i hio, hx]
        intro hx
        exact dis _ (List.mem_map_of_mem hio) _ hx rfl
      have ad : Upto (Sem.solve ps m q' [τ a, τ b]) ⟨[[natV z s (am 0 + y)]], .done⟩ := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [tr, ti, Nat.add_comm]; exact had q' hq m y (am 0)
        · rw [tr, ti]; exact had q' hq m (am 0) y
      refine ⟨τ.set t (natV z s (am 0 + y)), ?_, ?_⟩
      · simp only [body, List.map_cons, List.map_nil, evalE]
        have := chain_upto (f := fun os => match matchPs τ os [Pat.bind t] with
          | some τ => (⟨[τ], .done⟩ : Res Env)
          | none => ⟨[], .done⟩) (fun _ => Upto.refl _) ad
        simpa only [chain, matchPs, matchP, List.headD_cons, Option.bind_some, List.append_nil] using this
      · rw [hout, grown, n1]
        simp only [List.map_cons, List.map_nil, evalE, Env.set, ite_true, List.range_one, Nat.one_mul, hy, addS_nat]
    · cases hr
  -- `!` はない
  rcases u with ⟨n, e'⟩ | ⟨st, pre⟩
  · rw [e']; simp only [nc, ite_false]; exact Upto.refl _
  · exact .inr ⟨by simp [st], pre⟩

/-- `k + 1` 回分。 -/
theorem many_steps : ∀ (k m : Nat) {w : Nat → V} {am : Nat → Nat}, AmOK z s j w am →
    ∀ {W : Res (List V)}, NumOut z s j W → W.st ≠ .cut →
      Upto (Sem.solve ps m pid (ins s j j.gr (k + 1) w)) W →
      Upto (Sem.solve ps m pid (ins s j j.pe (k + 1) w)) ⟨W.ans.map (grown s j am (k + 1)), W.st⟩
  | _, 0, _, _, _, _, _, _, _ => upto_nil _
  | 0, m + 1, w, am, ha, W, hW, nc, h => one_step cert had ok ha hW nc (Upto.trans (solve_succ ps m _ _) h)
  | k + 1, m + 1, w, am, ha, W, hW, nc, h => by
    -- 1 回分の前後の入力
    have e1 : ins s j j.pe (k + 1 + 1) w = ins s j j.pe 1 fun i => addS s ((k + 1) * j.pe i) (w i) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [addS_add]; congr 1; rw [Nat.succ_mul (k + 1)]; omega
    have e2 : ins s j j.gr 1 (fun i => addS s ((k + 1) * j.pe i) (w i)) =
        ins s j j.pe (k + 1) fun i => addS s (j.gr i) (w i) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Nat.one_mul]; exact addS_comm ..
    have e3 : ins s j j.gr (k + 1) (fun i => addS s (j.gr i) (w i)) = ins s j j.gr (k + 1 + 1) w := by
      refine List.map_congr_left fun i _ => ?_
      simp only [addS_add]; congr 1; rw [Nat.succ_mul (k + 1)]
    -- 足す入力は変わらない
    have keep : ∀ l, l < j.nout → ∀ i, j.out l = .input i → j.pe i = 0 ∧ j.gr i = 0 := fun l hl i e => (input_keep ok l hl i e).2
    have ha1 : AmOK z s j (fun i => addS s (j.gr i) (w i)) am := by
      intro l hl
      have := ha l hl
      split
      · rename_i e; simpa only [e] using this
      · rename_i i e
        simp only [e] at this
        simp only [(keep l hl i e).2, addS, this]
    have ha2 : AmOK z s j (fun i => addS s ((k + 1) * j.pe i) (w i)) am := by
      intro l hl
      have := ha l hl
      split
      · rename_i e; simpa only [e] using this
      · rename_i i e
        simp only [e] at this
        simp only [(keep l hl i e).1, Nat.mul_zero, addS, this]
    have ih := many_steps k m ha1 hW nc (by rw [e3]; exact Upto.trans (solve_succ ps m _ _) h)
    rw [← e2] at ih
    have hW' : NumOut z s j ⟨W.ans.map (grown s j am (k + 1)), W.st⟩ := by
      intro o ho l hl i e
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      obtain ⟨n, hn⟩ := hW o' ho' l hl i e
      exact ⟨(k + 1) * am l + n, by rw [grown_getD hl, hn, addS_nat]⟩
    have r := one_step cert had ok ha2 hW' nc ih
    rw [e1]
    have eg : (W.ans.map (grown s j am (k + 1))).map (grown s j am 1) = W.ans.map (grown s j am (k + 1 + 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun o _ => List.map_congr_left fun l hl => ?_
      rw [grown_getD (List.mem_range.1 hl), addS_add]
      congr 1; rw [Nat.succ_mul (k + 1)]; omega
    simp only [eg] at r
    exact r
where
  grown_getD {am : Nat → Nat} {k l : Nat} {o : List V} (h : l < j.nout) :
      (grown s j am k o).getD l default = addS s (k * am l) (o.getD l default) := by
    simp [grown, List.getD_eq_getElem?_getD, List.getElem?_range h]

end

/-! ## 足し算 -/

theorem base_step {z a : Nat} {ps : Array Proc} {live} (cert : certB ps live = true) {q p} (hp : ps[q]? = some p)
    (ex : p.excl = true) (nu : p.uniq = false) (nf : p.first = false) (nb : p.bad = none) {c} (hc : c ∈ p.clauses.toList)
    (hb : baseOK z a c = true) {args : List V} {y : V} (h0 : args[a]? = some (.mk z #[])) (h1 : args[1 - a]? = some y) :
    ∀ m, Upto (Sem.solve ps m q args) ⟨[[y]], .done⟩
  | 0 => upto_nil _
  | m + 1 => by
    simp only [baseOK] at hb
    split at hb
    case h_2 => cases hb
    rename_i r eo
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, decide_eq_true_eq] at hb
    obtain ⟨eb, hh⟩ := hb
    have hm : headMatch args c.head.toList (fun _ => default) = some (Env.set (fun _ => default) r y) := by
      rcases hh with hh | hh <;> simp [hh, headMatch, h0, h1, matchP, matchPs]
    have e := solve_only cert hp ex nu nf nb hc hm m
    simp only [clause, hm, eb, body, eo, List.map_cons, List.map_nil, evalE, Env.set, ite_true] at e
    rw [e]; exact Upto.refl _

theorem adds {z s : Nat} {ps : Array Proc} {live} (cert : certB ps live = true) {q} (h : adderOK z s ps q = true) :
    Adds z s ps q := by
  intro m u v
  simp only [adderOK, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨a, ha, ok, hb⟩ := h
  split at hb
  case h_2 => cases hb
  rename_i p hp
  simp only [List.any_eq_true] at hb
  obtain ⟨c, hc, hb⟩ := hb
  have ok' := ok
  simp only [jumpOK, hp, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨_, ex⟩, nu⟩, nf⟩, nb⟩, _⟩, _⟩, _⟩ := ok'
  have many (k m : Nat) {w : Nat → V} {y : Nat}
      (h : Upto (Sem.solve ps m q (ins s (addJump a) (addJump a).gr (k + 1) w)) ⟨[[natV z s y]], .done⟩) :=
    many_steps cert (adder := fun _ => false) (z := z) (by simp) ok k m (w := w) (am := fun _ => 1)
      (by intro l hl
          have : l = 0 := by simp only [Jump.nout, addJump] at hl; simp at hl; omega
          subst this; simp [Jump.out, addJump])
      (W := ⟨[[natV z s y]], .done⟩)
      (by intro o _ l hl i e
          have : l = 0 := by simp only [Jump.nout, addJump] at hl; simp at hl; omega
          subst this; simp [Jump.out, addJump] at e)
      (by simp) h
  have base := fun {args y} => base_step (args := args) (y := y) cert hp ex nu nf nb hc hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · cases u with
    | zero => rw [Nat.zero_add]; exact base (by simp [natV, addS]) (by simp) m
    | succ k =>
      rw [show natV z s (k + 1 + v) = .mk s #[natV z s (k + v)] by rw [Nat.succ_add]; rfl]
      have := many k m (w := fun i => if i = 0 then natV z s 0 else natV z s v) (y := v) (by
        refine base ?_ ?_ m <;> simp [ins, addJump, Jump.nin, Jump.gr, List.range_succ, natV, addS])
      simpa [ins, grown, addJump, Jump.nin, Jump.nout, Jump.pe, List.range_succ, addS_nat, addS] using this
  · cases v with
    | zero => exact base (by simp [natV, addS]) (by simp) m
    | succ k =>
      rw [show natV z s (u + (k + 1)) = .mk s #[natV z s (u + k)] from rfl]
      have := many k m (w := fun i => if i = 1 then natV z s 0 else natV z s u) (y := u) (by
        refine base ?_ ?_ m <;> simp [ins, addJump, Jump.nin, Jump.gr, List.range_succ, natV, addS])
      simpa [ins, grown, addJump, Jump.nin, Jump.nout, Jump.pe, List.range_succ, addS_nat, addS, Nat.add_comm] using this

/-! ## 入口 -/

theorem times_le {j : Jump} {n : Nat → Nat} {i : Nat} (hi : i < j.nin) (hp : 0 < j.pe i) : times j n * j.pe i ≤ n i := by
  have m : n i / j.pe i ∈ ((List.range j.nin).filter fun i => decide (0 < j.pe i)).map fun i => n i / j.pe i :=
    List.mem_map.2 ⟨i, by simp [hi, hp], rfl⟩
  have : times j n ≤ n i / j.pe i := by
    unfold times
    generalize ((List.range j.nin).filter fun i => decide (0 < j.pe i)).map (fun i => n i / j.pe i) = ms at m
    cases h : ms.min? with
    | none => simp
    | some a => exact (List.min?_eq_some_iff.1 h).2 _ m
  exact (Nat.le_div_iff_mul_le hp).1 this

/-- **まとめて進めた答えは、1 段ずつ繰り返した答えと同じ。** `direct` は、意味を上から押さえる実行なら何でもよい。 -/
theorem run_sound {z s : Nat} {ps : Array Proc} {live} (cert : certB ps live = true) {pid : Nat} {j : Jump}
    (ok : jumpOK s ps (adderOK z s ps) pid j = true) {m : Nat} {direct : List V → Res (List V)}
    (hD : ∀ v, Upto (Sem.solve ps m pid v) (direct v))
    (one : ∀ v o l, (direct v).ans = o :: l → l = [] ∧ (direct v).st = .done) (nc : ∀ v, (direct v).st ≠ .cut)
    (args : List V) : Upto (Sem.solve ps m pid args) (run z s j direct args) := by
  simp only [run]
  split
  case isFalse => exact hD args
  rename_i hc
  split
  case isFalse => exact hD args
  rename_i hk
  obtain ⟨len, nums⟩ := hc
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at nums
  obtain ⟨n, hn'⟩ : ∃ n : Nat → Nat, ∀ i, (num z s (args.getD i default)).getD 0 = n i := ⟨_, fun _ => rfl⟩
  simp only [hn'] at hk ⊢
  generalize hkk : times j n = k at *
  have isnum : ∀ i, i < j.nin → j.need i = true → args.getD i default = natV z s (n i) := by
    intro i hi hne
    rcases nums i hi with h | h
    · rw [hne] at h; cases h
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      rw [← hn' i, hx]; exact num_sound z s _ _ hx
  have excl0 : ∀ i, i < j.nin → 0 < j.pe i → j.gr i = 0 := by
    intro i hi h
    have ok := ok
    simp only [jumpOK] at ok
    split at ok
    case h_2 => cases ok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok.1.1.2 i hi with h' | h'
    · omega
    · exact h'
  -- はがした残り
  let w (i : Nat) : V := if 0 < j.pe i then natV z s (n i - k * j.pe i) else args.getD i default
  have eargs : args = ins s j j.pe k w := by
    refine List.ext_getElem (by simp [ins, len]) fun i h1 h2 => ?_
    have hi : i < j.nin := by omega
    have ea : args.getD i default = args[i] := by simp [List.getD_eq_getElem?_getD, h1]
    simp only [ins, List.getElem_map, List.getElem_range, w]
    split
    · rename_i h
      have le := times_le (n := n) hi h
      rw [hkk] at le
      rw [addS_nat, Nat.add_sub_cancel' le, ← ea]
      exact isnum i hi (by simp [Jump.need, h])
    · rename_i h
      rw [show j.pe i = 0 by omega, Nat.mul_zero, addS, ea]
  have enext : ((List.range j.nin).map fun i =>
        if 0 < j.pe i then natV z s (n i - k * j.pe i)
        else if 0 < j.gr i then natV z s (n i + k * j.gr i)
        else args.getD i default) = ins s j j.gr k w := by
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [w]
    split
    · rename_i h; rw [excl0 i hi h, Nat.mul_zero, addS]
    · split
      · rename_i h; rw [isnum i hi (by simp [Jump.need, h]), addS_nat, Nat.add_comm]
      · rename_i h; rw [show j.gr i = 0 by omega, Nat.mul_zero, addS]
  rw [enext]
  have ham : AmOK z s j w (amount j n) := by
    intro l hl
    split
    · rename_i d e; simp only [amount, e]
    · rename_i i e
      obtain ⟨hi, p0, _⟩ := input_keep ok l hl i e
      have : JOut.input i ∈ j.outs.toList := by
        rw [← e, Jump.out, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem _
      have nd : j.need i = true := by
        simp only [Jump.need, Bool.or_eq_true]; exact .inr (List.contains_iff_mem.2 this)
      simp only [amount, e, w, p0, Nat.lt_irrefl, ite_false]
      exact isnum i hi nd
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have main := fun hW => many_steps cert (fun q h => adds cert h) ok k' m ham (W := direct (ins s j j.gr (k' + 1) w)) hW
    (nc _) (hD _)
  rw [← eargs] at main
  split
  · rename_i e
    have := main (by intro o ho; rw [e] at ho; cases ho)
    rw [e, List.map_nil, ← e] at this
    exact this
  · rename_i o l e
    obtain ⟨rfl, sd⟩ := one _ _ _ e
    split
    case isFalse => exact hD args
    rename_i hall
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hall
    have := main (by
      intro o' ho' l hl i ei
      rw [e] at ho'
      have : o' = o := by simpa using ho'
      subst this
      rcases hall l hl with h | h
      · rw [ei] at h; cases h
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
        exact ⟨x, num_sound z s _ _ hx⟩)
    rw [e, sd] at this
    have eg : grown s j (amount j n) (k' + 1) o = (List.range j.nout).map fun l =>
        if j.out l = .const 0 then o.getD l default
        else natV z s ((num z s (o.getD l default)).getD 0 + (k' + 1) * amount j n l) := by
      refine List.map_congr_left fun l hl => ?_
      split
      · rename_i h0; simp only [amount, h0, Nat.mul_zero, addS]
      · rename_i h0
        rcases hall l (List.mem_range.1 hl) with h | h
        · exact absurd h h0
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
          rw [hx, num_sound z s _ _ hx, addS_nat, Option.getD_some, Nat.add_comm]
    rw [← eg]
    exact this

/-! ## 手続きの表の全体 -/

/-- 番号に書き込んだものを消した版。 -/
def flat (z s : Nat) (ps : Array Proc) (js : Nat → Option Jump) : Nat → Callee
  | 0, _, _ => ⟨[], .stop⟩
  | n + 1, q, args => match ps[q]? with
    | none => ⟨[], .stop⟩
    | some p => if p.bad.isSome then ⟨[], .stop⟩ else
      match js q with
      | some j => run z s j (proc (flat z s ps js n) p) args
      | none => proc (flat z s ps js n) p args

theorem solve_flat {z s : Nat} {ps : Array Proc} {lv : Nat → Leaf.Entry} {js : Nat → Option Jump}
    (ok : ∀ q p, (ps.map Leaf.eraseP)[q]? = some p → Leaf.leafOK p (lv q) = true) :
    ∀ n i args, solve z s ps lv js n i args = flat z s (ps.map Leaf.eraseP) js n (i / 2) args := by
  intro n
  induction n with
  | zero => intro i args; rfl
  | succ n ih =>
    intro i args
    have ok := ok (i / 2)
    simp only [solve, flat, Array.getElem?_map] at ok ⊢
    cases hp : ps[i / 2]? with
    | none => rfl
    | some p =>
      have ok := ok (Leaf.eraseP p) (by rw [hp]; rfl)
      have ib : (Leaf.eraseP p).bad = p.bad := rfl
      have ij : (Leaf.eraseP p).idxArg = p.idxArg := rfl
      have d : proc (solve z s ps lv js n) p = proc (flat z s (ps.map Leaf.eraseP) js n) (Leaf.eraseP p) :=
        funext fun v => Leaf.proc_erase ih p v
      simp only [Option.map_some, ib, d]
      split
      · rfl
      · cases js (i / 2) with
        | some j => rfl
        | none =>
          have e := Leaf.entry_eq (callee := flat z s (ps.map Leaf.eraseP) js n) (args := args) ok
          rw [ij] at e
          simp only [Leaf.entry_erase _ p, e, ite_self]

theorem proc_ncut (callee p args) : (proc callee p args).st ≠ .cut := by
  simp only [proc]
  split
  · generalize (if p.uniq = true then _ else _ : D (List V)) = d
    cases d <;> simp [D.toRes]
  · simp only; split <;> simp_all

theorem flat_sound {z s : Nat} {ps : Array Proc} {live} (cert : fastB ps live = true) {js : Nat → Option Jump}
    (okj : ∀ q j, js q = some j → jumpOK s ps (adderOK z s ps) q j = true) :
    ∀ n q v, Upto (Sem.solve ps n q v) (flat z s ps js n q v) := by
  intro n
  induction n with
  | zero => intro q v; exact Upto.refl _
  | succ n ih =>
    intro q v
    have st := step_fast cert ih q
    simp only [Fast.step] at st
    simp only [flat]
    cases hp : ps[q]? with
    | none => simpa only [hp] using st v
    | some p =>
      simp only [hp] at st ⊢
      split
      · rename_i b; simpa only [b, ite_true] using st v
      · rename_i b
        simp only [b, Bool.false_eq_true, ite_false] at st
        cases hj : js q with
        | none => exact st v
        | some j =>
          have ok := okj q j hj
          have am : p.amo = true := by
            simp only [jumpOK, hp, Bool.and_eq_true] at ok
            exact ok.1.1.1.1.1.1.1
          simp only [fastB, Bool.and_eq_true] at cert
          refine run_sound cert.1 ok st (fun v o l e => ?_) (fun v => proc_ncut _ _ _) v
          simp only [proc, am, ite_true] at e ⊢
          generalize (if p.uniq = true then _ else _ : D (List V)) = d at e ⊢
          cases d <;> simp_all [D.toRes]

/-- **段 3 と段 5 を入れた実行の正しさ。** 意味が打ち切らずに終わるなら、答えの列（順と重複も）は同じ。
打ち切るなら、それまでの答えは、この実行の答えの先頭と同じ。 -/
theorem jump_sound {z s : Nat} {ps ps' : Array Proc} {live : List Meet} (cert : fastB ps live = true)
    (he : ps'.map Leaf.eraseP = ps) {lv : Nat → Leaf.Entry} (okl : ∀ q p, ps[q]? = some p → Leaf.leafOK p (lv q) = true)
    {js : Nat → Option Jump} (okj : ∀ q j, js q = some j → jumpOK s ps (adderOK z s ps) q j = true) (n : Nat) (q : Code) :
    ((Sem.query ps n (Leaf.eraseC q)).st ≠ .stop → query z s ps' lv js n q = Sem.query ps n (Leaf.eraseC q)) ∧
      (Sem.query ps n (Leaf.eraseC q)).ans <+: (query z s ps' lv js n q).ans := by
  subst he
  have u := (body_upto (to := id) (σ := fun _ => default) (flat_sound cert okj n)
    (copyBody_refl (Leaf.eraseC q).body.toList)).map fun τ => q.outs.toList.map (evalE τ)
  have e : query z s ps' lv js n q =
      ⟨(body (flat z s (ps'.map Leaf.eraseP) js n) (Leaf.eraseC q).body.toList (fun _ => default)).ans.map
        fun τ => q.outs.toList.map (evalE τ),
       (body (flat z s (ps'.map Leaf.eraseP) js n) (Leaf.eraseC q).body.toList (fun _ => default)).st⟩ := by
    simp only [query, Leaf.eraseC, Array.toList_map, Leaf.body_erase (solve_flat okl n)]
  rw [← e] at u
  have u : Upto (Sem.query (ps'.map Leaf.eraseP) n (Leaf.eraseC q)) (query z s ps' lv js n q) := u
  rcases u with ⟨_, e⟩ | ⟨st, p⟩
  · exact ⟨fun _ => e.symm, by rw [e]; exact List.prefix_refl _⟩
  · exact ⟨fun h => absurd st h, p⟩

/-- `checked` が残した記述は、どれも検査を通っている。 -/
theorem checked_ok {z s : Nat} {ps : Array Proc} {js : Array (Option Jump)} {q j}
    (h : ((checked z s ps js)[q]?).join = some j) : jumpOK s ps (adderOK z s ps) q j = true := by
  simp only [checked, Array.getElem?_mapIdx] at h
  cases e : js[q]? with
  | none => simp [e] at h
  | some o =>
    simp only [e, Option.map_some, Option.join_some, Option.filter_eq_some_iff] at h
    exact h.2

end PrologMercury.JumpRun
