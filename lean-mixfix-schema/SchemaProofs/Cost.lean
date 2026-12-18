import SchemaProofs.Compile

/-!
# 計算量のモデル

下から計算する検査器 `upFast` の手数を数える。各関数に、値と手数の組を返す版（`…C`）を
置き、値の側が元の関数と等しいことを示す（`upFastC_fst`）。だから手数は、元のコードと
同じ道筋で数えている。

数える単位は、基本の操作 1 回（配列の読み書き、見出しの比較、子 1 つの確認など）。
配列を新しく作るか写すときは、その長さを数える。`&&` や `any` の途中で止まる分は数えない
（上からの見積もり）。

主定理 `upFastC_le`: 木 `t` の手数は `nodes t * costK g P` 以下。`costK` は表 `P` と
定義の数だけで決まるので、文法を固定すれば木の大きさについて線形時間。

モデルの前提（証明の外）: `getD` と、共有されていない配列への `set!` は 1 手。
`Array.replicate` と、共有された配列への最初の `set!`（写す）と、配列の比較は、長さの分。
翻訳 `compile` の手数は文法だけで決まり、ここでは数えない。
-/
namespace Mixfix.Schema

/-! ## 木の大きさ -/

def nodes : Pat → Nat
  | .node _ _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ => nodes c).sum

theorem nodes_node (a : Unit) (l : Label) (cs : List Pat) :
    nodes (.node a l cs) = 1 + (cs.map nodes).sum := by
  rw [nodes]; simp

theorem nodes_pos (t : Pat) : 1 ≤ nodes t := by
  obtain ⟨a, l, cs⟩ := t; rw [nodes_node]; omega

theorem sum_mul (K : Nat) : ∀ (l : List Nat), (l.map (· * K)).sum = l.sum * K
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_mul K l, Nat.add_mul]

theorem sum_le {α} (f g : α → Nat) : ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (sum_le f g l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_add_len {α} (f : α → Nat) (w : Nat) : ∀ (l : List α),
    (l.map f).sum + l.length * w = (l.map fun x => f x + w).sum
  | [] => by simp
  | x :: l => by
    have := sum_add_len f w l
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-! ## 子の列 -/

def kidsOkC : List Nat → Option Nat → List (Array Bool) → Bool × Nat
  | [], none, cs => (cs.isEmpty, 1)
  | [], some q, cs => (cs.all (·.getD q false), cs.length + 1)
  | k :: ks, r, c :: cs =>
    let (b, n) := kidsOkC ks r cs
    (c.getD k false && b, n + 1)
  | _ :: _, _, [] => (false, 1)

theorem kidsOkC_fst : ∀ ks r cs, (kidsOkC ks r cs).1 = kidsOk ks r cs
  | [], none, _ => rfl
  | [], some _, _ => rfl
  | _ :: ks, r, _ :: cs => by simp only [kidsOkC, kidsOk, kidsOkC_fst ks r cs]
  | _ :: _, _, [] => rfl

theorem kidsOkC_snd : ∀ ks r cs, (kidsOkC ks r cs).2 ≤ cs.length + 1
  | [], none, _ => by simp [kidsOkC]
  | [], some _, _ => by simp [kidsOkC]
  | _ :: ks, r, _ :: cs => by
    have := kidsOkC_snd ks r cs
    simp only [kidsOkC, List.length_cons]; omega
  | _ :: _, _, [] => by simp [kidsOkC]

/-! ## 1 つの番号 -/

def directC (P : Prog) (l : Label) (cs : List (Array Bool)) (i : Nat) : Bool × Nat :=
  match P.shape i with
  | .node l' kids rest =>
    let (b, n) := kidsOkC kids rest cs
    (l' == l && b, n + 1)
  | _ => (direct P l cs i, 1)

theorem directC_fst (P : Prog) (l : Label) (cs : List (Array Bool)) (i : Nat) :
    (directC P l cs i).1 = direct P l cs i := by
  unfold directC direct
  cases P.shape i <;> simp [kidsOkC_fst]

theorem directC_snd (P : Prog) (l : Label) (cs : List (Array Bool)) (i : Nat) :
    (directC P l cs i).2 ≤ cs.length + 2 := by
  unfold directC
  cases P.shape i with
  | node l' kids rest => have := kidsOkC_snd kids rest cs; simp only; omega
  | _ => simp

/-! ## 1 つのノードの、名前を広げる前の判定 -/

def directStepC (P : Prog) (l : Label) (cs : List (Array Bool)) (acc : Array Bool × Nat) (i : Nat) :
    Array Bool × Nat :=
  (acc.1.set! i (directC P l cs i).1, acc.2 + (directC P l cs i).2 + 1)

def directFastC (P : Prog) (l : Label) (cs : List (Array Bool)) : Array Bool × Nat :=
  (candidates P l cs).foldl (directStepC P l cs) (Array.replicate P.size false, P.size)

theorem directStep_fst (P : Prog) (l : Label) (cs : List (Array Bool)) :
    ∀ (ids : List Nat) (A : Array Bool) (n : Nat),
      (ids.foldl (directStepC P l cs) (A, n)).1 = ids.foldl (fun A i => A.set! i (direct P l cs i)) A
  | [], _, _ => rfl
  | i :: ids, A, n => by
    simp only [List.foldl_cons, directStepC, directC_fst]
    exact directStep_fst P l cs ids _ _

theorem directStep_snd (P : Prog) (l : Label) (cs : List (Array Bool)) :
    ∀ (ids : List Nat) (A : Array Bool) (n : Nat),
      (ids.foldl (directStepC P l cs) (A, n)).2 ≤ n + ids.length * (cs.length + 3)
  | [], _, _ => by simp
  | i :: ids, A, n => by
    simp only [List.foldl_cons, directStepC]
    have h1 := directC_snd P l cs i
    have h2 := directStep_snd P l cs ids (A.set! i (directC P l cs i).1) (n + (directC P l cs i).2 + 1)
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem directFastC_fst (P : Prog) (l : Label) (cs : List (Array Bool)) :
    (directFastC P l cs).1 = directFast P l cs :=
  directStep_fst P l cs _ _ _

/-- 索引の大きさ。1 つのノードで調べる番号の数は、これを超えない。 -/
def Prog.width (P : Prog) : Nat := (P.byLabel.map (·.2.length)).sum + P.atoms.length

theorem lookup_length_le (l : Label) : ∀ (xs : List (Label × List Nat)),
    ((xs.lookup l).getD []).length ≤ (xs.map (·.2.length)).sum
  | [] => by simp
  | (k, v) :: xs => by
    have := lookup_length_le l xs
    simp only [List.lookup, List.map_cons, List.sum_cons]
    cases l == k <;> simp <;> omega

theorem candidates_length (P : Prog) (l : Label) (cs : List (Array Bool)) :
    (candidates P l cs).length ≤ P.width := by
  unfold candidates Prog.width
  have := lookup_length_le l P.byLabel
  split <;> simp <;> omega

theorem directFastC_snd (P : Prog) (l : Label) (cs : List (Array Bool)) :
    (directFastC P l cs).2 ≤ P.size + P.width * (cs.length + 3) := by
  have h1 := directStep_snd P l cs (candidates P l cs) (Array.replicate P.size false) P.size
  have h2 := Nat.mul_le_mul_right (cs.length + 3) (candidates_length P l cs)
  unfold directFastC; omega

/-! ## 名前を広げる -/

def altsLen (P : Prog) (i : Nat) : Nat :=
  match P.shape i with
  | .name _ alts => alts.length
  | _ => 0

def roundStepC (P : Prog) (S : Array Bool) (acc : Array Bool × Nat) (i : Nat) : Array Bool × Nat :=
  (acc.1.set! i (stepName P S i), acc.2 + 1 + altsLen P i)

/-- 1 回の `roundFast`。共有された `S` を写す分と、名前ごとの選択肢の分。 -/
def roundFastC (P : Prog) (S : Array Bool) : Array Bool × Nat :=
  P.names.foldl (roundStepC P S) (S, P.size)

theorem roundStep_fst (P : Prog) (S : Array Bool) : ∀ (ids : List Nat) (A : Array Bool) (n : Nat),
    (ids.foldl (roundStepC P S) (A, n)).1 = ids.foldl (fun A i => A.set! i (stepName P S i)) A
  | [], _, _ => rfl
  | i :: ids, A, n => by
    simp only [List.foldl_cons, roundStepC]
    exact roundStep_fst P S ids _ _

theorem roundStep_snd (P : Prog) (S : Array Bool) : ∀ (ids : List Nat) (A : Array Bool) (n : Nat),
    (ids.foldl (roundStepC P S) (A, n)).2 = n + (ids.map fun i => 1 + altsLen P i).sum
  | [], _, _ => by simp
  | i :: ids, A, n => by
    simp only [List.foldl_cons, roundStepC, roundStep_snd P S ids, List.map_cons, List.sum_cons]
    omega

/-- 1 回の `round` と、変わったかの比較の手数。 -/
def Prog.roundCost (P : Prog) : Nat := 2 * P.size + (P.names.map fun i => 1 + altsLen P i).sum

theorem roundFastC_fst (P : Prog) (S : Array Bool) : (roundFastC P S).1 = roundFast P S :=
  roundStep_fst P S _ _ _

theorem roundFastC_snd (P : Prog) (S : Array Bool) :
    (roundFastC P S).2 + P.size = P.roundCost := by
  unfold roundFastC Prog.roundCost; rw [roundStep_snd]; omega

def spreadFastC (P : Prog) : Nat → Array Bool → Array Bool × Nat
  | 0, S => (S, 0)
  | k + 1, S =>
    let (S', n) := roundFastC P S
    if S' == S then (S, n + P.size)
    else
      let (R, m) := spreadFastC P k S'
      (R, n + P.size + m)

theorem spreadFastC_fst (P : Prog) : ∀ k S, (spreadFastC P k S).1 = spreadFast P k S
  | 0, _ => rfl
  | k + 1, S => by
    unfold spreadFastC spreadFast
    rw [← roundFastC_fst]
    dsimp only
    split
    · rfl
    · exact spreadFastC_fst P k _

theorem spreadFastC_snd (P : Prog) : ∀ k S, (spreadFastC P k S).2 ≤ k * P.roundCost
  | 0, _ => by simp [spreadFastC]
  | k + 1, S => by
    unfold spreadFastC
    have h1 := roundFastC_snd P S
    dsimp only
    rw [Nat.succ_mul]
    split
    · omega
    · have := spreadFastC_snd P k (roundFastC P S).1
      dsimp only; omega

/-! ## 木全体 -/

def upFastC (g : Grammar) (P : Prog) : Pat → Array Bool × Nat
  | .node _ l ts =>
    let rs := ts.attach.map fun ⟨c, _⟩ => upFastC g P c
    let cs := rs.map (·.1)
    let D := directFastC P l cs
    let R : Array Bool × Nat := if P.names.isEmpty then (D.1, 0) else spreadFastC P g.length D.1
    -- 子を順に読む分（子 1 つにつき 1）と、ノード自身の 1
    (R.1, (rs.map (·.2)).sum + ts.length + D.2 + R.2 + 1)

theorem upFastC_fst (g : Grammar) (P : Prog) : ∀ t, (upFastC g P t).1 = upFast g P t
  | .node a l ts => by
    have ih : ∀ c ∈ ts, (upFastC g P c).1 = upFast g P c := fun c _ => upFastC_fst g P c
    have hcs : ((ts.attach.map fun ⟨c, _⟩ => upFastC g P c).map (·.1)) =
        ts.attach.map fun ⟨c, _⟩ => upFast g P c := by
      rw [List.map_map]
      exact List.map_congr_left fun ⟨c, hc⟩ _ => ih c hc
    rw [upFastC, upFast]
    simp only [hcs, directFastC_fst]
    split
    · rfl
    · exact spreadFastC_fst P _ _
termination_by t => t
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

/-- 1 ノードあたりの手数の上限。表と定義の数だけで決まる。 -/
def costK (g : Grammar) (P : Prog) : Nat := P.size + 4 * P.width + g.length * P.roundCost + 2

/-- 子 1 つにつき払う分を前払いしておく形で示す。 -/
theorem upFastC_le' (g : Grammar) (P : Prog) :
    ∀ t, (upFastC g P t).2 + (P.width + 1) ≤ nodes t * costK g P
  | .node a l ts => by
    have ih : ∀ c ∈ ts, (upFastC g P c).2 + (P.width + 1) ≤ nodes c * costK g P :=
      fun c _ => upFastC_le' g P c
    rw [upFastC, nodes_node]
    simp only
    have hm : (ts.attach.map fun ⟨c, _⟩ => upFastC g P c) = ts.map (upFastC g P) := by simp
    rw [hm, List.map_map]
    generalize hcs : List.map (fun x => x.fst) (List.map (upFastC g P) ts) = cs
    have hlen : cs.length = ts.length := by rw [← hcs]; simp
    -- 子の手数の和
    have hs : ((ts.map ((·.2) ∘ upFastC g P)).sum) + ts.length * (P.width + 1) ≤
        (ts.map nodes).sum * costK g P := by
      have e1 : (ts.map ((·.2) ∘ upFastC g P)).sum + ts.length * (P.width + 1) =
          (ts.map fun c => (upFastC g P c).2 + (P.width + 1)).sum :=
        sum_add_len _ _ ts
      rw [e1, ← sum_mul, List.map_map]
      exact sum_le _ _ ts ih
    have hd := directFastC_snd P l cs
    rw [hlen] at hd
    have hr : (if P.names.isEmpty then
        ((directFastC P l cs).1, 0)
        else spreadFastC P g.length (directFastC P l cs).1).2 ≤
        g.length * P.roundCost := by
      split
      · exact Nat.zero_le _
      · exact spreadFastC_snd P _ _
    have hw : P.width * (ts.length + 3) = P.width * ts.length + 3 * P.width := by
      rw [Nat.mul_add, Nat.mul_comm P.width 3]
    have hl : ts.length * (P.width + 1) = P.width * ts.length + ts.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    rw [Nat.add_mul, Nat.one_mul]
    unfold costK at hs ⊢
    omega
termination_by t => t
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

/-- 木の大きさについて線形。 -/
theorem upFastC_le (g : Grammar) (P : Prog) (t : Pat) :
    (upFastC g P t).2 ≤ nodes t * costK g P := by
  have := upFastC_le' g P t; omega

/-- 文法を固定すれば、`acceptsUp` が木について行う計算は、木の大きさの定数倍の手数で済む。
その計算の値は `acceptsUp` の答えそのもの。 -/
theorem acceptsUp_linear (g : Grammar) (start : String) :
    ∃ K, ∀ t, acceptsUp g start t =
        (upFastC g (compile g start) t).1.getD (compile g start).start false ∧
      (upFastC g (compile g start) t).2 ≤ K * nodes t :=
  ⟨costK g (compile g start), fun t =>
    ⟨by rw [upFastC_fst, acceptsUp_fast], by rw [Nat.mul_comm]; exact upFastC_le _ _ t⟩⟩

/-- info: 'Mixfix.Schema.acceptsUp_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acceptsUp_linear

end Mixfix.Schema
