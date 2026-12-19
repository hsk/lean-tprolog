import UDepProofs.Clause
import UDepProofs.MemB

/-!
# 停止性の測り方

検査器は、自分を呼ぶ所で、ある入力の位置の引数が、頭の同じ位置の項の真部分項か（`properSub`）を見る。
ここでは、それが `valid_of_clauses` の仮定（入力の大きさ `μ` が小さくなる）を満たすことを示す。
真部分項は、どう置き換えても、大きさが真に小さい。
-/
namespace UDep.Sem
open Prolog (Term)

/-- 項の大きさ（節の数）。位置は数えない。 -/
def tsize : Term → Nat
  | .var _ => 1
  | .node _ _ cs => tsizeList cs + 1
where
  tsizeList : List Term → Nat
    | [] => 0
    | c :: cs => tsize c + tsizeList cs

mutual
theorem tsize_strip : (t : Term) → tsize t.strip = tsize t
  | .var _ => by simp [Term.strip, tsize]
  | .node _ _ cs => by simp only [Term.strip, tsize]; rw [tsizeList_strip cs]
theorem tsizeList_strip : (cs : List Term) → tsize.tsizeList (cs.map Term.strip) = tsize.tsizeList cs
  | [] => rfl
  | c :: cs => by simp only [List.map, tsize.tsizeList]; rw [tsize_strip c, tsizeList_strip cs]
end

theorem tsize_eq_of_strip {a b : Term} (h : a.strip = b.strip) : tsize a = tsize b := by
  rw [← tsize_strip a, h, tsize_strip]

theorem le_tsizeList {c : Term} : {cs : List Term} → c ∈ cs → tsize c ≤ tsize.tsizeList cs
  | _ :: _, .head _ => by simp only [tsize.tsizeList]; omega
  | _ :: _, .tail _ h => by simp only [tsize.tsizeList]; have := le_tsizeList h; omega

/-- 真部分項（位置は無視）。 -/
inductive PSub (a : Term) : Term → Prop where
  | here : c ∈ cs → c.strip = a.strip → PSub a (.node sp l cs)
  | deep : c ∈ cs → PSub a c → PSub a (.node sp l cs)

/-- 検査器の `properSub` は、真部分項の仕様に合う。 -/
theorem properSub_sound (a : Term) : (t : Term) → properSub a t = true → PSub a t
  | .var _, h => by simp [properSub] at h
  | .node sp l cs, h => by
    simp only [properSub] at h
    exact go cs (fun c hc => .here hc) (fun c hc hp => .deep hc hp) h
where
  go : (cs : List Term) → {T : Term} →
      (∀ c ∈ cs, c.strip = a.strip → PSub a T) → (∀ c ∈ cs, PSub a c → PSub a T) →
      properSub.properSubList a cs = true → PSub a T
    | [], _, _, _, h => by simp [properSub.properSubList] at h
    | c :: cs, _, h1, h2, h => by
      simp only [properSub.properSubList, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact h1 c (.head _) (same_strip c a h)
      · exact h2 c (.head _) (properSub_sound a c h)
      · exact go cs (fun c' hc => h1 c' (.tail _ hc)) (fun c' hc => h2 c' (.tail _ hc)) h

/-- 真部分項は、どう置き換えても、大きさが真に小さい。 -/
theorem PSub.lt {a t : Term} (h : PSub a t) (θ : Nat → Term) : tsize (a.sub θ) < tsize (t.sub θ) := by
  induction h with
  | @here c cs sp l hc hs =>
    rw [← tsize_eq_of_strip (strip_eq_sub θ hs)]
    simp only [Term.sub, tsize]
    have := le_tsizeList (List.mem_map_of_mem (f := Term.sub θ) hc)
    omega
  | @deep c cs sp l hc _ ih =>
    simp only [Term.sub, tsize]
    have := le_tsizeList (List.mem_map_of_mem (f := Term.sub θ) hc)
    omega

/-- 入力の `j` 番目の大きさ。 -/
def sizeAt (j : Nat) (xs : List Term) : Nat := tsize (xs.getD j top)

theorem sizeAt_strip (j : Nat) (a b : List Term) (h : a.map Term.strip = b.map Term.strip) :
    sizeAt j a = sizeAt j b := by
  simp only [sizeAt]
  apply tsize_eq_of_strip
  have hlen : a.length = b.length := by simpa using congrArg List.length h
  by_cases hj : j < a.length
  · have := congrArg (·[j]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj : j < b.length), Option.map_some, Option.some.injEq] at this
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj : j < b.length), this]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hj : b.length ≤ j)]

/-- 検査器が見つけた位置 `j` で、自分を呼ぶ引数が頭の真部分項なら、`CallsOf` の条件が成り立つ。 -/
theorem calls_of_properSub {p : Sig} {others : List Sig} {j : Nat} {headIns ins : List Term}
    {ρ : Nat → Term} {Γ : List (Nat × Term)} (hj : j < ins.length) (hj' : j < headIns.length)
    (h : properSub ins[j] headIns[j] = true) : CallsOf p others (sizeAt j) headIns p ins ρ Γ := by
  refine .inr ⟨rfl, fun θ => ?_⟩
  simp only [sizeAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  exact (properSub_sound _ _ h).lt θ

/-- 群の中の呼び出し: 呼ぶ述語の位置 `jq` の引数が、頭の位置 `j` の真部分項なら、`CallsG` の条件が成り立つ。 -/
theorem callsG_of_properSub {G : List (Sig × (List Term → Nat))} {others : List Sig}
    {pars : List (Nat × PredTy)} {q : Sig} {ρh ρ : Nat → Term}
    {j jq : Nat} {headIns ins : List Term} (hq : (q, sizeAt jq) ∈ G)
    (hj : jq < ins.length) (hj' : j < headIns.length)
    (h : properSub ins[jq] headIns[j] = true) : CallsG G others pars (sizeAt j) headIns ρh q ins ρ := by
  refine .inr (.inl ⟨sizeAt jq, hq, fun θ => ?_⟩)
  simp only [sizeAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  exact (properSub_sound _ _ h).lt θ

end UDep.Sem
