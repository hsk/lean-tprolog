import Dep.Check

/-!
# 停止性の測り方を探す

段を 1 つずつ決める。どの呼び出しでも大きくならず、どれかで小さくなる段を選び、
まだ小さくなっていない呼び出しを残す。残りが循環しなくなったら、順位を付けて終わる。
ここは信用しなくてよい。結果は `checkBlock` が確かめる。
-/
namespace Dep

/-- 位置の選び方。1 つ、なし、2 つ以上の和の順。 -/
def choices (width : Nat) : List (List Nat) :=
  let all := (List.range width).foldl (fun acc i => acc ++ acc.map (· ++ [i])) [[]]
  (List.range (min width 3 + 1)).flatMap (fun k =>
    all.filter (·.length == (if k == 0 then 1 else if k == 1 then 0 else k)))

/-- 呼び出し `(呼ぶ側, 記録)` が循環しなければ、順位を返す。 -/
def rankOf (n : Nat) (edges : List (Nat × Rec)) : Option (List Nat) :=
  let step (rank : List Nat) : List Nat :=
    rank.mapIdx fun i r =>
      edges.foldl (fun m e => if e.1 = i then max m (rank.getD e.2.callee 0 + 1) else m) r
  let rank := (List.range n).foldl (fun r _ => step r) (List.replicate n 0)
  if edges.all (fun e => rank.getD e.2.callee 0 < rank.getD e.1 0) then some rank else none

def products : List (List (List Nat)) → List (List (List Nat))
  | [] => [[]]
  | cs :: rest => cs.flatMap fun c => (products rest).map (c :: ·)

def findLevels (widths : List Nat) : Nat → List (Nat × Rec) → List (List (List Nat)) × List Nat
  | 0, _ => ([], [])
  | fuel + 1, edges =>
    match rankOf widths.length edges with
    | some rank => ([], rank)
    | none =>
      let compare (level : List (List Nat)) (e : Nat × Rec) : Option Bool :=
        matchSum e.2.rel (level.getD e.2.callee []) (level.getD e.1 [])
      match (products (widths.map choices)).find? fun level =>
          edges.all (fun e => (compare level e).isSome) &&
          edges.any (fun e => compare level e == some true) with
      | none => ([], [])
      | some level =>
        let (levels, rank) :=
          findLevels widths fuel (edges.filter fun e => compare level e != some true)
        (level :: levels, rank)

def findOrder (widths : List Nat) (rss : List (List Rec)) : Order :=
  let edges := (rss.mapIdx fun i rs => rs.map fun r => (i, r)).flatten
  let (levels, ranks) := findLevels widths (edges.length + 1) edges
  { measures := (List.range widths.length).map fun i => levels.map (·.getD i []), ranks }

end Dep
