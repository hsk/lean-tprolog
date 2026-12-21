import Mixfix

/-!
`Proofs/Spec.lean` と実装が食い違わないかを、短い語の並びの総当たりで調べる: `lake exe speccheck [表の数]`。

下の `reads` は、仕様の規則をそのまま「全部の読み方を列挙する関数」にしたもの。
実装と違い、どこで止めるかを決め打ちせず、両方を試す。

健全性と完全性は `Proofs/` で証明したので、これは仕様を変えるときに手早く試すためのもの。
語は空白で区切って並べるので、`a_` のようにくっついた語は試していない。
-/
open Mixfix

namespace Check

abbrev R := Hedge Unit × Nat × List String   -- 木、優先順位、残り

def isName (ops : Ops) (t : String) : Bool :=
  !["(", ")", "[", "]", "{", "}", ",", "|", ".", "_", "#", ";;", "---"].contains t && !ops.reserved t

def startsArg (ops : Ops) (app : Op) (t : String) : Bool :=
  t != "|" &&
  match ops.prefixOf t with
  | some o => app.rightMin ≤ o.level && !ops.any (fun p => p.kind == .op && p.names.tail.contains t)
  | none => t == "(" || t == "_" || isName ops t

def stops (ops : Ops) (m level : Nat) (rest : List String) : Bool :=
  match rest with
  | [] => true
  | t :: _ =>
    match ops.infixOf t with
    | some q => !(m ≤ q.prec && q.leftMin ≤ level)
    | none =>
      match ops.juxta with
      | some app => !(startsArg ops app t && m ≤ app.prec && app.leftMin ≤ level)
      | none => true

mutual
partial def reads (ops : Ops) (m : Nat) (ws : List String) : List R :=
  let starts : List R := match ws with
    | [] => []
    | t :: rest =>
      let asOp := match ops.prefixOf t with
        | some o =>
          if m ≤ o.level then
            (inner ops o.names.tail rest).flatMap fun (cs₁, r) =>
              (rightEnd ops o r).map fun (cs₂, r) => (.node () (.mix o.pattern) (cs₁ ++ cs₂), o.level, r)
          else []
        | none => []
      let asParen := if t == "(" then
          (reads ops 0 rest).filterMap fun (e, _, r) =>
            match r with | ")" :: r => some (e, atomLevel, r) | _ => none
        else []
      let asName : List R := if !isName ops t then [] else
        match rest with
        | "[" :: r => (args ops r).map fun (cs, r) => (.node () (.sym t) cs, atomLevel, r)
        | _ => [(.node () (.sym t) [], atomLevel, rest)]
      let asAnon : List R := if t == "_" then [(.node () (.sym "_") [], atomLevel, rest)] else []
      let asList : List R := if t != "[" then [] else
        (listTail ops rest).map fun (e, r) => (e, atomLevel, r)
      asOp ++ asParen ++ asName ++ asAnon ++ asList
  starts.flatMap (extend ops m)

/-- 中置・後置の演算子や適用で、続けても止めてもよい。 -/
partial def extend (ops : Ops) (m : Nat) : R → List R
  | (l, level, ws) =>
    let more := match ws with
      | t :: rest =>
        match ops.infixOf t with
        | some o =>
          if m ≤ o.prec && o.leftMin ≤ level then
            (inner ops o.names.tail rest).flatMap fun (cs₁, r) =>
              (rightEnd ops o r).flatMap fun (cs₂, r) =>
                extend ops m (.node () (.mix o.pattern) (l :: cs₁ ++ cs₂), o.prec, r)
          else []
        | none => []
      | [] => []
    let applied := match ops.juxta, ws with
      | some app, t :: _ =>
        if (ops.infixOf t).isNone && startsArg ops app t && m ≤ app.prec && app.leftMin ≤ level then
          (reads ops app.rightMin ws).flatMap fun (a, la, r) =>
            if stops ops app.rightMin la r then
              extend ops m (.node () (.mix app.pattern) [l, a], app.prec, r)
            else []
        else []
      | _, _ => []
    (l, level, ws) :: more ++ applied

partial def inner (ops : Ops) : List String → List String → List (List (Hedge Unit) × List String)
  | [], ws => [([], ws)]
  | n :: ns, ws =>
    (reads ops 0 ws).flatMap fun (e, _, r) =>
      match r with
      | t :: r => if t == n then (inner ops ns r).map fun (cs, r) => (e :: cs, r) else []
      | [] => []

partial def rightEnd (ops : Ops) (o : Op) (ws : List String) : List (List (Hedge Unit) × List String) :=
  if !o.rightOpen then [([], ws)] else
  (reads ops o.rightMin ws).filterMap fun (e, level, r) =>
    if stops ops o.rightMin level r then some ([e], r) else none

partial def listTail (ops : Ops) (ws : List String) : List (Hedge Unit × List String) :=
  let nil : Hedge Unit := .node () (.sym "[]") []
  let cons (h t : Hedge Unit) : Hedge Unit := .node () (.mix "[_|_]") [h, t]
  match ws with
  | "]" :: r => [(nil, r)]
  | _ =>
    (reads ops argLevel ws).flatMap fun (h, level, r) =>
      if !stops ops argLevel level r then [] else
      match r with
      | "]" :: r => [(cons h nil, r)]
      | "|" :: r => (reads ops argLevel r).filterMap fun (t, level, r) =>
          if !stops ops argLevel level r then none else
          match r with | "]" :: r => some (cons h t, r) | _ => none
      | "," :: r =>
        match r with
        | "]" :: _ => []
        | _ => (listTail ops r).map fun (t, r) => (cons h t, r)
      | _ => []

partial def args (ops : Ops) (ws : List String) : List (List (Hedge Unit) × List String) :=
  match ws with
  | "]" :: r => [([], r)]
  | _ =>
    (reads ops argLevel ws).flatMap fun (e, _, r) =>
      match r with
      | "]" :: r => [([e], r)]
      | "," :: r => (args ops r).filterMap fun (cs, r) => if cs.isEmpty then none else some (e :: cs, r)
      | _ => []
end

/-- 長さ `n` 以下の語の並びを全部。 -/
def strings (alphabet : List String) : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap fun a => (strings alphabet n).map (a :: ·)

def cases : List (String × List String × Nat) :=
  [ ("#op 1024 left __\n#op 65 left _-_\n#op 75 right -_\n#op 0 none |_|", ["a", "-", "|", "(", ")"], 7),
    ("#op 100 left __\n#op 200 right ~_\n#op 65 left _+_", ["a", "~", "+", "f", "[", "]"], 7),
    ("#op 65 left _+_\n#op 75 right _^_\n#op 50 none _=_", ["a", "+", "^", "=", "(", ")"], 7),
    ("#op 65 left _-_\n#op 75 right -_\n#op 80 left _!", ["a", "-", "!", "(", ")"], 8),
    ("#op 40 right ~_\n#op 65 left _+_\n#op 40 right if_then_", ["a", "~", "+", "if", "then"], 8),
    ("#op 0 none |_|\n#op 65 left _+_", ["a", "|", "+", "f", "[", "]"], 7),
    ("#op 3 right _,_\n#op 65 left _+_", ["a", "f", "[", "]", ",", "+", "(", ")"], 6),
    ("#op 10 _:5 @ _:80\n#op 70 _:5 ! _:3\n#op 60 _:90 ?", ["a", "@", "!", "?"], 9),
    ("#op 50 _:0 < _:90\n#op 20 ~ _:60\n#op 55 _:56 & _:11", ["a", "<", "~", "&"], 9),
    ("#op 1024 left __\n#op 65 left _+_\n#op 2 right _|_", ["a", "_", "[", "]", ",", "|", "+"], 7),
    ("#op 1024 left __\n#op 75 right -_\n#op 3 right _,_", ["a", "_", "[", "]", ",", "-", "f", "|"], 6) ]

def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
def pick [Inhabited α] (xs : List α) (s : Nat) : α × Nat :=
  let s := next s; (xs[(s / 65536) % xs.length]!, s)

/-- 検査を通る演算子を 4 個まで持つ表と、その表で使う語。 -/
def randomTable (seed : Nat) : Ops × List String × Nat := Id.run do
  let words := ["+", "-", "*", "|", "!", "if", "then"]
  let bounds : List (Option Nat) := [none, none, some 0, some 11, some 60, some 66, some 1025]
  let mut s := seed
  let mut ops : Ops := []
  let mut used : List String := []
  for _ in List.range 8 do
    let (shape, s1) := pick ["infix", "infix", "prefix", "postfix", "closed", "ternary", "open3", "app"] s
    let (w1, s2) := pick words s1
    let (w2, s3) := pick words s2
    let (prec, s4) := pick [1, 10, 50, 65, 70, 1024] s3
    let (assoc, s5) := pick [Assoc.left, .right, .none] s4
    let (lb, s6) := pick bounds s5
    let (rb, s7) := pick bounds s6
    s := s7
    let pat := match shape with
      | "infix" => s!"_{w1}_" | "prefix" => s!"{w1}_" | "postfix" => s!"_{w1}"
      | "closed" => s!"{w1}_{w2}" | "ternary" => s!"{w1}_{w2}_" | "open3" => s!"_{w1}_{w2}_"
      | _ => "__"
    let .ok o := Op.ofPattern prec assoc pat | continue
    let o := { o with leftBound := if o.leftOpen then lb else none
                      rightBound := if o.rightOpen then rb else none }
    let .ok ops' := ops.add o | continue
    if ops'.length > ops.length && ops.length < 4 then
      ops := ops'
      used := used ++ o.names.filter (· != "")
  -- ときどき、括弧や `f[..]` も混ぜる
  let (extra, s') := pick [[], ["(", ")"], ["f", "[", "]"]] s
  return (ops, "a" :: used.eraseDups ++ extra, s')

/-- 全部の並びを比べて、(試した数, 読めた数, 食い違い) を返す。 -/
def run (ops : Ops) (words : List (List String)) : IO (Nat × Nat × Nat) := do
  let mut n := 0
  let mut readable := 0
  let mut bad := 0
  for ws in words do
    if ws.isEmpty then continue
    let spec := (reads ops 0 ws).filterMap fun (t, _, r) => if r.isEmpty then some t else none
    let impl := (parse ops (" ".intercalate ws)).toOption.map (·.erase)
    let same := match spec, impl with
      | [], none => true
      | [a], some b => a == b
      | _, _ => false
    n := n + 1
    if !spec.isEmpty then readable := readable + 1
    if !same then
      if bad == 0 then
        IO.println s!"NG '{" ".intercalate ws}' 表 {ops.map (·.pattern)} 仕様 {spec.map (·.dump)} 実装 {impl.map (·.dump)}"
      bad := bad + 1
  return (n, readable, bad)

end Check

open Check in
/-- 引数: `[表の数 [k n]]`。`k n` を付けると、全体を `n` 個に分けた `k` 番目（0 から）だけを調べる。
`k` を 0 から `n - 1` まで動かせば、分けない時と同じものを全部調べる。 -/
def main (argv : List String) : IO UInt32 := do
  let tables := (argv.head?.bind (·.toNat?)).getD 3000
  let part := (argv[1]?.bind (·.toNat?)).getD 0
  let parts := (argv[2]?.bind (·.toNat?)).getD 1
  unless part < parts do IO.eprintln "使い方: speccheck [表の数 [k n]]（0 ≤ k < n）"; return 2
  let mut failures := 0
  let mut total := 0
  let mut readable := 0
  for ((decls, alphabet, len), i) in cases.zipIdx do
    unless i % parts == part do continue
    let .ok (ops, _) := parseProgram decls | IO.println s!"宣言が読めません: {decls}"; return 1
    let (n, r, bad) ← run ops (strings alphabet len)
    total := total + n; readable := readable + r; failures := failures + bad
  let mut seed := 7
  for i in List.range tables do
    let (ops, alphabet, s) := randomTable seed
    seed := Check.next (s + i)
    unless i % parts == part do continue
    let len := if alphabet.length ≤ 3 then 7 else if alphabet.length ≤ 4 then 6 else 5
    let (n, r, bad) ← run ops (strings alphabet len)
    total := total + n; readable := readable + r; failures := failures + bad
  IO.println s!"決めた表 {cases.length} と乱数の表 {tables}{if parts == 1 then "" else s!"（{parts} 個に分けた {part} 番目）"}: {total} 通り（読めるもの {readable}）"
  IO.println s!"食い違い {failures} 件"
  return if failures == 0 then 0 else 1
