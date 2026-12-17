import Mixfix

/-!
`lib/std.mf` の表で、往復できることを調べる。`lake exe stdtest`。
1. 全演算子の組み合わせ（3 段まで）
2. ランダムな深い木と、規則
3. ランダムな語の並びのうち、読めたものを表示して読み直す
-/
open Mixfix

def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

def below (n seed : Nat) : Nat × Nat :=
  let s := next seed
  ((s / 65536) % n, s)

def holes (o : Op) : Nat :=
  o.names.length - 1 + (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)

/-- 名前。記号だけの名前、`'` や日本語を含む名前も混ぜる。 -/
def atoms : List String := ["a", "x1", "x'", "値", "!", "integer", "E"]

def gen (ops : List Op) : Nat → List (Hedge Unit)
  | 0 => [.node () (.sym "a") []]
  | n + 1 =>
    let sub := (gen ops n).toArray
    let at_ (i : Nat) : Hedge Unit := sub[i % sub.size]!
    let nodes := ops.flatMap fun o =>
      (List.range (holes o)).flatMap fun j =>
        sub.toList.zipIdx.map fun (c, i) =>
          Hedge.node () (.mix o.pattern)
            ((List.range (holes o)).map fun m => if m == j then c else at_ (i * 7 + m))
    sub.toList ++ nodes ++ [.node () (.sym "f") [at_ 1, at_ (sub.size / 2)]]

partial def randomTree (ops : Array Op) (depth seed : Nat) : Hedge Unit × Nat :=
  let (k, s) := below 10 seed
  if depth == 0 || k == 0 then
    let (i, s) := below atoms.length s
    (.node () (.sym atoms[i]!) [], s)
  else Id.run do
    let mut s := s
    let (label, n) ← if k == 1 then
        let (n, s') := below 3 s
        s := s'
        pure (Label.sym "f", n + 1)
      else
        let (i, s') := below ops.size s
        s := s'
        pure (Label.mix ops[i]!.pattern, holes ops[i]!)
    let mut cs := []
    for _ in List.range n do
      let (c, s') := randomTree ops (depth - 1) s
      cs := cs ++ [c]
      s := s'
    return (.node () label cs, s)

/-- 表示して読み直せなければ、理由を返す。 -/
def check (table : Ops) (h : Hedge Unit) : Option String :=
  match print table h with
  | .error m => some s!"{h.dump}: 表示できない（{m}）"
  | .ok s =>
    match parseProgram s table with
    | .ok (_, [t]) => if t.erase == h then none else some s!"'{s}': {h.dump} が {t.dump} になった"
    | .ok (_, ts) => some s!"'{s}': 項目が {ts.length} 個になった"
    | .error e => some s!"'{s}': {e}"

/-- 語の並びを作るための語。 -/
def soup : List String :=
  ["a", "b", "f", "f[", "]", ",", "(", ")", "+", "-", "*", "^", "|", "->", "=", "is", "\\+",
   ":-", "where", ";", "(E-x)", "---", "!", "<=", "\n  ", "   ", "a", "b", "a", "b"]

def randomSource (seed : Nat) : String × Nat := Id.run do
  let (n, s) := below 12 seed
  let mut s := s
  let mut out : List String := []
  for _ in List.range (n + 1) do
    let (i, s') := below soup.length s
    s := s'
    out := soup[i]! :: out
  return (" ".intercalate out, s)

def main : IO UInt32 := do
  let text ← IO.FS.readFile "lib/std.mf"
  let table ← match parseProgram text with
    | .ok (t, _) => pure t
    | .error e => IO.eprintln s!"std.mf: {e}"; return 1
  let ops := table.filter (·.kind == .op)
  let mut failures := 0
  let report (failures : Nat) (m : String) : IO Nat := do
    if failures < 10 then IO.println s!"NG {m}"
    return failures + 1
  let trees := gen ops 3
  for h in trees do
    if let some m := check table h then failures ← report failures m
  IO.println s!"組み合わせ: {trees.length} 件"
  let mut seed := 1
  for i in List.range 20000 do
    let (h, s) := randomTree ops.toArray 6 seed
    seed := next (s + i)
    if let some m := check table h then failures ← report failures m
    -- 同じ木を前提にも使って、規則にする
    let (n, s) := below 4 seed
    let mut ps := []
    let mut s := s
    for _ in List.range n do
      let (p, s') := randomTree ops.toArray 3 s
      ps := p :: ps
      s := s'
    seed := s
    let name := if i % 2 == 0 then "" else "E-x"
    if let some m := check table (.node () (.rule name) (ps ++ [h])) then failures ← report failures m
  IO.println "ランダムな木と規則: 40000 件"
  let mut parsed := 0
  for i in List.range 300000 do
    let (src, s) := randomSource seed
    seed := next (s + i)
    if let .ok (_, ts) := parseProgram src table then
      for t in ts do
        parsed := parsed + 1
        if let some m := check table t.erase then failures ← report failures s!"入力 '{src}' → {m}"
  IO.println s!"ランダムな入力で読めた項目: {parsed} 件"
  IO.println s!"失敗 {failures} 件"
  return if failures == 0 then 0 else 1
