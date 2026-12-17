import Mixfix

/-!
演算子の表をたくさん作って、往復（表示して読み直すと同じ）を調べる。
`lake exe fuzz [表の数]`。失敗した表は、演算子を減らせるだけ減らして表示する。
-/
open Mixfix

/-- 再現できる乱数（線形合同法）。 -/
def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

def pick (xs : List α) [Inhabited α] (seed : Nat) : α × Nat :=
  let s := next seed
  (xs[(s / 65536) % xs.length]!, s)

/-- 衝突が起きやすいように、語は少なくする。 -/
def words : List String := ["+", "-", "*", "|", ",", "!", "<<", ">>", "if", "then", "{", "}"]
def shapes : List String := ["_ _", "_ _", "_", "_", "#", "# #", "_ # _", "# _ #", "__"]
def precs : List Nat := [1, 10, 11, 50, 65, 70, 1023, 1024]

/-- 宣言を 1 つ作る。`(表示用の文字列, 演算子)`。 -/
def randomOp (seed : Nat) : Option (String × Op) × Nat := Id.run do
  let (shape, s) := pick ["infix", "infix", "prefix", "postfix", "closed", "ternary", "open3", "app"] seed
  let (w1, s) := pick words s
  let (w2, s) := pick words s
  let pattern := match shape with
    | "infix" => s!"_{w1}_"
    | "prefix" => s!"{w1}_"
    | "postfix" => s!"_{w1}"
    | "closed" => s!"{w1}_{w2}"
    | "ternary" => s!"{w1}_{w2}_"
    | "open3" => s!"_{w1}_{w2}_"
    | _ => "__"
  let (prec, s) := pick precs s
  let (assoc, s) := pick [Assoc.left, .right, .none] s
  -- ときどき、穴の下限も指定する
  let (lb, s) := pick [none, none, none, some 0, some 11, some 66, some 1025] s
  let (rb, s) := pick [none, none, none, some 0, some 11, some 66, some 1025] s
  match Op.ofPattern prec assoc pattern with
  | .error _ => (none, s)
  | .ok o =>
    let o := { o with leftBound := if o.leftOpen then lb else none
                      rightBound := if o.rightOpen then rb else none }
    let show_ := fun (b : Option Nat) => match b with | some n => s!" {n}" | none => ""
    let text := s!"{prec} {repr assoc} {pattern}  (左{show_ o.leftBound} / 右{show_ o.rightBound})"
    (some (text, o), s)

/-- 検査を通るものだけを足した表。 -/
def build (decls : List (String × Op)) : Ops :=
  decls.foldl (fun ops (_, o) => match ops.add o with | .ok ops => ops | .error _ => ops) []

def accepted : Nat → Ops → List (String × Op) → Nat → List (String × Op) × Nat
  | 0, _, acc, s => (acc.reverse, s)
  | n + 1, ops, acc, s =>
    match randomOp s with
    | (some d, s) =>
      match ops.add d.2 with
      | .ok ops' =>
        if ops'.length > ops.length then accepted n ops' (d :: acc) s else accepted n ops acc s
      | .error _ => accepted n ops acc s
    | (none, s) => accepted n ops acc s

def holes (o : Op) : Nat :=
  o.names.length - 1 + (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)

def gen (ops : Ops) : Nat → List (Hedge Unit)
  | 0 => [.node () (.sym "a") []]
  | n + 1 =>
    let sub := gen ops n
    let at_ (i : Nat) : Hedge Unit := sub[i % sub.length]!
    let nodes := ops.flatMap fun o =>
      (List.range (holes o)).flatMap fun j =>
        sub.zipIdx.map fun (c, i) =>
          Hedge.node () (.mix o.pattern)
            ((List.range (holes o)).map fun m => if m == j then c else at_ (i + m))
    let nil : Hedge Unit := .node () (.sym "[]") []
    let lists := sub.zipIdx.flatMap fun (c, i) =>
      [.node () (.mix "[_|_]") [c, nil], .node () (.mix "[_|_]") [c, at_ (i + 1)],
       .node () (.mix "[_|_]") [at_ (i + 1), c]]
    sub ++ nodes ++ lists ++ [nil, .node () (.sym "_") [],
      .node () (.sym "f") (sub.drop (sub.length / 2) |>.take 2)] ++
      -- 引数とリストの要素が、後ろに区切りのある場合
      (nodes.take 40).flatMap fun c =>
        [.node () (.sym "f") [c, at_ 0],
         .node () (.mix "[_|_]") [c, .node () (.mix "[_|_]") [at_ 0, nil]]]

/-- 往復できない木があれば、1 つ返す。表示できないのも失敗。 -/
def broken (ops : Ops) (depth : Nat) : Option String :=
  (gen ops depth).findSome? fun h =>
    match print ops h with
    | .error m => some s!"{h.dump}: 表示できない（{m}）"
    | .ok s =>
      match parse ops s with
      | .error e => some s!"{h.dump} を '{s}' と表示: {e}"
      | .ok t => if t.erase == h then none else some s!"{h.dump} を '{s}' と表示: {t.dump} と読んだ"

/-- 失敗が残る限り、宣言を減らす。 -/
def shrink (depth : Nat) : Nat → List (String × Op) → List (String × Op)
  | 0, ds => ds
  | fuel + 1, ds =>
    let smaller := (List.range ds.length).map fun i => ds.eraseIdx i
    match smaller.find? fun d => (broken (build d) depth).isSome with
    | some d => shrink depth fuel d
    | none => ds

def main (args : List String) : IO UInt32 := do
  let tables := (args.head?.bind (·.toNat?)).getD 2000
  let mut seed := 1
  let mut failures := 0
  let mut seen : List String := []
  for i in List.range tables do
    let (decls, s) := accepted 12 [] [] seed
    seed := next (s + i)
    -- 小さい表は、3 段まで調べる
    let decls := if i % 4 == 0 then decls.take 3 else decls.take 6
    let depth := if i % 4 == 0 then 3 else 2
    if (broken (build decls) depth).isSome then
      failures := failures + 1
      let small := shrink depth 12 decls
      let key := "\n".intercalate (small.map (·.1))
      let shape := " ".intercalate (small.map fun d => d.2.pattern)
      if !seen.contains shape && seen.length < 12 then
        seen := shape :: seen
        IO.println s!"--- 失敗する表\n{key}\n  {(broken (build small) depth).getD ""}"
  IO.println s!"{tables} 個の表のうち {failures} 個が失敗"
  return if failures == 0 then 0 else 1
