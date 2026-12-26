import Conflict

/-!
`lake test`: 例の報告と、乱数のプログラムでの判定を確かめる。

乱数のプログラムは、比較だけの節 `p[X, Y, k] :- 比較, …`。`X` と `Y` を -6 から 6 まで総当たりして比べる:
- 重ならないと言った 2 つの節が、同時に成り立つことはない
- 必ず成功すると言った述語は、いつも、どれかの節が成り立つ
- 重なるのに例が見つからないものは、数だけ数える（誤りではない）
-/
open Conflict PrologMercury
open Prolog (Term Clause)

def op2 (o : String) (a b : Term) : Term := .node none (.mix o) [a, b]
def pick (xs : Array α) [Inhabited α] : StateM StdGen α := do
  let (i, g) := randNat (← get) 0 (xs.size - 1)
  set g
  return xs[i]!

def side' : StateM StdGen Term := do
  let v : Term := .var (← pick #[0, 1])
  let c := Prolog.int (← pick #[-3, -2, -1, 0, 1, 2, 3])
  match ← pick #[0, 0, 0, 1, 2, 3, 4, 5] with
  | 0 => return v
  | 1 => return c
  | 2 => return op2 "_+_" v c
  | 3 => return op2 "_*_" (Prolog.int (← pick #[-2, 2, 3])) v
  | 4 => return op2 "_%_" v (Prolog.int (← pick #[2, 3]))
  | _ => return op2 "_-_" (.var 0) (.var 1)

def guard' : StateM StdGen Term := do
  return op2 (← pick #["_<_", "_>_", "_<=_", "_>=_", "_=:=_", "_=\\=_"]) (← side') (← side')

def randClause (k : Nat) : StateM StdGen Clause := do
  let n ← pick #[0, 1, 1, 1, 2, 2]
  let body ← (List.range n).mapM fun _ => guard'
  -- ときどき、頭に数を書く
  let h ← pick #[0, 0, 0, 0, 1]
  let i ← pick #[0, 1]
  let x : Term := if h == 1 then Prolog.int i else .var 0
  let body := body.map fun b => b.sub fun v => if v == 0 then x else .var v
  return { name := "", head := .node none (.sym "p") [x, .var 1, Prolog.int k], body, nvars := 2 }

def holds (c : Clause) (x y : Int) : Bool :=
  let v : Nat → Term := fun i => Prolog.int (if i == 0 then x else y)
  let headOK := match c.head with | .node _ _ (.var _ :: _) => true | .node _ _ (h :: _) => Prolog.toInt? h == some x | _ => false
  headOK && c.body.all fun b => match b.sub v with
    | .node _ (.mix o) [l, r] => match Prolog.compare? o, Prolog.eval l, Prolog.eval r with
      | some f, some a, some b => f a b
      | _, _, _ => false
    | _ => false

def grid : List (Int × Int) := (List.range 13).flatMap fun (i : Nat) => (List.range 13).map fun (j : Nat) => ((i : Int) - 6, (j : Int) - 6)

structure Count where
  (sep over missed noex full err : Nat := 0)

def one (cs : List Clause) (n : Count) : Count := Id.run do
  let .ok I := analyze cs [] [((.sym "p", 3), [true, true, false])] | return { n with err := n.err + 1 }
  let mut n := n
  for p in I.T.procs, i in [0:I.T.procs.size] do
    if p.bad.isSome then n := { n with err := n.err + 1 }; continue
    let on := grid.map fun (x, y) => cs.map (holds · x y)
    for b in [0:cs.length] do
      for a in [0:b] do
        let real := on.any fun h => h[a]! && h[b]!
        match I.clash[i]!.find? fun c => c.i == a && c.j == b with
        | none => n := if real then { n with err := n.err + 1 } else { n with sep := n.sep + 1 }
        | some c =>
          n := { n with over := n.over + 1 }
          if (example? I.T [] p c).isNone then n := if real then { n with missed := n.missed + 1 } else { n with noex := n.noex + 1 }
    if I.nofail[i]! then
      n := { n with full := n.full + 1 }
      if on.any fun h => !h.any id then n := { n with err := n.err + 1 }
  return n

/-- 確かめの後に、計算と、失敗しうる確かめを足した節。 -/
def randTail (c : Clause) : StateM StdGen Clause := do
  let z : Term := .var 2
  match ← pick #[0, 0, 1, 2] with
  | 0 => return c
  | 1 => return { c with nvars := 3, body := c.body ++ [op2 "_is_" z (← side')] }
  | _ => return { c with nvars := 3, body := c.body ++ [op2 "_is_" z (← side'), op2 (← pick #["_<_", "_>=_"]) z (← side')] }

structure FixCount where
  (all first err : Nat := 0)

/-- 推論した所に `!` を入れても、答えが変わらない（`first` は 1 つ目だけ）。 -/
def oneFix (cs : List Clause) (n : FixCount) : FixCount := Id.run do
  let .ok I := analyze cs [] [((.sym "p", 3), [true, true, false])] | return { n with err := n.err + 1 }
  let ms := commits I I.live
  if ms.isEmpty then return n
  let new := cs.zipIdx.map fun (c, i) => match ms.find? (·.i == i) with
    | some m => { c with body := commitTerm c m.after }
    | none => c
  let onlyAll := ms.all (·.keep == .all)
  let mut n := if onlyAll then { n with all := n.all + 1 } else { n with first := n.first + 1 }
  for (x, y) in grid do
    if x.natAbs ≤ 4 && y.natAbs ≤ 4 then
      let run (P : List Clause) := (PrologFast.solve P 1 (.node none (.sym "p") [Prolog.int x, Prolog.int y, .var 0]) 10 10000).answers
      let (a, b) := (run cs, run new)
      let k := if onlyAll then 10 else 1
      if !PrologFast.sameAnswers (a.take k) (b.take k) then n := { n with err := n.err + 1 }
  return n

/-- 例の写しを作り、読み直して、`!` を入れただけの形か。 -/
def fixes (path : String) (count : Nat) : IO Nat := do
  let text ← IO.FS.readFile path
  let src ← Prolog.load path
  let (.ok f, .ok I) := (fix src text, analyze src.program src.queries src.modes) | IO.eprintln s!"{path}: 直せない"; return 1
  let .ok new := Prolog.parseSource f.text (← Mixfix.collectUsed ["../lean-prolog/lib", "../lean-mixfix/lib"] [] ("#use prolog\n" ++ f.text))
    | IO.eprintln s!"{path}: 写しが読めない\n{f.text}"; return 1
  if f.count == count && checkFix src new I then return 0
  IO.eprintln s!"{path}: 直し方が違う（{f.count} か所）\n{f.text}"; return 1

def has (path : String) (want ban : List String) : IO Nat := do
  let src ← Prolog.load path
  let .ok o := Conflict.run src (← IO.FS.readFile path) | IO.eprintln s!"{path}: 失敗"; return 1
  let text := "\n".intercalate o.lines
  let mut bad := 0
  for w in want do if (text.splitOn w).length < 2 then IO.eprintln s!"{path}: 報告に「{w}」がない\n{text}"; bad := bad + 1
  for w in ban do if (text.splitOn w).length > 1 then IO.eprintln s!"{path}: 報告に「{w}」がある\n{text}"; bad := bad + 1
  return bad

/-- 上書きする所と写す所の数（手続きの版ごと）。 -/
def overwrites (path : String) (yes no : Nat) : IO Nat := do
  let src ← Prolog.load path
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some (_, r) := overwriteC P qs | IO.eprintln s!"{path}: 印を C に直せない"; return 1
  let n := (r.rows.filter (·.got matches .ok _)).size
  if n == yes && r.rows.size - n == no then return 0
  IO.eprintln s!"{path}: 上書き {n} か所、写し {r.rows.size - n} か所（{yes} と {no} のはず）"; return 1

/-- 分岐をなくした手続きの名前。 -/
def branchless (path : String) (want : List String) : IO Nat := do
  let src ← Prolog.load path
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some (_, _, ss) := selectC P qs | IO.eprintln s!"{path}: C を直せない"; return 1
  let got := (ss.filterMap fun s => if s.got matches .ok _ then some s.key else none).eraseDups
  if got == want then return 0
  IO.eprintln s!"{path}: 分岐をなくした手続き {got}（{want} のはず）"; return 1

/-- ループにした手続きの名前。 -/
def looped (path : String) (want : List String) : IO Nat := do
  let src ← Prolog.load path
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some v := versions P qs | IO.eprintln s!"{path}: C を直せない"; return 1
  let got := (v.loops.map (·.1)).eraseDups
  if got == want then return 0
  IO.eprintln s!"{path}: ループにした手続き {got}（{want} のはず）"; return 1

/-- 札なしで持つ引数の報告。 -/
def untagged (path : String) (want : List String) : IO Nat := do
  let src ← Prolog.load path
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let .ok (_, c) := Raw.full P qs | IO.eprintln s!"{path}: 札なしの C にできない"; return 1
  let got := ((Raw.report c).drop 1).map (·.trimAscii.toString)
  if got == want then return 0
  IO.eprintln s!"{path}: 札なしの引数 {got}（{want} のはず）"; return 1

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  bad := bad + (← has "examples/chase.mf" ["衝突 1 件（", "6 行目", "7 行目", "chase[0, 0, _]", "先の節に決めてよい"] ["5 行目"])
  bad := bad + (← has "examples/chase-ok.mf" ["衝突 0 件（", "答えは高々 1 つ: chase/3"] [])
  bad := bad + (← has "examples/find.mf" ["member/2: 衝突 1 件", "戻る版: 5 行目の 比較「>」"] ["決めてよい"])
  bad := bad + (← has "examples/shadow.mf" ["branch/3: 衝突 1 件"] [])
  bad := bad + (← has "../lean-prolog/examples/errors.mf" ["衝突 0 件（"] [])
  let n := (args.head?.bind String.toNat?).getD 3000
  let mut g := mkStdGen 1
  let mut c : Count := {}
  for _ in [0:n] do
    let (cs, g') := (do (List.range (← pick #[2, 3, 3])).mapM randClause : StateM StdGen _).run g
    g := g'
    c := one cs c
  IO.println s!"乱数のプログラム {n} 個: 重ならない {c.sep} 組、重なる {c.over} 組（重なるのに例なし {c.missed}、範囲の中では重ならない {c.noex}）、必ず成功 {c.full} 個、誤り {c.err}"
  bad := bad + c.err
  let m := n / 3
  let mut h : FixCount := {}
  for _ in [0:m] do
    let (cs, g') := (do (List.range (← pick #[2, 3, 3])).mapM fun k => do randTail (← randClause k) : StateM StdGen _).run g
    g := g'
    h := oneFix cs h
  IO.println s!"`!` を入れたプログラム（{m} 個のうち）: 全部の答えが同じはず {h.all}、1 つ目が同じはず {h.first}、誤り {h.err}"
  bad := bad + h.err + (← fixes "examples/gcd.mf" 2) + (← fixes "examples/walk.mf" 2) + (← fixes "examples/chase-ok.mf" 2)
  bad := bad + (← overwrites "examples/game-fix.mf" 3 3) + (← overwrites "examples/game-undo.mf" 0 5) + (← overwrites "examples/cpu.mf" 4 4)
  bad := bad + (← branchless "examples/game-fix.mf" ["stoward/3", "shit/5"]) + (← branchless "examples/walk-fix.mf" ["schase/3"]) + (← branchless "examples/cpu.mf" [])
  bad := bad + (← looped "examples/game-fix.mf" ["splay/3", "sfoes/6"]) + (← looped "examples/walk-fix.mf" ["swalk/4"]) + (← looped "examples/gcd-fix.mf" ["sgcd/3"])
  bad := bad + (← untagged "examples/game-fix.mf" ["札なし    st[整数, 1〜127, …〜127, 0〜…, 0〜131071, _]", "札なし    foe[整数, 整数]"])
  IO.println (if bad == 0 then "すべて通った" else s!"失敗 {bad}")
  return if bad == 0 then 0 else 1
