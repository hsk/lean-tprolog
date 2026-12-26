import Conflict.Report

/-!
# 上書きの推論

節が、ほどいた値と同じ大きさの値を作る時、ほどいた値をもうだれも見ないなら、新しく作らずに上書きできる。
元のプログラムは変えず、手続きの表の上で推論し、出てきた C の、値を作る所だけを直す。正しさは未証明。

値の持ち方（`Own`）は、値の中身まで含めて、指しているのが自分だけか。
- 手続きは、「どの入力を譲り受けるか」ごとに別の版を作る（1 回目は写し、2 回目からは上書き、ができる）
- 譲れるのは、後で使わない値で、しかも、この先で失敗しても前の値に戻って読み直すことがない時だけ
- 数や名前だけの値はセルを持たないので、何度使ってもよい（`mayCell`）
-/
namespace Conflict
open PrologMercury

/-! ## セルを持ちうる所 -/

inductive Node where
  | inp (p j : Nat) | out (p k : Nat) | reg (c r : Nat) | field (f i : Nat) | tmp (c n : Nat)
  deriving BEq, Hashable

structure Flow where
  seeds : List Node := []
  edges : Std.HashMap Node (List Node) := {}

abbrev FM := StateM Flow

def edge (a b : Node) : FM Unit := modify fun s => { s with edges := s.edges.insert a (b :: s.edges.getD a []) }
def seed (a : Node) : FM Unit := modify fun s => { s with seeds := a :: s.seeds }

def V.hasCell : V → Bool
  | .mk _ as => !as.isEmpty
  | .int _ => false

partial def flowV (d : Node) : V → FM Unit
  | .int _ => pure ()
  | .mk f as => do
    if !as.isEmpty then seed d
    for h : i in [0:as.size] do flowV (.field f i) as[i]

partial def flowE (c : Nat) (d : Node) : Exp → FM Unit
  | .reg r => edge (.reg c r) d
  | .const v => flowV d v
  | .fn f es => do
    if !es.isEmpty then seed d
    for h : i in [0:es.size] do flowE c (.field f i) es[i]

partial def flowP (c : Nat) (s : Node) : Pat → FM Unit
  | .bind r => edge s (.reg c r)
  | .fn f ps => do for h : i in [0:ps.size] do flowP c (.field f i) ps[i]
  | _ => pure ()

def flowBody (c : Nat) (body : Array Instr) : FM Unit := do
  for (ins, n) in body.toList.zipIdx do
    match ins with
    | .call q is os =>
      for h : j in [0:is.size] do flowE c (.inp q j) is[j]
      for h : k in [0:os.size] do flowP c (.out q k) os[k]
    | .eq e p => flowE c (.tmp c n) e; flowP c (.tmp c n) p
    | _ => pure ()

/-- 節の番号（`Node.reg` の）。問い合わせは、手続きの後に並べる。 -/
def clauseId (ps : Array Proc) (p k : Nat) : Nat := (ps.extract 0 p).foldl (· + ·.clauses.size) 0 + k

partial def closure (edges : Std.HashMap Node (List Node)) (todo : List Node) (seen : Std.HashSet Node) : Std.HashSet Node :=
  match todo with
  | [] => seen
  | a :: rest => if seen.contains a then closure edges rest seen else closure edges (edges.getD a [] ++ rest) (seen.insert a)

/-- セルを持ちうる所（最小不動点）。ここにないレジスタは、いつも数か名前。 -/
def mayCell (ps : Array Proc) (qs : List Code) : Std.HashSet Node :=
  let m : FM Unit := do
    let mut c := 0
    for (p, i) in ps.toList.zipIdx do
      for cl in p.clauses do
        for (j, pt) in cl.head do flowP c (.inp i j) pt
        flowBody c cl.body
        for h : k in [0:cl.outs.size] do flowE c (.out i k) cl.outs[k]
        c := c + 1
    for q in qs do
      flowBody c q.body
      c := c + 1
  let (_, f) := m.run {}
  closure f.edges f.seeds {}

/-! ## 出力に、入力の一部が入りうるか -/

partial def patRegs : Pat → List Nat
  | .bind r | .test r => [r]
  | .fn _ ps => ps.toList.flatMap patRegs
  | .int _ => []

/-- `(q, j, k)`: 手続き `q` の出力 `k` に、入力 `j` のセルが入りうる（最小不動点）。 -/
def aliases (ps : Array Proc) (cellReg : Nat → Nat → Bool) : Std.HashSet (Nat × Nat × Nat) := Id.run do
  let mut A : Std.HashSet (Nat × Nat × Nat) := {}
  let mut changed := true
  while changed do
    changed := false
    let mut c := 0
    for (p, i) in ps.toList.zipIdx do
      for cl in p.clauses do
        let mut t : Std.HashMap Nat (List Nat) := {}
        for (j, pt) in cl.head do
          for r in patRegs pt do if cellReg c r then t := t.insert r (j :: t.getD r [])
        let of (t : Std.HashMap Nat (List Nat)) (e : Exp) := ((C.expRegs e).flatMap (t.getD · [])).eraseDups
        for ins in cl.body do
          match ins with
          | .eq e pt => for r in patRegs pt do if cellReg c r then t := t.insert r ((of t e ++ t.getD r []).eraseDups)
          | .call q is os =>
            for (o, k) in os.toList.zipIdx do
              let from' := is.toList.zipIdx.flatMap fun (e, j) => if A.contains (q, j, k) then of t e else []
              for r in patRegs o do if cellReg c r then t := t.insert r ((from' ++ t.getD r []).eraseDups)
          | _ => pure ()
        for (e, k) in cl.outs.toList.zipIdx do
          for j in of t e do
            if !A.contains (i, j, k) then A := A.insert (i, j, k); changed := true
        c := c + 1
  return A

/-! ## 節の推論 -/

inductive Own where
  /-- ほかにも指すものがあるかもしれない（理由）。 -/
  | no (why : String)
  /-- 自分だけ。ただし、この節が失敗すると後の節が読み直すかもしれない。 -/
  | input
  /-- 自分だけで、この節の中で作った。 -/
  | mine
  deriving Inhabited, BEq

def Own.meet : Own → Own → Own
  | .no w, _ | _, .no w => .no w
  | .input, _ | _, .input => .input
  | _, _ => .mine

/-- C に付ける印。 -/
inductive Mark where
  /-- 形 `f` を確かめた後、そのセルをレジスタ `r` に覚える。 -/
  | pat (f r : Nat)
  /-- 構成子 `f` の値を、レジスタ `r` のセルに上書きする。`keep` は、同じ値なので書かなくてよい引数。`was` は、セルの元の構成子。 -/
  | con (f r size : Nat) (keep : List Nat) (was : Nat)
  deriving Inhabited

/-- ほどいたセル。 -/
structure Cell where
  f : Nat
  size : Nat
  own : Own
  fields : Array Pat
  reg : Nat
  used : Bool := false
  deriving Inhabited

/-- 値を作る所の結果。 -/
structure Row where
  key : String
  clause : Nat
  f : Nat
  /-- 上書きできたら、書かずに済んだ引数の数。できなければ理由。 -/
  got : Except String Nat
  size : Nat
  /-- 譲り受ける入力のある版か。 -/
  owned : Bool

abbrev VKey := Nat × Array Bool

structure G where
  /-- 版の番号。 -/
  ids : Std.HashMap VKey Nat := {}
  vers : Array (VKey × Array String) := #[]
  marks : Array Mark := #[]
  rows : Array Row := #[]

structure Env where
  ps : Array Proc
  cell : Std.HashSet Node
  alias : Std.HashSet (Nat × Nat × Nat)
  nofail : Array Bool
  /-- 版ごとの出力の持ち方（`some` は、自分だけと言えない理由）。 -/
  outs : Std.HashMap VKey (Array (Option String))
  /-- わざと壊す（テスト用）: 1 後で使うかを見ない、2 失敗して戻ることを見ない。 -/
  broken : Nat := 0

structure S extends G where
  own : Std.HashMap Nat Own := {}
  cells : Array Cell := #[]
  next : Nat := 0

abbrev M := StateM S

/-- 印の番号は、構成子の番号とぶつからない大きい数から始める。 -/
def markBase : Nat := 900000000

def newMark (m : Mark) : M Nat := do
  let s ← get
  set { s with marks := s.marks.push m }
  return markBase + s.marks.size

def request (k : VKey) (why : Array String) : M Nat := do
  let s ← get
  match s.ids[k]? with
  | some i =>
    -- 理由の分かる呼び出しがあれば、それを覚える
    let (k, old) := s.vers[i]!
    set { s with vers := s.vers.set! i (k, old.zipWith (fun a b => if a == "" then b else a) why) }
    return i
  | none =>
    set { s with ids := s.ids.insert k s.vers.size, vers := s.vers.push (k, why) }
    return s.vers.size

/-- 1 つの命令（または出力の組）の中で、式を調べるための情報。 -/
structure At where
  cid : Nat
  key : String
  clause : Nat
  owned : Bool
  /-- 上書きを使う節（答えが高々 1 つの手続き）か。 -/
  reuse : Bool
  /-- 失敗しても、後の節が読み直すことはない。 -/
  safe : Bool
  after : List Nat
  here : List Nat

def later' : String := "同じ値を後でも使う"
def again : String := "後で失敗すると、後の節が元の値を読み直す"

/-- 値を作る式。作った値の持ち方と、印を付けた式を返す。 -/
partial def goE (E : Env) (A : At) (e : Exp) : M (Own × Exp) := do
  match e with
  | .const v => return (if V.hasCell v then .no "初めに 1 度だけ作る定数" else .mine, e)
  | .reg r =>
    if !E.cell.contains (.reg A.cid r) then return (.mine, e)
    if E.broken != 1 && (A.after.contains r || A.here.count r > 1) then
      modify fun s => { s with own := s.own.insert r (.no later') }
      return (.no later', e)
    return ((← get).own.getD r (.no "持ち方が分からない"), e)
  | .fn f es =>
    if es.isEmpty then return (.mine, e)
    let mut own := Own.mine
    let mut out := #[]
    for x in es do
      let (o, x) ← goE E A x
      own := own.meet o
      out := out.push x
    if !A.reuse then return (own, .fn f out)
    -- 同じ大きさのセルのうち、書かずに済む引数の多いもの
    let s ← get
    let keepOf (c : Cell) : List Nat := (List.range es.size).filter fun i => match es[i]!, c.fields[i]? with
      | .reg r, some (.bind r') => r == r'
      | _, _ => false
    let same := (List.range s.cells.size).filter fun i => s.cells[i]!.size == es.size
    let ok := same.filter fun i => let c := s.cells[i]!
      !c.used && (c.own == .mine || (c.own == .input && (A.safe || E.broken == 2)))
    let score (i : Nat) := 2 * (keepOf s.cells[i]!).length + if s.cells[i]!.f == f then 1 else 0
    match ok.foldl (fun b i => match b with | some j => if score i > score j then some i else b | none => some i) none with
    | some i =>
      let c := s.cells[i]!
      let keep := keepOf c
      set { s with cells := s.cells.set! i { c with used := true }
                   rows := s.rows.push ⟨A.key, A.clause, f, .ok keep.length, es.size, A.owned⟩ }
      return (own, .fn (← newMark (.con f c.reg es.size keep c.f)) out)
    | none =>
      let why := match same.findSome? fun i => match s.cells[i]!.own with | .no w => some w | .input => if s.cells[i]!.used then none else some again | .mine => none with
        | some w => w
        | none => if same.isEmpty then "同じ大きさの値をほどいていない" else "ほどいた値は、ほかの所で上書きに使った"
      set { s with rows := s.rows.push ⟨A.key, A.clause, f, .error why, es.size, A.owned⟩ }
      return (own, .fn f out)

/-- 値 `o` を形と照らし合わせる。ほどいたセルを覚え、印を付けた形を返す。 -/
partial def goP (E : Env) (A : At) (o : Own) (p : Pat) : M Pat := do
  match p with
  | .bind r => modify fun s => { s with own := s.own.insert r o }; return p
  | .fn f ps =>
    if ps.isEmpty then return p
    let mut g := f
    if A.reuse then
      let r := (← get).next
      modify fun s => { s with next := r + 1, cells := s.cells.push { f, size := ps.size, own := o, fields := ps, reg := r } }
      if o matches .input | .mine then g ← newMark (.pat f r)
    return .fn g (← ps.mapM (goP E A o))
  | _ => return p

def instrRegs : Instr → List Nat
  | .call _ is os => is.toList.flatMap C.expRegs ++ os.toList.flatMap patRegs
  | .eq e p => C.expRegs e ++ patRegs p
  | .neq a b => C.expRegs a ++ C.expRegs b
  | .arith e p => C.aRegs e ++ patRegs p
  | .cmp _ a b => C.aRegs a ++ C.aRegs b
  | .isInt e | .isAtom e => C.expRegs e
  | .fail | .cut => []

def Env.expCell (E : Env) (cid : Nat) : Exp → Bool
  | .reg r => E.cell.contains (.reg cid r)
  | .const v => V.hasCell v
  | .fn _ es => !es.isEmpty

/-- 本体と出力を調べる。`safe n` は、命令 `n` から先で失敗しても、後の節が値を読み直さないか。`det` は答えが高々 1 つの手続きの節か。 -/
def goBody (E : Env) (A : At) (safe : Nat → Bool) (shares : Bool) (body : Array Instr) (outs : Array Exp) :
    M (Array Instr × Array Exp × List (Option String)) := do
  let mut out := #[]
  let endRegs := outs.toList.flatMap C.expRegs
  for (ins, n) in body.toList.zipIdx do
    let after := (body.toList.drop (n + 1)).flatMap instrRegs ++ endRegs
    let A := { A with safe := safe n, after, here := match ins with
      | .call _ is _ => is.toList.flatMap C.expRegs
      | .eq e _ => C.expRegs e
      | _ => [] }
    match ins with
    | .call q is os =>
      let before := (← get).own
      let amo := E.ps[q]!.amo
      let mut es := #[]
      let mut mask := #[]
      let mut why := #[]
      for (e, j) in is.toList.zipIdx do
        let cellular := E.expCell A.cid e && E.cell.contains (.inp q j)
        let (o, e) ← goE E A e
        es := es.push e
        let give := amo && cellular && (o == .mine || (o == .input && (A.safe || E.broken == 2)))
        mask := mask.push give
        why := why.push (match o with | .no w => w | .input => again | .mine => if amo then "" else "呼ぶ述語の答えが複数ありうる")
      -- 貸しただけで、出力にも入らない値は、まだ自分だけのもの
      for r in A.here.eraseDups do
        if after.contains r then
          let kept := is.toList.zipIdx.all fun (e, j) => !(C.expRegs e).contains r ||
            (List.range os.size).all fun k => !E.alias.contains (q, j, k)
          if kept then modify fun s => { s with own := match before[r]? with | some o => s.own.insert r o | none => s.own }
      -- 途中の答えに戻って、続きをやり直しうる
      let split := !amo && !C.onceAt' body n
      if split then modify fun s => { s with own := s.own.fold (fun m r _ => m.insert r (.no "前の答えに戻って読み直しうる")) {} }
      let key : VKey := (q, mask)
      let v ← request key why
      let res := E.outs.getD key (Array.replicate os.size none)
      let mut ps := #[]
      for (p, k) in os.toList.zipIdx do
        let o : Own := if !amo then .no "答えが複数ありうる述語の出力" else match res[k]? with
          | some (some w) => .no w
          | _ => if shares && n == 0 then .input else .mine
        ps := ps.push (← goP E A o p)
      out := out.push (.call v es ps)
    | .eq (.reg r) (.fn f ps) =>
      -- 中身を見るだけで、後でも使う
      if after.contains r && !(patRegs (.fn f ps)).any (fun x => E.cell.contains (.reg A.cid x)) then
        out := out.push ins
      else
        let (o, e) ← goE E A (.reg r)
        out := out.push (.eq e (← goP E A o (.fn f ps)))
    | .eq e p =>
      let (o, e) ← goE E A e
      out := out.push (.eq e (← goP E A o p))
    | _ => out := out.push ins
  -- 最後の呼び出しは末尾呼び出しになり、出力の値を先に作ることがある
  let n := match body.back? with | some (.call ..) => body.size - 1 | _ => body.size
  let A := { A with safe := safe n, after := [], here := endRegs }
  let mut res := #[]
  let mut why := []
  for e in outs do
    let (o, e) ← goE E A e
    res := res.push e
    why := why ++ [match o with | .no w => some w | _ => none]
  return (out, res, why)
where
  C.onceAt' (body : Array Instr) (n : Nat) : Bool := onceAt body n

/-- 1 つの版。 -/
def goProc (E : Env) (v : VKey) (why : Array String) : M (Proc × Array (Option String)) := do
  let (pid, mask) := v
  let p := E.ps[pid]!
  let owned := mask.any id
  let shares := p.clauses.toList.zipIdx.any fun (d, i) => d.share.any (· != i)
  let mut cls := #[]
  let mut res : Array (Option String) := Array.replicate (p.mode.filter (!·)).size none
  for (cl, k) in p.clauses.toList.zipIdx do
    let cut := cl.body.toList.findIdx? (· matches .cut)
    let safe (n : Nat) : Bool := p.excl || C.lastTried p k || (match cut with | some c => c < n | none => false) ||
      (List.range cl.body.size).all fun i => i < n || !canFail E.nofail cl.body[i]!
    let A : At := { cid := clauseId E.ps pid k, key := p.key, clause := k, owned, reuse := p.amo, safe := true, after := [], here := [] }
    modify fun s => { s with own := {}, cells := #[], next := cl.nregs }
    let mut head := #[]
    for (j, pt) in cl.head do
      head := head.push (j, ← goP E A (if mask.getD j false then .input else .no (match why.getD j "" with | "" => "セルのある値で呼ばれない" | w => w)) pt)
    let (body, outs, ws) ← goBody E A safe shares cl.body cl.outs
    cls := cls.push { cl with head, body, outs, nregs := (← get).next }
    res := res.zipWith (fun a b => a.or b) ws.toArray
  let callees := (cls.toList.flatMap fun c => c.body.toList.filterMap fun | .call q _ _ => some q | _ => none).eraseDups
  return ({ p with clauses := cls, callees := callees.toArray }, res)

structure Reused where
  P : Prog
  codes : List Code
  marks : Array Mark
  rows : Array Row

/-- 出力の持ち方を、「どれも自分だけ」から始めて、変わらなくなるまで調べ直す（最大不動点）。 -/
partial def reuse (P : Prog) (qs : List Code) (broken : Nat := 0) : Reused := Id.run do
  let cell := mayCell P.procs qs
  let nclauses := P.procs.foldl (· + ·.clauses.size) 0
  let alias := aliases P.procs fun c r => cell.contains (.reg c r)
  let mut E : Env := { ps := P.procs, cell, alias, nofail := nofailProcs P.procs, outs := {}, broken }
  while true do
    let run : M (List Code × Array Proc × Bool × Std.HashMap VKey (Array (Option String))) := do
      let mut codes := []
      for (q, i) in qs.zipIdx do
        modify fun s => { s with own := {}, cells := #[], next := q.nregs }
        let A : At := { cid := nclauses + i, key := "", clause := 0, owned := false, reuse := false, safe := true, after := [], here := [] }
        let (body, outs, _) ← goBody E A (fun _ => true) false q.body q.outs
        codes := codes ++ [{ q with body, outs }]
      let mut procs := #[]
      let mut changed := false
      let mut table := E.outs
      let mut i := 0
      while i < (← get).vers.size do
        let (v, why) := (← get).vers[i]!
        let (p, res) ← goProc E v why
        let old := E.outs.getD v (Array.replicate res.size none)
        let new := old.zipWith (fun a b => a.or b) res
        if (old.zip new).any fun (a, b) => a.isNone && b.isSome then changed := true
        table := table.insert v new
        procs := procs.push p
        i := i + 1
      return (codes, procs, changed, table)
    let ((codes, procs, changed, table), s) := run.run { }
    if !changed then return { P := { P with procs, first := {} }, codes, marks := s.marks, rows := s.rows }
    E := { E with outs := table }
  return { P, codes := qs, marks := #[], rows := #[] }

/-! ## C を直す -/

/-- `a` と `b` の間の文字列。 -/
def between (s a b : String) : String := ((((s.splitOn a)[1]?).getD "").splitOn b).headD ""

/-- 行の中の印の番号。 -/
def markIn (line : String) : List Nat :=
  (line.splitOn "90000").drop 1 |>.filterMap fun s => (("90000" ++ (s.takeWhile Char.isDigit).toString).toNat?).filter (· ≥ markBase) |>.map (· - markBase)

/-- 印の付いた C を、上書きする C に直す。 -/
def patchC (marks : Array Mark) (text : String) : String := Id.run do
  let sizes := (marks.toList.filterMap fun | .con _ _ n _ _ => some n | _ => none).eraseDups
  let helper (n : Nat) : String :=
    let ps := (List.range n).map (s!"W a{·}")
    let sets := String.join ((List.range n).map fun i => s!" if (!(keep >> {i} & 1)) p[{i} + HDR] = a{i};")
    s!"static inline __attribute__((always_inline)) W ow{n}(W x, unsigned long keep, W f, {", ".intercalate ps}) \{ W *p = CELL(x);{sets} return MKP(p, f); }"
  let bits (ks : List Nat) : Nat := ks.foldl (fun a k => a + 2 ^ k) 0
  let mut out : Array String := #[]
  for line in text.splitOn "\n" do
    let mut l := line
    for i in markIn line do
      let m := toString (markBase + i)
      match marks[i]! with
      | .pat f r =>
        let x := between line "TAG(" ")"
        l := l.replace m (toString f) ++ s!" r{r} = {x};"
      | .con f r n keep _ =>
        if (l.splitOn s!"mk{n}({m}, ").length > 1 then
          l := l.replace s!"mk{n}({m}, " s!"ow{n}(r{r}, {bits keep}, {f}, "
        else
          -- 穴を空けて先に作る形（末尾呼び出し）: 作った行に戻って、場所を変える
          let some t := (l.splitOn s!", {m})").head?.bind fun s => (s.splitOn "MKP(").getLast? | pure ()
          l := l.replace m (toString f)
          let decl := s!"  W *{t} = ALLOC("
          let mut j := out.size
          while j > 0 do
            j := j - 1
            let o := out[j]!
            if o.startsWith decl then
              out := out.set! j s!"  W *{t} = CELL(r{r});"
              break
            if keep.any fun k => o.startsWith s!"  {t}[{k} + HDR] = " then out := out.set! j ""
    out := out.push l
    if line.startsWith "#define ARG(x, i)" then out := out ++ (sizes.map helper).toArray
  return "\n".intercalate out.toList

/-- 上書きを使う C。印が残っていれば（C の書き出しの形が変わった時など）、使わない。 -/
def overwriteC (P : Prog) (qs : List (Nat × Code)) (broken : Nat := 0) : Option (String × Reused) :=
  let R := reuse P (qs.map (·.2)) broken
  let c := patchC R.marks (C.program R.P ((qs.map (·.1)).zip R.codes) none (uniq := false))
  if (markIn c).isEmpty then some (c, R) else none

/-! ## 報告 -/

def Ctx.con (X : Ctx) (names : Array (Mixfix.Label × Nat)) (f : Nat) : String :=
  let (l, n) := names[f]!
  X.term (.node none l (List.replicate n (.var 0)))

/-- 値を作る所ごとの、上書きできるかと理由。 -/
def reuseReport (X : Ctx) (R : Reused) : List String := Id.run do
  let mut out := []
  let keys := (R.rows.toList.map fun r => (r.key, r.clause)).eraseDups
  for (key, k) in keys do
    let rows := R.rows.toList.filter fun r => r.key == key && r.clause == k
    let say (r : Row) : String := match r.got with
      | .ok n => s!"上書き  {X.con R.P.names r.f}" ++ (if n > 0 then s!"（{r.size} 個のうち {r.size - n} 個だけ書く）" else "")
      | .error w => s!"写す    {X.con R.P.names r.f}: {w}"
    let mine := ((rows.filter (·.owned)).map say).eraseDups
    let lent := ((rows.filter (!·.owned)).map say).eraseDups
    out := out ++ [X.clause key k]
    if mine == lent || mine.isEmpty || lent.isEmpty then out := out ++ (mine ++ lent).eraseDups.map ("    " ++ ·)
    else out := out ++ mine.map ("    " ++ ·) ++ ["    値を譲ってもらえない呼び出し（ふつうは 1 回目）では:"] ++ lent.map ("      " ++ ·)
  let nok := (R.rows.filter (·.got matches .ok _)).size
  return out ++ [s!"上書き {nok} か所、写し {R.rows.size - nok} か所（手続きの版ごとに数える）"]

end Conflict
