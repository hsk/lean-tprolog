import PrologMercury.EmitC

/-!
# WebAssembly への書き出し

`EmitC` と同じ手続きの表から、WebAssembly のバイト列を直接書く。ブラウザには `cc` がないので、
`ludep --native` のウェブ版はこれを使う。

ブラウザのスタックは 1 MB ほどしかない。そこで機械のスタックを使わず、継続のフレームと選択点を
線形メモリのスタックに置き、手続きの呼び出しも戻りも末尾呼び出し（`return_call`）にする。

- 手続き: `p(入力…, k, s)`。`k` は成功した時に続けるフレーム、`s` はスタックの空いている所
- 続き: `c(出力…, F)`。フレーム `F` は `[c の番号, 親のフレーム, 後で使うレジスタ…]`。
  `F` より新しい選択点がなければ `F` は捨ててよいので、`s` は `max(F, BT)`
- 失敗: 一番新しい選択点の続きに飛ぶ。選択点は `[入力…, 続きの番号, 前の BT, hp, k]` で、`BT` はその終わりを指す。
  残りの節がどれも頭で断られると分かっていれば、選択点を作らない（答えが高々 1 つの手続きは、ふつう作らない）
- 最初の呼び出しが同じで出力の形が食い違う節（`Code.share`）は、呼び出しを 1 度にまとめて、続きで分ける

値は 64 ビット。下位 2 ビットが 0 はセル（上位 32 ビットが構成子の番号、下位が番地）、1 は自然数、
3 は引数のない構成子（上位 32 ビットが番号）。セルは引数だけを並べる。
-/
namespace PrologMercury.Wasm
open PrologMercury

/-! ## バイト列 -/

partial def uleb (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else uleb (b.push (n % 128 + 128).toUInt8) (n / 128)

/-- 0 以上の数を、符号付きの LEB128 で書く。 -/
partial def sleb (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 64 then b.push n.toUInt8 else sleb (b.push (n % 128 + 128).toUInt8) (n / 128)

/-- `k` バイトの小さい方からの並び。 -/
def le (b : ByteArray) (k n : Nat) : ByteArray :=
  (List.range k).foldl (fun b i => b.push (n >>> (8 * i)).toUInt8) b

def sized (b x : ByteArray) : ByteArray := uleb b x.size ++ x

def vec (xs : Array ByteArray) : ByteArray := xs.foldl (· ++ ·) (uleb .empty xs.size)

inductive Ty where
  | i32 | i64
  deriving BEq, Inhabited

def Ty.byte : Ty → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E

def funTy (ps rs : Array Ty) : ByteArray :=
  let tys (b : ByteArray) (ts : Array Ty) := ts.foldl (fun b t => b.push t.byte) (uleb b ts.size)
  tys (tys (ByteArray.empty.push 0x60) ps) rs

/-! ## メモリの配置と大域変数 -/

/-- 答えを渡す場所。 -/
def scratch : Nat := 1024
def stackBase : Nat := 65536
/-- スタックの終わり。ここから、引数の数の表、定数のセル、ヒープと続く。 -/
def dataBase : Nat := 128 * 1024 * 1024
/-- 上限の手前の余裕（1 つの関数が使う量はこれより小さい）。 -/
def margin : Nat := 1024 * 1024
def maxSteps : Nat := 1000000000

/-- 一番新しい選択点の終わり。 -/
def gBT : Nat := 0
def gHp : Nat := 1
def gHend : Nat := 2
def gSteps : Nat := 3
def gHeap0 : Nat := 4

/-- 取り込む関数 `answer(番地, 個数)`。1 なら止める。 -/
def fAnswer : Nat := 0
def fEq : Nat := 1
def fGrow : Nat := 2

/-! ## 節の組 -/

/-- 呼び出しの後: 出力の形、残りの本体、節の出力。 -/
structure Alt where
  outs : Array Pat
  body : List Instr
  res : Array Exp

/-- 頭と最初の呼び出しが同じ節をまとめたもの。 -/
structure Group where
  /-- 元の節の番号（先頭が代表）。 -/
  ks : List Nat
  head : Array (Nat × Pat)
  /-- 最初の呼び出しより前。 -/
  pre : List Instr
  call : Option (Nat × Array Exp)
  /-- `call` がなければ 1 つだけで、`outs` は空。 -/
  alts : List Alt

partial def mapPat (f : Nat → Nat) : Pat → Pat
  | .bind r => .bind (f r)
  | .test r => .test (f r)
  | .fn g ps => .fn g (ps.map (mapPat f))
  | .int n => .int n

partial def mapExp (f : Nat → Nat) : Exp → Exp
  | .reg r => .reg (f r)
  | .const v => .const v
  | .fn g es => .fn g (es.map (mapExp f))

def mapInstr (f : Nat → Nat) : Instr → Instr
  | .call p is os => .call p (is.map (mapExp f)) (os.map (mapPat f))
  | .eq e p => .eq (mapExp f e) (mapPat f p)
  | .neq a b => .neq (mapExp f a) (mapExp f b)
  | i => i

def isCall : Instr → Bool
  | .call .. => true
  | _ => false

/-- 節の番号の列を、続いていてまとめられるものを 1 つにして組にする。 -/
def groups (P : Prog) (p : Proc) (ks : List Nat) : List Group := Id.run do
  let mut gs : List Group := []
  for k in ks do
    let c := p.clauses[k]!
    let pre := c.body.toList.takeWhile (!isCall ·)
    let one : Group := match c.body.toList.drop pre.length with
      | .call q is os :: rest => { ks := [k], head := c.head, pre, call := some (q, is), alts := [⟨os, rest, c.outs⟩] }
      | _ => { ks := [k], head := c.head, pre, call := none, alts := [⟨#[], [], c.outs⟩] }
    let joined : Option Group := do
      let g ← gs.head?
      let l := p.clauses[g.ks.head!]!
      let (q, _) ← g.call
      let [a] := one.alts | none
      guard (g.pre.isEmpty && pre.isEmpty && P.procs[q]!.amo && sameFirst l c)
      guard (g.alts.all fun b => (b.outs.zip a.outs).any fun (x, y) => patClash x y)
      -- 代表の節のレジスタに直す（頭にない変数は、重ならない番号にする）
      let m ← headMap l c
      let f := fun r => m[r]?.getD (l.nregs + r)
      return { g with ks := g.ks ++ [k], alts := g.alts ++ [⟨a.outs.map (mapPat f), a.body.map (mapInstr f), a.res.map (mapExp f)⟩] }
    gs := match joined with
      | some g => g :: gs.tail
      | none => one :: gs
  return gs.reverse

/-- 2 つの組の頭が、同時には合わない。 -/
def headClash (a b : Group) : Bool :=
  a.head.any fun (i, p) => b.head.any fun (j, q) => i == j && patClash p q

/-! ### 使うレジスタ -/

partial def patTests : Pat → List Nat
  | .bind _ | .int _ => []
  | .test r => [r]
  | .fn _ ps => ps.toList.flatMap patTests

def instrUses : Instr → List Nat
  | .call _ is os => is.toList.flatMap C.expRegs ++ os.toList.flatMap patTests
  | .eq e p => C.expRegs e ++ patTests p
  | .neq a b => C.expRegs a ++ C.expRegs b
  | _ => []

def Alt.uses (a : Alt) : List Nat :=
  a.outs.toList.flatMap patTests ++ a.body.flatMap instrUses ++ a.res.toList.flatMap C.expRegs

/-! ## 関数を書く -/

inductive Job where
  | proc (pid : Nat)
  /-- 選択点の続き: 残りの節。 -/
  | retry (pid : Nat) (ks : List Nat)
  | cont (nout : Nat) (live : Array Nat) (alts : List Alt)
  | query (q : Code)
  /-- 問い合わせの終わり: 答えを渡す。 -/
  | top (n : Nat)
  | done

structure Ctx where
  P : Prog
  peano : Option (Nat × Nat)

structure St where
  /-- 今書いている関数。 -/
  code : ByteArray := .empty
  nparams : Nat := 0
  locals : Array Ty := #[]
  /-- 初めに置いた、使い回さない局所変数の数。 -/
  pinned : Nat := 0
  free : List Nat := []
  /-- レジスタの値がある局所変数。 -/
  regs : Std.HashMap Nat Nat := {}
  /-- 失敗した時に抜けるブロックの深さ。 -/
  fail : Nat := 0
  /-- この関数が確保する量の上限。 -/
  alloc : Nat := 0
  /-- 全体。 -/
  types : Array (Array Ty × Array Ty) := #[]
  funcs : Array (Nat × ByteArray) := #[]
  todo : List (Nat × Job) := []
  table : Array Nat := #[]
  procs : Std.HashMap Nat Nat := {}
  retries : Std.HashMap (Nat × List Nat) Nat := {}
  tops : Std.HashMap Nat Nat := {}
  data : ByteArray := .empty

abbrev M := ReaderT Ctx (ExceptT String (StateM St))

def op (b : UInt8) : M Unit := modify fun s => { s with code := s.code.push b }
def opN (b : UInt8) (n : Nat) : M Unit := modify fun s => { s with code := uleb (s.code.push b) n }
def ops (bs : List UInt8) : M Unit := bs.forM op

def get' (x : Nat) : M Unit := opN 0x20 x
def set' (x : Nat) : M Unit := opN 0x21 x
def gget (x : Nat) : M Unit := opN 0x23 x
def gset (x : Nat) : M Unit := opN 0x24 x
def call' (f : Nat) : M Unit := opN 0x10 f
def const32 (n : Nat) : M Unit := modify fun s => { s with code := sleb (s.code.push 0x41) n }
def const64 (n : Nat) : M Unit := modify fun s => { s with code := sleb (s.code.push 0x42) n }
def mem (b : UInt8) (align off : Nat) : M Unit := do opN b align; modify fun s => { s with code := uleb s.code off }
def load32 (off : Nat) : M Unit := mem 0x28 2 off
def load64 (off : Nat) : M Unit := mem 0x29 3 off
def store32 (off : Nat) : M Unit := mem 0x36 2 off
def store64 (off : Nat) : M Unit := mem 0x37 3 off
def add32 : M Unit := op 0x6A
def sub32 : M Unit := op 0x6B
def block : M Unit := ops [0x02, 0x40]
def if' : M Unit := ops [0x04, 0x40]
def end' : M Unit := op 0x0B
def unreachable' : M Unit := op 0x00
def br (n : Nat) : M Unit := opN 0x0C n
/-- 積んである条件が真なら失敗。 -/
def failIf : M Unit := do opN 0x0D (← get).fail

def typeIdx (ps rs : Array Ty) : M Nat := do
  let s ← get
  match s.types.findIdx? (· == (ps, rs)) with
  | some i => return i
  | none => set { s with types := s.types.push (ps, rs) }; return s.types.size

def contTy (nout : Nat) : Array Ty := (Array.replicate nout .i64).push .i32

/-- 使っていない局所変数を 1 つ取る。 -/
def newLocal (t : Ty) : M Nat := do
  let s ← get
  match s.free.find? fun x => s.locals[x - s.nparams]! == t with
  | some x => set { s with free := s.free.erase x }; return x
  | none => set { s with locals := s.locals.push t }; return s.nparams + s.locals.size

/-- 積んである値を新しい局所変数に置く。 -/
def bindNew (t : Ty) : M Nat := do let x ← newLocal t; set' x; return x

/-- 次の節を書く前に、局所変数とレジスタを `regs` の時に戻す。 -/
def reset (regs : Std.HashMap Nat Nat) : M Unit := modify fun s =>
  { s with regs, free := (List.range (s.locals.size - s.pinned)).map (s.nparams + s.pinned + ·) }

def pin : M Unit := modify fun s => { s with pinned := s.locals.size, free := [] }

/-- 仕事の関数の型。 -/
def jobTy (c : Ctx) : Job → Array Ty
  | .proc pid => (Array.replicate ((c.P.procs[pid]!.mode.filter id).size) .i64) ++ #[.i32, .i32]
  | .cont n .. | .top n => contTy n
  | _ => #[]

/-- 関数の番号を決めて、後で書く列に入れる。 -/
def request (j : Job) : M Nat := do
  let ps := jobTy (← read) j
  if ps.size > 900 then throw "引数が多すぎる"
  let ty ← typeIdx ps #[]
  let s ← get
  let id := fGrow + 1 + s.funcs.size
  set { s with funcs := s.funcs.push (ty, .empty), todo := (id, j) :: s.todo }
  return id

/-- 表（`call_indirect` 用）に入れる。 -/
def requestT (j : Job) : M Nat := do
  let id ← request j
  modifyGet fun s => (s.table.size, { s with table := s.table.push id })

def procFn (pid : Nat) : M Nat := do
  if let some f := (← get).procs[pid]? then return f
  let f ← request (.proc pid)
  modify fun s => { s with procs := s.procs.insert pid f }
  return f

def retryFn (pid : Nat) (ks : List Nat) : M Nat := do
  if let some f := (← get).retries[(pid, ks)]? then return f
  let f ← requestT (.retry pid ks)
  modify fun s => { s with retries := s.retries.insert (pid, ks) f }
  return f

def topFn (n : Nat) : M Nat := do
  if let some f := (← get).tops[n]? then return f
  let f ← requestT (.top n)
  modify fun s => { s with tops := s.tops.insert n f }
  return f

/-! ### 値 -/

def Ctx.isZ (c : Ctx) (f : Nat) : Bool := c.peano.any (·.1 == f)
def Ctx.isS (c : Ctx) (f : Nat) : Bool := c.peano.any (·.2 == f)
def conW (f : Nat) : Nat := f <<< 32 ||| 3

/-- 定数の値。セルはデータに置く。 -/
partial def constW : V → M Nat
  | .int _ => throw "整数はまだ"
  | .mk f as => do
    let c ← read
    if c.isZ f then return 1
    if c.isS f then return (← constW as[0]!) + 4
    if as.isEmpty then return conW f
    let ws ← as.mapM constW
    modifyGet fun s => (f <<< 32 ||| (dataBase + s.data.size), { s with data := ws.foldl (le · 8 ·) s.data })

/-- 値を作って積む。 -/
partial def exp (e : Exp) : M Unit := do
  let c ← read
  match e with
  | .reg r =>
    let some x := (← get).regs[r]? | throw "値の決まっていない変数"
    get' x
  | .const v => const64 (← constW v)
  | .fn f es =>
    if c.isZ f then const64 1
    else if c.isS f then exp es[0]!; const64 4; op 0x7C
    else if es.isEmpty then const64 (conW f)
    else
      gget gHp
      let t ← bindNew .i32
      get' t; const32 (8 * es.size); add32; gset gHp
      modify fun s => { s with alloc := s.alloc + 8 * es.size }
      for h : i in [0:es.size] do
        get' t; exp es[i]; store64 (8 * i)
      get' t; op 0xAD; const64 (f <<< 32); op 0x84

/-- `s^d[q]` の `(d, q)`。 -/
partial def Ctx.succs (c : Ctx) (d : Nat) : Pat → Nat × Pat
  | .fn f ps => if c.isS f then c.succs (d + 1) ps[0]! else (d, .fn f ps)
  | p => (d, p)

/-- 局所変数 `x` の値を形と照らし合わせる。合わなければ `fail` のブロックを抜ける。
変数は、値のある局所変数をそのまま指す（値は書き換えない）。 -/
partial def pat (x : Nat) (p : Pat) : M Unit := do
  let c ← read
  let (d, q) := c.succs 0 p
  match d, q with
  | 0, .bind r => modify fun s => { s with regs := s.regs.insert r x }
  | 0, .test r => exp (.reg r); get' x; call' fEq; op 0x45; failIf
  | 0, .fn f ps =>
    if c.isZ f then get' x; const64 1; op 0x52; failIf
    else if ps.isEmpty then get' x; const64 (conW f); op 0x52; failIf
    else
      -- 上位 32 ビットと下位 2 ビットを一度に比べる
      get' x; const64 3; op 0x83; op 0x50; op 0x45; failIf
      get' x; const64 32; op 0x88; const64 f; op 0x52; failIf
      for h : i in [0:ps.size] do
        get' x; op 0xA7; load64 (8 * i)
        pat (← bindNew .i64) ps[i]
  | d, q =>
    get' x; const64 3; op 0x83; const64 1; op 0x52; failIf
    get' x; const64 (4 * d + 1); op 0x54; failIf
    get' x; const64 (4 * d); op 0x7D
    pat (← bindNew .i64) q

/-! ### 本体 -/

/-- 一番新しい選択点に戻る。 -/
def failNow : M Unit := do
  let ty ← typeIdx #[] #[]
  gget gBT; const32 16; sub32; load32 0
  opN 0x13 ty; op 0

def pushAll (es : Array Exp) : M Unit := es.forM exp

/-- 呼び出し以外の命令。 -/
def test : Instr → M Unit
  | .eq e p => do exp e; pat (← bindNew .i64) p
  | .neq a b => do exp a; exp b; call' fEq; failIf
  | .fail => do br (← get).fail
  | .call .. => pure ()
  | _ => throw "整数の計算、`!` はまだ"

/-- 呼び出し。続きが何もしない（出力をそのまま返す）なら、フレームを作らない。 -/
def callK (q : Nat) (ins : Array Exp) (alts : List Alt) (k s : Nat) : M Unit := do
  let f ← procFn q
  let direct := match alts with
    | [⟨outs, [], res⟩] => outs.size == res.size &&
        (outs.zip res).all (fun | (.bind r, .reg r') => r == r' | _ => false) &&
        (res.toList.flatMap C.expRegs).eraseDups.length == res.size
    | _ => false
  if direct then
    pushAll ins; get' k; get' s
  else
    let regs := (← get).regs
    let live := ((alts.flatMap Alt.uses).eraseDups.filter regs.contains).toArray
    let nout := (alts.head?.map (·.outs.size)).getD 0
    let c ← requestT (.cont nout live alts)
    get' s; const32 c; store32 0
    get' s; get' k; store32 4
    for h : i in [0:live.size] do
      get' s; exp (.reg live[i]); store64 (8 + 8 * i)
    pushAll ins
    get' s
    get' s; const32 (8 + 8 * live.size); add32
  opN 0x12 f

partial def body (is : List Instr) (res : Array Exp) (k s : Nat) : M Unit := do
  match is with
  | [] =>
    let ty ← typeIdx (contTy res.size) #[]
    pushAll res
    get' k
    get' k; load32 0
    opN 0x13 ty; op 0
  | .call q ins outs :: rest => callK q ins [⟨outs, rest, res⟩] k s
  | .fail :: _ => test .fail
  | i :: rest => test i; body rest res k s

/-- 組を順に試す。`xs` は入力、`out` は失敗のブロックの深さ。 -/
def tries (pid : Nat) (xs : Array Nat) (k s : Nat) (out : Nat) : List Group → M Unit
  | [] => br out
  | g :: later => do
    block
    reset {}
    modify fun st => { st with fail := 0 }
    for (j, p) in g.head do pat xs[j]! p
    g.pre.forM test
    -- ここまで来たら、同時に合わない組は試さなくてよい
    let rest := later.filter (!headClash g ·)
    if !rest.isEmpty then
      let f ← retryFn pid (rest.flatMap (·.ks))
      let n := 8 * xs.size
      for h : i in [0:xs.size] do
        get' s; get' xs[i]; store64 (8 * i)
      get' s; const32 f; store32 n
      get' s; gget gBT; store32 (n + 4)
      get' s; gget gHp; store32 (n + 8)
      get' s; get' k; store32 (n + 12)
      get' s; const32 (n + 16); add32; set' s
      get' s; gset gBT
    modify fun st => { st with fail := out + 1 }
    match g.call, g.alts with
    | some (q, ins), alts => callK q ins alts k s
    | none, a :: _ => body [] a.res k s
    | none, [] => pure ()
    end'
    tries pid xs k s out later

/-- 積んである条件が真なら打ち切る。 -/
def trapIf : M Unit := do if'; unreachable'; end'

/-- 手続きの本体: 索引で分けて、節を試す。 -/
def procBody (pid : Nat) : M Unit := do
  let c ← read
  let p := c.P.procs[pid]!
  let nin := (p.mode.filter id).size
  let xs := Array.range nin
  let k := nin
  let s := nin + 1
  gget gSteps; const32 1; sub32; gset gSteps
  gget gSteps; op 0x45; trapIf
  get' s; const32 (dataBase - margin); op 0x4B; trapIf
  block
  let all := tries pid xs k s 0 (groups c.P p p.all.toList)
  match p.idxArg with
  | none => all
  | some j =>
    let keys := p.index.toList
    let lo := (keys.map (·.1)).foldl min (keys.head?.map (·.1) |>.getD 0)
    let hi := (keys.map (·.1)).foldl max 0
    if hi - lo > 4096 then all else
    -- 試す節が同じ構成子は、1 つの場合にまとめる。最後が、ほかの構成子
    let cases := ((keys.map (·.2.toList)).eraseDups.filter (· != p.dflt.toList)).toArray.push p.dflt.toList
    let n := cases.size
    for _ in [0:n] do block
    get' xs[j]!; const64 32; op 0x88; op 0xA7
    if let some (z, su) := c.peano then
      const32 z; const32 su; get' xs[j]!; const64 1; op 0x51; op 0x1B
      get' xs[j]!; const64 3; op 0x83; const64 1; op 0x52
      op 0x1B
    const32 lo; sub32
    opN 0x0E (hi - lo + 1)
    for i in [lo:hi+1] do
      let ks := (p.index[i]?.getD p.dflt).toList
      modify fun st => { st with code := uleb st.code ((cases.findIdx? (· == ks)).getD (n - 1)) }
    modify fun st => { st with code := uleb st.code (n - 1) }
    for i in [0:n] do
      end'
      tries pid xs k s (n - 1 - i) (groups c.P p cases[i]!)
  end'
  failNow

/-- `max(a, BT)` を新しい局所変数に置く。 -/
def above (a : Nat) : M Nat := do
  get' a; gget gBT; get' a; gget gBT; op 0x4B; op 0x1B
  bindNew .i32

def jobBody : Job → M Unit
  | .proc pid => procBody pid
  | .retry pid ks => do
    let c ← read
    let p := c.P.procs[pid]!
    let nin := (p.mode.filter id).size
    let n := 8 * nin
    gget gBT; const32 (n + 16); sub32
    let s ← bindNew .i32
    let mut xs := #[]
    for i in [0:nin] do
      get' s; load64 (8 * i)
      xs := xs.push (← bindNew .i64)
    get' s; load32 (n + 12)
    let k ← bindNew .i32
    get' s; load32 (n + 8); gset gHp
    get' s; load32 (n + 4); gset gBT
    pin
    block
    tries pid xs k s 0 (groups c.P p ks)
    end'
    failNow
  | .cont nout live alts => do
    let F := nout
    let s ← above F
    get' F; load32 4
    let k ← bindNew .i32
    for h : i in [0:live.size] do
      get' F; load64 (8 + 8 * i)
      let x ← bindNew .i64
      modify fun st => { st with regs := st.regs.insert live[i] x }
    pin
    let regs := (← get).regs
    block
    -- 出力の形は互いに食い違うので、合ったらほかは試さない
    for a in alts do
      block
      reset regs
      modify fun st => { st with fail := 0 }
      for h : i in [0:a.outs.size] do pat i a.outs[i]
      modify fun st => { st with fail := 1 }
      body a.body a.res k s
      end'
    end'
    failNow
  | .query q => do
    -- 底の選択点（終わり）と、答えを渡すフレーム
    let done ← requestT .done
    let top ← topFn q.outs.size
    const32 stackBase; const32 done; store32 0
    const32 stackBase; gget gHeap0; store32 8
    gget gHeap0; gset gHp
    const32 maxSteps; gset gSteps
    const32 (stackBase + 16); gset gBT
    const32 (stackBase + 16)
    let k ← bindNew .i32
    get' k; const32 top; store32 0
    const32 (stackBase + 24)
    let s ← bindNew .i32
    pin
    block
    body q.body.toList q.outs k s
    end'
    failNow
  | .top n => do
    for i in [0:n] do
      const32 scratch; get' i; store64 (8 * i)
    const32 scratch; const32 n; call' fAnswer
    if'; op 0x0F; end'
    failNow
  | .done => pure ()

/-- 局所変数の宣言を付けて、関数 1 つ分のバイト列にする。 -/
def funBytes (locals : Array Ty) (code : ByteArray) : ByteArray :=
  let ls := locals.foldl (fun b t => (uleb b 1).push t.byte) (uleb .empty locals.size)
  sized .empty ((ls ++ code).push 0x0B)

def growCall : ByteArray :=
  -- if (hp > hend) grow()
  uleb (uleb (uleb (ByteArray.empty.push 0x23) gHp |>.push 0x23) gHend |>.push 0x4B |>.push 0x04 |>.push 0x40 |>.push 0x10) fGrow
    |>.push 0x0B

partial def drain : M Unit := do
  let s ← get
  match s.todo with
  | [] => return
  | (id, j) :: todo =>
    set { s with todo, code := .empty, nparams := (jobTy (← read) j).size, locals := #[], pinned := 0, free := [],
                 regs := {}, fail := 0, alloc := 0 }
    jobBody j
    let s ← get
    if s.alloc ≥ margin then throw "1 つの節が作る値が大きすぎる"
    -- 確保する関数は、初めに空きを確かめる
    let code := if s.alloc > 0 then growCall ++ s.code else s.code
    set { s with funcs := s.funcs.modify (id - fGrow - 1) fun (t, _) => (t, funBytes s.locals code) }
    drain

/-! ### 決まった関数 -/

/-- 値が等しいか。最後の引数はループで比べる。 -/
def eqBody : M Unit := do
  let (a, b) := (0, 1)
  let n ← newLocal .i32
  let i ← newLocal .i32
  ops [0x03, 0x40]
  get' a; get' b; op 0x51; if'; const32 1; op 0x0F; end'
  -- 両方がセルで、構成子が同じでなければ違う
  get' a; get' b; op 0x84; const64 3; op 0x83; op 0x50; op 0x45; if'; const32 0; op 0x0F; end'
  get' a; const64 32; op 0x88; get' b; const64 32; op 0x88; op 0x52; if'; const32 0; op 0x0F; end'
  get' a; const64 32; op 0x88; op 0xA7; const32 2; op 0x74; load32 dataBase
  const32 1; sub32; set' n
  const32 0; set' i
  let arg (x : Nat) : M Unit := do get' x; op 0xA7; get' i; const32 3; op 0x74; add32; load64 0
  block
  ops [0x03, 0x40]
  get' i; get' n; op 0x4F; opN 0x0D 1
  arg a; arg b; call' fEq; op 0x45; if'; const32 0; op 0x0F; end'
  get' i; const32 1; add32; set' i
  br 0
  end'
  end'
  arg a; arg b; set' b; set' a
  br 0
  end'
  unreachable'

/-- ヒープを 64 MB 伸ばす。伸ばせなければ打ち切る。 -/
def growBody : M Unit := do
  const32 1024; ops [0x40, 0x00]; const32 0; op 0x48; trapIf
  ops [0x3F, 0x00]; const32 16; op 0x74; const32 margin; sub32; gset gHend

/-- モジュール全体。問い合わせ `i` は `q{i}` という名前で輸出する。
答えの形は `EmitC` の `run` と同じにできるよう、値の表し方だけを取り決める（`web/main.c` が読む）:
引数の数の表は `dataBase` から 4 バイトずつ、メモリは `m`。 -/
def program (P : Prog) (qs : List (Nat × Code)) (peano : Option (String × String)) : Except String ByteArray := do
  -- 整数、`!` はまだ WebAssembly にしない（呼ぶ側が別の実行系で実行する）
  if P.ints || P.procs.any (·.clauses.any hasCut) || qs.any (hasCut ·.2) then throw "整数、`!` はまだ"
  let c : Ctx := { P, peano := C.peanoIds P peano }
  -- 引数の数の表（セルは 8 の倍数に置く）
  let ars := P.names.foldl (fun b (_, n) => le b 4 n) .empty
  let ars := if P.names.size % 2 == 1 then le ars 4 0 else ars
  let m : M (Array Nat × ByteArray × ByteArray × Nat × Nat × Nat) := do
    let ans ← typeIdx #[.i32, .i32] #[.i32]
    let eq ← typeIdx #[.i64, .i64] #[.i32]
    let unit ← typeIdx #[] #[]
    modify fun s => { s with nparams := 2 }
    eqBody
    let e := funBytes (← get).locals (← get).code
    modify fun s => { s with nparams := 0, locals := #[], code := .empty }
    growBody
    let g := funBytes #[] (← get).code
    let ids ← qs.toArray.mapM fun (_, q) => request (.query q)
    drain
    return (ids, e, g, ans, eq, unit)
  let (r, s) := ((m.run c).run).run { data := ars }
  let (ids, e, g, ans, eq, unit) ← r
  let heap0 := dataBase + s.data.size
  let pages := (heap0 + 16 * margin) / 65536 + 1
  let name (n : String) := sized .empty n.toUTF8
  let glob (mut' : UInt8) (n : Nat) := (sleb (ByteArray.mk #[0x7F, mut', 0x41]) n).push 0x0B
  let section' (id : UInt8) (x : ByteArray) := sized (ByteArray.empty.push id) x
  let secs := [
    section' 1 (vec (s.types.map fun (a, b) => funTy a b)),
    section' 2 (vec #[uleb ((name "e" ++ name "answer").push 0) ans]),
    section' 3 (vec ((#[eq, unit] ++ s.funcs.map (·.1)).map (uleb .empty))),
    section' 4 (vec #[uleb (ByteArray.mk #[0x70, 0]) s.table.size]),
    section' 5 (vec #[uleb (uleb (ByteArray.mk #[1]) pages) 32768]),
    section' 6 (vec #[glob 1 0, glob 1 0, glob 1 (pages * 65536 - margin), glob 1 0, glob 0 heap0]),
    section' 7 (vec (#[(name "m").push 2 |>.push 0] ++
      (qs.toArray.zip ids).map fun ((i, _), f) => uleb ((name s!"q{i}").push 0) f)),
    section' 9 (vec #[ByteArray.mk #[0, 0x41, 0, 0x0B] ++ vec (s.table.map (uleb .empty))]),
    section' 10 (vec (#[e, g] ++ s.funcs.map (·.2))),
    section' 11 (vec #[sized ((sleb (ByteArray.mk #[0, 0x41]) dataBase).push 0x0B) s.data])]
  return secs.foldl (· ++ ·) (ByteArray.mk #[0, 0x61, 0x73, 0x6D, 1, 0, 0, 0])

end PrologMercury.Wasm
