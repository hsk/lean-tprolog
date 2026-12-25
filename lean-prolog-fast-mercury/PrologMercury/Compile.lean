import Prolog
import PrologFast
import Std.Data.HashMap
import PrologMercury.Desugar

/-!
# モードの解析と、手続きへの翻訳（Mercury の手法）

問い合わせから始めて、呼び出しごとに「どの引数が値の決まった項（変数を含まない項）か」で
モードを決め、述語とモードの組ごとに手続きを作る（Mercury の procedure）。

- 手続きに渡すのは入力の値だけ。頭の入力の引数は照合（`Pat`）、出力の引数は作るだけ（`Exp`）
- 「手続きの出力は値の決まった項」を仮定して節を左から順に調べ、節の終わりに出力の変数がすべて
  決まっていれば、仮定は正しい（成功した導出の高さについての帰納法）
- 値は変数を含まないので、束縛の表も巻き戻しも出現検査も要らない。単一化は、照合と等しさの比較と
  項を作ることに分かれる

調べられない節（変数が決まらないまま残る、扱わない組み込みを使う）が 1 つでもあると、
その手続きと、それを呼ぶ手続きは使えない。問い合わせが使えなければ、速い版（lean-prolog-fast）で実行する。

答えが高々 1 つの手続き（`amo`）は、決定性の解析で見つける（最大不動点）:
どの 2 つの節も両方は成功せず（`pairsOK`）、本体で呼ぶ手続きがどれも `amo`。
-/
namespace PrologMercury
open Prolog (Term Clause Program classify)
open Mixfix (Label)

/-! ## 値 -/

/-- 変数を含まない項。`f` は名前と引数の数の組の番号。 -/
inductive V where
  | mk (f : Nat) (args : Array V)
  | int (n : Int)
  deriving Inhabited

partial def V.beq : V → V → Bool
  | .mk f as, .mk g bs => f == g && as.size == bs.size && Id.run do
    for i in [0:as.size] do
      if !(as[i]!.beq bs[i]!) then return false
    return true
  | .int m, .int n => m == n
  | _, _ => false

/-! ## 手続きの中身 -/

/-- 入力の値を照らし合わせる形。 -/
inductive Pat where
  /-- 初めて出てきた変数: 値を置く。 -/
  | bind (r : Nat)
  /-- 決まっている変数: 等しいかを調べる。 -/
  | test (r : Nat)
  | fn (f : Nat) (ps : Array Pat)
  | int (n : Int)
  deriving Inhabited

/-- 値を作る式。 -/
inductive Exp where
  | reg (r : Nat)
  | const (v : V)
  | fn (f : Nat) (es : Array Exp)
  deriving Inhabited

/-- 整数の式（`is` と比較）。レジスタの値が整数でなければ、実行を打ち切って別の実行系でやり直す
（エラーの出し方と、`X = 1 + 2, Y is X` のような式の入った値は、速い版に任せる）。 -/
inductive AExp where
  | num (n : Int)
  | reg (r : Nat)
  | neg (a : AExp)
  | bin (op : AOp) (a b : AExp)
  deriving Inhabited

inductive Instr where
  /-- 手続き `p` を入力 `ins` で呼び、出力を `outs` と照らし合わせる。 -/
  | call (p : Nat) (ins : Array Exp) (outs : Array Pat)
  /-- `e` の値を `p` と照らし合わせる（`=`）。 -/
  | eq (e : Exp) (p : Pat)
  | neq (a b : Exp)
  | fail
  /-- `is`: 式の値を形と照らし合わせる。 -/
  | arith (e : AExp) (p : Pat)
  | cmp (op : COp) (a b : AExp)
  /-- 値が整数か（`integer`）、数でない名前か（`atom`）。 -/
  | isInt (e : Exp)
  | isAtom (e : Exp)
  /-- `!`: この節に決める。 -/
  | cut
  deriving Inhabited

/-- 節を 1 つのモードに翻訳したもの。 -/
structure Code where
  nregs : Nat
  /-- 入力の番号（入力だけを数える）と形。 -/
  head : Array (Nat × Pat)
  body : Array Instr
  outs : Array Exp
  /-- 前の節 `i` と、頭と最初の呼び出しが同じ（変数の名前を除いて）。その結果を使い回せる。 -/
  share : Option Nat := none
  deriving Inhabited

structure Proc where
  key : String
  /-- 捨てない位置ごとの、入力か。 -/
  mode : Array Bool
  /-- 引数の位置ごとの、捨てる出力か（使わない出力は作らない。Mercury の unused output elimination）。
  捨てる位置は `mode` にも入れない（手続きの引数から除く）。空なら捨てる位置はない。 -/
  dead : Array Bool := #[]
  clauses : Array Code := #[]
  /-- 索引に使う入力の番号。 -/
  idxArg : Option Nat := none
  index : Std.HashMap Nat (Array Nat) := {}
  /-- 索引の入力が、どの名前でも試す節。 -/
  dflt : Array Nat := #[]
  all : Array Nat := #[]
  /-- 答えが高々 1 つ。 -/
  amo : Bool := false
  /-- 節の入力の頭の形が互いに重ならない（頭が合った節だけを試せばよい）。 -/
  excl : Bool := false
  /-- どの 2 つの節も、両方が成功することはない（呼ぶ手続きの答えが高々 1 つなら）。 -/
  pairsOK : Bool := false
  /-- 出力のない手続きで、答えは高々 1 つと見込む。成功しても残りの節を試し、2 つ目の成功があれば打ち切る
  （`Spec.lean`。C の版だけ）。 -/
  uniq : Bool := false
  /-- 使えない理由。 -/
  bad : Option String := none
  callees : Array Nat := #[]
  deriving Inhabited

/-! ## 翻訳 -/

structure CState where
  ids : Std.HashMap String Nat := {}
  names : Array (Label × Nat) := #[]
  procs : Array Proc := #[]
  keys : Std.HashMap String Nat := {}
  todo : List Nat := []
  ints : Bool := false
  /-- 手続きごとの、節の入力の頭の形（重なりの判定用）。 -/
  heads : Array (Array (List Term)) := #[]

abbrev CM := ExceptT String (StateM CState)

def sym (l : Label) (n : Nat) : CM Nat := do
  let k := s!"{PrologFast.labelKey l}/{n}"
  let st ← get
  match st.ids[k]? with
  | some i => return i
  | none =>
    let i := st.names.size
    set { st with ids := st.ids.insert k i, names := st.names.push (l, n) }
    return i

/-- 数の名前なら整数。使ったことを覚える。 -/
def number (l : Label) (n : Nat) : CM (Option Int) := do
  let r ← ofExcept (intOf? l n)
  if r.isSome then modify fun s => { s with ints := true }
  return r

def isGround (g : Array Bool) : Term → Bool
  | .var x => g[x]!
  | .node _ _ as => as.attach.all fun ⟨a, _⟩ => isGround g a

partial def mkPat (g : Array Bool) : Term → CM (Pat × Array Bool)
  | .var x => return if g[x]! then (.test x, g) else (.bind x, g.set! x true)
  | .node _ l as => do
    if let some n ← number l as.length then return (.int n, g)
    let f ← sym l as.length
    let mut g := g
    let mut ps := #[]
    for a in as do
      let (p, g') ← mkPat g a
      ps := ps.push p
      g := g'
    return (.fn f ps, g)

partial def mkExp (g : Array Bool) : Term → CM Exp
  | .var x => if g[x]! then return .reg x else throw "変数が決まっていない"
  | .node _ l as => do
    if let some n ← number l as.length then return .const (.int n)
    let f ← sym l as.length
    let es ← as.toArray.mapM (mkExp g)
    let cs := es.filterMap fun | .const v => some v | _ => none
    return if cs.size == es.size then .const (.mk f cs) else .fn f es

partial def mkAExp (g : Array Bool) : Term → CM AExp
  | .var x => if g[x]! then return .reg x else throw "計算する変数が決まっていない"
  | .node _ l as => do
    if let some n ← number l as.length then return .num n
    match l, as with
    | .mix "-_", [a] => return .neg (← mkAExp g a)
    | .mix m, [a, b] =>
      let some op := aop? m | throw s!"計算できない式 {m}"
      return .bin op (← mkAExp g a) (← mkAExp g b)
    | _, _ => throw "計算できない式"

/-- 手続き（述語とモードの組）の番号。初めてなら作って、調べる列に入れる。 -/
def request (key : String) (mode : Array Bool) (dead : Array Bool := #[]) : CM Nat := do
  let k := key ++ "#" ++ String.ofList (mode.toList.map fun b => if b then 'i' else 'o') ++
    (if dead.any id then "#" ++ String.ofList (dead.toList.map fun b => if b then 'd' else '.') else "")
  let st ← get
  match st.keys[k]? with
  | some i => return i
  | none =>
    let i := st.procs.size
    set { st with keys := st.keys.insert k i, procs := st.procs.push { key, mode, dead },
                  heads := st.heads.push #[], todo := i :: st.todo }
    return i

/-- 変数の出てくる回数を足す。 -/
partial def countVars (occ : Array Nat) : Term → Array Nat
  | .var x => if x < occ.size then occ.modify x (· + 1) else occ
  | .node _ _ as => as.foldl countVars occ

/-- 本体のゴールを翻訳する。呼んだ手続きは `calls` に足す。`occ` は節の中で変数が出てくる回数
（捨てる出力の位置は数えない）。呼び出しの出力で、ほかに出てこない変数は捨てる。 -/
partial def mkGoal (db : PrologFast.DB) (occ : Array Nat) (g : Array Bool) (t : Term) (acc : Array Instr × Array Nat) :
    CM (Array Instr × Array Nat × Array Bool) := do
  let (is, cs) := acc
  match classify t with
  | .truth => return (is, cs, g)
  | .falsity => return (is.push .fail, cs, g)
  | .conj a b =>
    let (is, cs, g) ← mkGoal db occ g a (is, cs)
    mkGoal db occ g b (is, cs)
  | .eq a b =>
    if isGround g a then
      let e ← mkExp g a
      let (p, g) ← mkPat g b
      return (is.push (.eq e p), cs, g)
    else if isGround g b then
      let e ← mkExp g b
      let (p, g) ← mkPat g a
      return (is.push (.eq e p), cs, g)
    else throw "'=' の両側とも値が決まっていない"
  | .neq a b =>
    if isGround g a && isGround g b then
      return (is.push (.neq (← mkExp g a) (← mkExp g b)), cs, g)
    else throw "'!=' の両側が決まっていない"
  | .is a e => do
    let e ← mkAExp g e
    let (p, g) ← mkPat g a
    return (is.push (.arith e p), cs, g)
  | .cmp _ a b => do
    let .node _ (.mix m) _ := t | throw "比較"
    let some op := cop? m | throw "比較"
    return (is.push (.cmp op (← mkAExp g a) (← mkAExp g b)), cs, g)
  | .isInt a => return (is.push (.isInt (← mkExp g a)), cs, g)
  | .isAtom a => return (is.push (.isAtom (← mkExp g a)), cs, g)
  | .same a b => do
    let e ← mkExp g a
    unless isGround g b do throw "'==' の両側が決まっていない"
    return (is.push (.eq e (← mkPat g b).1), cs, g)
  | .nsame a b => return (is.push (.neq (← mkExp g a) (← mkExp g b)), cs, g)
  | .cut => return (is.push .cut, cs, g)
  | .call =>
    match PrologFast.predKey t, t with
    | some key, .node _ _ as =>
      unless db.contains key do throw s!"{key} は節がない（または組み込み）"
      let dead := as.toArray.map fun a => match a with
        | .var x => !g[x]! && occ.getD x 2 ≤ 1
        | _ => false
      let live := (as.toArray.zip dead).filterMap fun (a, d) => if d then none else some a
      let mode := live.map (isGround g)
      let ins ← (live.filter (isGround g)).mapM (mkExp g)
      let p ← request key mode (if dead.any id then dead else #[])
      let mut g := g
      let mut outs := #[]
      -- 出力の形は、入力をすべて作った後で、左から順に照らし合わせる
      let mut k := 0
      for a in live do
        if !mode[k]! then
          let (pt, g') ← mkPat g a
          outs := outs.push pt
          g := g'
        k := k + 1
      return (is.push (.call p ins outs), cs.push p, g)
    | _, _ => throw "ゴールが決まっていない"
  | _ => throw "まだ扱わない組み込み"

/-- 節 `c` をモード `mode` で翻訳する。 -/
def mkClause (db : PrologFast.DB) (mode : Array Bool) (dead : Array Bool) (c : PrologFast.CClause) :
    CM (Code × Array Nat × List Term) := do
  let args0 := match c.head with | .node _ _ as => as | _ => []
  -- 捨てる出力の位置は見ない
  let args := (args0.zipIdx.filter fun (_, k) => !dead.getD k false).map (·.1)
  let occ := (args ++ c.body).foldl countVars (Array.replicate c.nvars 0)
  let mut g := Array.replicate c.nvars false
  let mut head := #[]
  let mut ins := []
  let mut j := 0
  for (a, k) in args.zipIdx do
    if mode[k]! then
      let (p, g') ← mkPat g a
      head := head.push (j, p)
      ins := ins ++ [a]
      g := g'
      j := j + 1
  let mut is := #[]
  let mut cs := #[]
  for b in c.body do
    let (is', cs', g') ← mkGoal db occ g b (is, cs)
    is := is'
    cs := cs'
    g := g'
  let mut outs := #[]
  for (a, k) in args.zipIdx do
    if !mode[k]! then outs := outs.push (← mkExp g a)
  return ({ nregs := c.nvars, head, body := is, outs }, cs, ins)

/-- 2 つの頭の形が、どんな値でも同時には合わない（変数の重なりは見ない）。 -/
partial def clash : Term → Term → Bool
  | .node _ l as, .node _ l' bs =>
    !(l == l' && as.length == bs.length) || (as.zip bs).any fun (a, b) => clash a b
  | _, _ => false

/-! ## 最初の呼び出しで分かれる節（switch のくくり出し）

節 `i` と `j` の頭の入力の形が変数の名前を除いて同じで、最初のゴールが同じ手続きを同じ入力で呼び、
その出力の形が食い違う（`tru` と `fls` など）なら、呼んだ手続きの答えが高々 1 つのとき、
2 つの節が両方成功することはない。`j` は `i` の最初の呼び出しの結果を使い回せる。 -/

partial def alphaPat (m : Std.HashMap Nat Nat) : Pat → Pat → Option (Std.HashMap Nat Nat)
  | .bind a, .bind b => some (m.insert b a)
  | .test a, .test b => if m[b]? == some a then some m else none
  | .fn f ps, .fn g qs =>
    if f == g && ps.size == qs.size then
      (ps.zip qs).foldlM (fun m (p, q) => alphaPat m p q) m
    else none
  | .int a, .int b => if a == b then some m else none
  | _, _ => none

partial def alphaExp (m : Std.HashMap Nat Nat) : Exp → Exp → Bool
  | .reg a, .reg b => m[b]? == some a
  | .const v, .const w => v.beq w
  | .fn f es, .fn g fs => f == g && es.size == fs.size && (es.zip fs).all fun (e, f) => alphaExp m e f
  | _, _ => false

partial def alphaAExp (m : Std.HashMap Nat Nat) : AExp → AExp → Bool
  | .num a, .num b => a == b
  | .reg a, .reg b => m[b]? == some a
  | .neg a, .neg b => alphaAExp m a b
  | .bin o a b, .bin o' a' b' => o == o' && alphaAExp m a a' && alphaAExp m b b'
  | _, _ => false

partial def patClash : Pat → Pat → Bool
  | .int a, .int b => a != b
  | .int _, .fn .. | .fn .., .int _ => true
  | .fn f ps, .fn g qs => f != g || ps.size != qs.size || (ps.zip qs).any fun (p, q) => patClash p q
  | _, _ => false

/-- 頭の入力の形が、変数の名前を除いて同じなら、`j` の変数から `i` の変数への対応。 -/
def headMap (ci cj : Code) : Option (Std.HashMap Nat Nat) :=
  if ci.head.size == cj.head.size then
    (ci.head.zip cj.head).foldlM (fun m ((a, p), (b, q)) => if a == b then alphaPat m p q else none) {}
  else none

/-- 頭と最初の呼び出しが同じ。 -/
def sameFirst (ci cj : Code) : Bool :=
  match headMap ci cj with
  | none => false
  | some m =>
    match ci.body[0]?, cj.body[0]? with
    | some (Instr.call p a _), some (Instr.call q b _) =>
      p == q && a.size == b.size && (a.zip b).all fun (e, f) => alphaExp m e f
    | _, _ => false

/-- 節に `!` がある（成功したら、後の節は試さない）。 -/
def hasCut (c : Code) : Bool := c.body.any fun | .cut => true | _ => false

/-- 頭が同じで、最初のゴールが反対の比較（`X < Y` と `X >= Y`）。 -/
def guardClash (ci cj : Code) : Bool :=
  match ci.body[0]?, cj.body[0]? with
  | some (Instr.cmp o a b), some (Instr.cmp o' a' b') =>
    o' == o.neg && match headMap ci cj with
      | some m => alphaAExp m a a' && alphaAExp m b b'
      | none => false
  | _, _ => false

def firstClash (ci cj : Code) : Bool :=
  match ci.body[0]?, cj.body[0]? with
  | some (Instr.call _ _ os), some (Instr.call _ _ os') => (os.zip os').any fun (p, q) => patClash p q
  | _, _ => false

/-! ### 入力を出力に直す（Mercury の implied mode）

`eval(C, E1, tru, D)` と `eval(C, E1, fls, D)` は、`tru` と `fls` が入力なので最初の呼び出しが同じにならない。
その位置を出力にして、呼んだ後で照らし合わせれば、同じ呼び出しで出力が食い違う形になる。 -/

partial def vPat : V → Pat
  | .mk f as => .fn f (as.map vPat)
  | .int n => .int n

partial def expPat : Exp → Pat
  | .reg r => .test r
  | .const v => vPat v
  | .fn f es => .fn f (es.map expPat)

def expHead : Exp → Option (Nat × Array Exp)
  | .const (.mk f as) => some (f, as.map .const)
  | .const (.int _) => none
  | .fn f es => some (f, es)
  | .reg _ => none

partial def expClash (a b : Exp) : Bool :=
  if let (.const (.int m), .const (.int n)) := (a, b) then m != n else
  match expHead a, expHead b with
  | some (f, as), some (g, bs) => f != g || as.size != bs.size || (as.zip bs).any fun (x, y) => expClash x y
  | _, _ => false

/-- 呼び出しの引数を、位置の順に（入力は式、出力は形）。 -/
def callArgs (mode : Array Bool) (ins : Array Exp) (outs : Array Pat) : Array (Exp ⊕ Pat) := Id.run do
  let mut ii := 0
  let mut oi := 0
  let mut r := #[]
  for b in mode do
    if b then
      r := r.push (.inl ins[ii]!)
      ii := ii + 1
    else
      r := r.push (.inr outs[oi]!)
      oi := oi + 1
  return r

def argPat : Exp ⊕ Pat → Pat
  | .inl e => expPat e
  | .inr p => p

def isReg : Exp → Bool
  | .reg _ => true
  | _ => false

/-- 2 つの節の最初の呼び出しが同じ述語で、入力が同じ位置と、食い違う形の位置だけでできているなら、
両方を呼べるモード（入力が同じ位置だけを入力にしたもの）。 -/
def switchCand (ps : Array Proc) (ci cj : Code) : Option (Nat × Array Bool) := do
  let m ← headMap ci cj
  let some (Instr.call p a os) := ci.body[0]? | none
  let some (Instr.call q b os') := cj.body[0]? | none
  let pp := ps[p]!
  let qp := ps[q]!
  guard (pp.key == qp.key && pp.dead == qp.dead)
  let xs := callArgs pp.mode a os
  let ys := callArgs qp.mode b os'
  let mut target := #[]
  let mut clashAt := false
  for (x, y) in xs.zip ys do
    match x, y with
    | .inl e, .inl f =>
      if alphaExp m e f then target := target.push true
      else if isReg e || isReg f then none
      else target := target.push false
    | _, _ =>
      if (match x with | .inl e => isReg e | _ => false) || (match y with | .inl e => isReg e | _ => false) then none
      target := target.push false
    if !target.back! && patClash (argPat x) (argPat y) then clashAt := true
  guard (clashAt && (target != pp.mode || target != qp.mode))
  return (p, target)

/-- 呼び出しを、モード `target`（今の入力の一部）に直す。 -/
def retarget (mode target : Array Bool) (ins : Array Exp) (outs : Array Pat) : Array Exp × Array Pat :=
  let xs := callArgs mode ins outs
  (xs.zip target).foldl (init := (#[], #[])) fun (ins', outs') (x, t) =>
    match x, t with
    | .inl e, true => (ins'.push e, outs')
    | x, _ => (ins', outs'.push (argPat x))

def exclusive (hs : Array (List Term)) : Bool := Id.run do
  for i in [0:hs.size] do
    for j in [i+1:hs.size] do
      if !(hs[i]!.zip hs[j]!).any (fun (a, b) => clash a b) then return false
  return true

/-- 索引: 名前の数がいちばん多い入力で引く。 -/
def mkIndex (p : Proc) : Proc := Id.run do
  let n := p.clauses.size
  let nin := p.mode.toList.filter id |>.length
  let fnAt (c : Code) (j : Nat) : Option Nat :=
    (c.head.find? (·.1 == j)).bind fun | (_, .fn f _) => some f | _ => none
  let mut best : Option Nat := none
  let mut bestN := 1
  for j in [0:nin] do
    let fs := (p.clauses.filterMap (fnAt · j)).toList.eraseDups
    if fs.length > bestN then
      best := some j
      bestN := fs.length
  let all := (List.range n).toArray
  match best with
  | none => return { p with all }
  | some j =>
    let fs := (p.clauses.filterMap (fnAt · j)).toList.eraseDups
    let dflt := all.filter fun i => (fnAt p.clauses[i]! j).isNone
    let mut index := {}
    for f in fs do
      index := index.insert f (all.filter fun i => match fnAt p.clauses[i]! j with
        | some f' => f' == f
        | none => true)
    return { p with all, idxArg := some j, index, dflt }

/-! ## 両立しない節

節 `i` と `j` が同じ入力で両方成功したとすると、頭の形はどちらも入力の値に等しい。答えが高々 1 つの手続きを
両方が同じ入力で呼んでいれば、出力も等しい。これらの等しさを単一化で集めて（変数は 2 つの節で別にする）、
失敗するか、両立しない 2 つの呼び出しが見つかれば、両方が成功することはない。

`matches[P, V, C, C2]` と `notMatch[P, V]` のような 2 つの呼び出しが両立しないことは、最大不動点で決める:
どの節の組も、同じ値を受ける入力の頭が食い違うか、本体に両立しない（と仮定した）呼び出しの組があること。
正しさは、2 つの導出の高さの和についての帰納法（本体の導出は低い）。呼び出しの出力は 1 つとは限らないので、
ここでは出力の等しさを使わない。 -/

inductive UTm where
  | var (x : Nat)
  | fn (f : Nat) (as : Array UTm)
  | int (n : Int)
  deriving Inhabited, BEq

abbrev USub := Std.HashMap Nat UTm

partial def UTm.ofPat (k : Nat) : Pat → UTm
  | .bind r | .test r => .var (r + k)
  | .fn f ps => .fn f (ps.map (ofPat k))
  | .int n => .int n

partial def UTm.ofV : V → UTm
  | .mk f as => .fn f (as.map ofV)
  | .int n => .int n

partial def UTm.ofExp (k : Nat) : Exp → UTm
  | .reg r => .var (r + k)
  | .const v => ofV v
  | .fn f es => .fn f (es.map (ofExp k))

partial def UTm.walk (s : USub) : UTm → UTm
  | .var x => match s[x]? with | some t => walk s t | none => .var x
  | t => t

partial def UTm.occurs (s : USub) (x : Nat) (t : UTm) : Bool :=
  match t.walk s with
  | .var y => x == y
  | .fn _ as => as.any (occurs s x)
  | .int _ => false

/-- 値は有限の木なので、出現検査に掛かれば等しくない。 -/
partial def UTm.unify (s : USub) (a b : UTm) : Option USub :=
  match a.walk s, b.walk s with
  | .var x, .var y => some (if x == y then s else s.insert x (.var y))
  | .var x, t | t, .var x => if t.occurs s x then none else some (s.insert x t)
  | .int m, .int n => if m == n then some s else none
  | .fn f as, .fn g bs =>
    if f == g && as.size == bs.size then (as.zip bs).foldlM (fun s (a, b) => unify s a b) s else none
  | _, _ => none

/-- 集めた等しさから、いつも等しいと言える。 -/
partial def UTm.same (s : USub) (a b : UTm) : Bool :=
  match a.walk s, b.walk s with
  | .var x, .var y => x == y
  | .int m, .int n => m == n
  | .fn f as, .fn g bs => f == g && as.size == bs.size && (as.zip bs).all fun (a, b) => same s a b
  | _, _ => false

/-- 手続き `p` と `q` を、入力の組 `eqs`（`p` の入力の番号と `q` の入力の番号）に同じ値を渡して呼ぶ。 -/
structure Meet where
  p : Nat
  q : Nat
  eqs : List (Nat × Nat)
  deriving BEq, Hashable

/-- 節の中の `=` の等しさ。 -/
def eqFacts (k : Nat) (c : Code) (s : USub) : Option USub :=
  c.body.foldlM (init := s) fun s i => match i with
    | .eq e p => UTm.unify s (.ofExp k e) (.ofPat k p)
    | .fail => none
    | _ => some s

/-- 2 つの節の本体の、呼び出しの組。 -/
def callPairs (ci cj : Code) : List ((Nat × Array Exp × Array Pat) × (Nat × Array Exp × Array Pat)) :=
  let calls (c : Code) := c.body.toList.filterMap fun | .call p is os => some (p, is, os) | _ => none
  (calls ci).flatMap fun a => (calls cj).map fun b => (a, b)

/-- 2 つの節が両方成功するとした時に、両立しなければならない呼び出しの組。`none` なら、組を見るまでもなく両立しない。
`eqs` は同じ値を受ける入力の組。`func` なら、同じ手続きを同じ入力で呼んだ出力は等しいとみる
（答えが高々 1 つの手続きだけを呼ぶ節の時）。 -/
partial def meets (func : Bool) (ci cj : Code) (eqs : List (Nat × Nat)) : Option (List Meet) := do
  let k := ci.nregs
  let mut s : USub := {}
  for (x, y) in eqs do
    if let (some (_, p), some (_, q)) := (ci.head.find? (·.1 == x), cj.head.find? (·.1 == y)) then
      s ← UTm.unify s (.ofPat 0 p) (.ofPat k q)
  s ← eqFacts 0 ci s
  s ← eqFacts k cj s
  let pairs := callPairs ci cj
  let eqIn (s : USub) (a b : Exp) : Bool := UTm.same s (.ofExp 0 a) (.ofExp k b)
  if func then
    -- 出力が等しいと分かると、ほかの呼び出しの入力も等しいと分かることがある。増えなくなるまで繰り返す
    let mut todo := pairs
    let mut changed := true
    while changed do
      changed := false
      let mut rest := []
      for ((p, is, os), (q, js, os')) in todo do
        if p == q && (is.zip js).all fun (a, b) => eqIn s a b then
          for (o, o') in os.zip os' do
            s ← UTm.unify s (.ofPat 0 o) (.ofPat k o')
          changed := true
        else rest := ((p, is, os), (q, js, os')) :: rest
      todo := rest
  return pairs.filterMap fun ((p, is, _), (q, js, _)) =>
    let eqs := is.toList.zipIdx.flatMap fun (a, x) =>
      js.toList.zipIdx.filterMap fun (b, y) => if eqIn s a b then some (x, y) else none
    if p == q || eqs.isEmpty then none else some ⟨p, q, eqs⟩

/-- `goals` の組と、そこから調べる必要のある組のうち、両立しないもの（最大不動点）。 -/
partial def disjoint (ps : Array Proc) (goals : List Meet) : Std.HashMap Meet Unit := Id.run do
  -- 組ごとに、節の組ごとの「どれか 1 つが両立しなければよい」呼び出しの組
  let mut need : Std.HashMap Meet (List (List Meet)) := {}
  let mut todo := goals
  while true do
    let m :: rest := todo | break
    todo := rest
    if need.contains m then continue
    let p := ps[m.p]!
    let q := ps[m.q]!
    -- 使えない手続きは節がそろっていないので、何も言えない
    let alts := if p.bad.isSome || q.bad.isSome then [[]] else
      p.clauses.toList.flatMap fun ci => q.clauses.toList.filterMap fun cj => meets false ci cj m.eqs
    need := need.insert m alts
    -- 両立することが決まっている組の先は調べない
    if !alts.any (·.isEmpty) then todo := alts.flatten ++ todo
  let mut live : Std.HashMap Meet Unit := need.fold (fun l m _ => l.insert m ()) {}
  let mut changed := true
  while changed do
    changed := false
    for (m, alts) in need do
      if live.contains m && !alts.all (·.any live.contains) then
        live := live.erase m
        changed := true
  return live

/-- どの 2 つの節も両立しない: 頭が重ならないか、`!` か反対の比較があるか、最初の呼び出しの出力で分かれるか、
呼び出しの出力まで等しいとみると食い違うか、両立しない呼び出しがある。
（呼ぶ手続きの答えが高々 1 つであることは、使う側（`finish`、`speculate`）が確かめる。） -/
def pairsOK (ps : Array Proc) (cs : Array Code) (hs : Array (List Term)) : Bool := Id.run do
  let mut alts : List (List Meet) := []
  for i in [0:cs.size] do
    for j in [i+1:cs.size] do
      let headClash := (hs[i]!.zip hs[j]!).any (fun (a, b) => clash a b)
      if !headClash && !hasCut cs[i]! && !guardClash cs[i]! cs[j]! &&
        !(sameFirst cs[i]! cs[j]! && firstClash cs[i]! cs[j]!) then
        match meets true cs[i]! cs[j]! (cs[i]!.head.toList.map fun (x, _) => (x, x)) with
        | none => pure ()
        | some [] => return false
        | some ms => alts := ms :: alts
  if alts.isEmpty then return true
  let live := disjoint ps alts.flatten
  return alts.all (·.any live.contains)

/-- 節ごとに、最初の呼び出しを使い回せる直前の節。 -/
def shares (cs : Array Code) : Array Code := Id.run do
  let mut out := cs
  for j in [0:cs.size] do
    let mut i := j
    while i > 0 do
      i := i - 1
      if sameFirst cs[i]! cs[j]! then
        out := out.set! j { cs[j]! with share := some i }
        break
  return out

/-- 調べる列が空になるまで、手続きを翻訳する。 -/
partial def drain (db : PrologFast.DB) : CM Unit := do
  let st ← get
  match st.todo with
  | [] => return
  | i :: rest =>
    set { st with todo := rest }
    let p := st.procs[i]!
    let cls := db.getD p.key #[]
    let mut codes := #[]
    let mut callees := #[]
    let mut hs := #[]
    let mut bad := none
    for c in cls do
      let r ← (tryCatch (Except.ok <$> mkClause db p.mode p.dead c) (fun e => pure (Except.error e)) : CM _)
      match r with
      | Except.ok (code, cs, h) =>
        codes := codes.push code
        callees := callees ++ cs
        hs := hs.push h
      | Except.error e =>
        bad := some s!"{p.key}: {e}"
        break
    let cs := callees.toList.eraseDups.toArray
    let q := mkIndex { p with clauses := codes, callees := cs, bad := bad }
    modify fun st => { st with procs := st.procs.set! i q, heads := st.heads.set! i hs }
    drain db

/-- 手続き `q` から呼べる手続き（`q` も）に、`f` のものがある。 -/
partial def reaches (f : Proc → Bool) (ps : Array Proc) (q : Nat) : Bool := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut todo := [q]
  while true do
    match todo with
    | [] => break
    | i :: rest =>
      todo := rest
      if seen.contains i then continue
      seen := seen.insert i ()
      if f ps[i]! then return true
      todo := ps[i]!.callees.toList ++ todo
  return false

/-- switch に直せる節の組を 1 つ探して直す。新しいモードの手続きが使えなければ直さない。 -/
def rewriteOne (db : PrologFast.DB) (i : Nat) : CM Bool := do
  let p := (← get).procs[i]!
  if p.bad.isSome then return false
  for j in [0:p.clauses.size] do
    for i' in [0:j] do
      let ci := p.clauses[i']!
      let cj := p.clauses[j]!
      if let some (q, target) := switchCand (← get).procs ci cj then
        let qp := (← get).procs[q]!
        -- `!` があると、`c[X, 2]` と `c[X, Y], Y = 2` は同じでない（`Y = 1` の節で決めてしまうことがある）
        if reaches (·.clauses.any hasCut) (← get).procs q then continue
        let q' ← request qp.key target qp.dead
        drain db
        let ps0 := (← get).procs
        if reaches (·.bad.isSome) ps0 q' then continue
        let fix (c : Code) : Code := match c.body[0]? with
          | some (Instr.call r ins outs) =>
            let (ins', outs') := retarget (ps0[r]!).mode target ins outs
            { c with body := c.body.set! 0 (Instr.call q' ins' outs') }
          | _ => c
        let cs := (p.clauses.set! i' (fix ci)).set! j (fix cj)
        let callees := (p.callees.push q').toList.eraseDups.toArray
        modify fun st => { st with procs := st.procs.set! i { p with clauses := cs, callees } }
        return true
  return false

/-- 直せる組がなくなるまで直す。 -/
partial def rewriteAll (db : PrologFast.DB) : CM Unit := do
  let n := (← get).procs.size
  let mut changed := false
  for i in [0:n] do
    if ← rewriteOne db i then changed := true
  if changed then rewriteAll db

/-- 命令 `i` が、答えが複数ありうる手続きを呼んで、すぐ `!` で決める形。1 つ目の答えだけでよいので、
答えが高々 1 つの手続きの中でも呼べる（出力の形が合わずに次の答えを求めることがない時だけ）。 -/
def onceAt (body : Array Instr) (i : Nat) : Bool :=
  match body[i]?, body[i + 1]? with
  | some (.call _ _ outs), some .cut => outs.size ≤ 16 && outs.all fun | .bind _ => true | _ => false
  | _, _ => false

/-- 決定性を調べる時に、答えが高々 1 つでないといけない手続き。 -/
def detCallees (p : Proc) : List Nat :=
  p.clauses.toList.flatMap fun c => c.body.toList.zipIdx.filterMap fun
    | (.call q _ _, i) => if onceAt c.body i then none else some q
    | _ => none

structure Prog where
  procs : Array Proc
  names : Array (Label × Nat)
  /-- 整数の値か計算を使う（自然数を数で表す表現と両立しない）。 -/
  ints : Bool := false
  /-- 答えが複数ありうる手続きの、1 つ目の答えだけを返す版（`firstOnly`）。 -/
  first : Std.HashMap Nat Nat := {}
  deriving Inhabited

/-- すぐ `!` で決める呼び出しを、1 つ目の答えだけの版にする。 -/
def useFirst (first : Std.HashMap Nat Nat) (body : Array Instr) : Array Instr :=
  body.mapIdx fun i ins => match ins with
    | .call q is os => if onceAt body i then .call (first.getD q q) is os else ins
    | _ => ins

/-- 1 つ目の答えだけの版（Mercury の commit）。`\+ attack[..]` のように、次の答えを求めない所で呼ぶ手続きは、
節を順に試して最初の成功を返すだけの関数にできる。条件は、どの節も、終わりの呼び出し以外は答えが高々 1 つで、
終わりの呼び出しも（出力の形が合わずに次の答えを求めることがなく）同じ版にできること（最大不動点）。 -/
def firstOnly (ps : Array Proc) : Array Proc × Std.HashMap Nat Nat := Id.run do
  let lastOK (c : Code) (i : Nat) : Bool := i + 1 == c.body.size && match c.body[i]! with
    | .call _ _ outs => outs.all fun | .bind _ => true | _ => false
    | _ => true
  let mut can := ps.map fun p => !p.amo && p.bad.isNone
  let mut changed := true
  while changed do
    changed := false
    for i in [0:ps.size] do
      if can[i]! then
        let ok := ps[i]!.clauses.all fun c => (List.range c.body.size).all fun k => match c.body[k]! with
          | .call q _ _ => ps[q]!.amo || onceAt c.body k || (lastOK c k && can[q]!)
          | _ => true
        if !ok then
          can := can.set! i false
          changed := true
  let mut first := {}
  let mut n := ps.size
  for i in [0:ps.size] do
    if can[i]! then
      first := first.insert i n
      n := n + 1
  let fixP (last : Bool) (p : Proc) : Proc :=
    let clauses := p.clauses.map fun c =>
      let body := useFirst first c.body
      let body := if last then match body.back? with
          | some (.call q is os) => body.set! (body.size - 1) (.call (first.getD q q) is os)
          | _ => body
        else body
      { c with body }
    let callees := (clauses.toList.flatMap fun c => c.body.toList.filterMap fun | .call q _ _ => some q | _ => none).eraseDups
    { p with clauses, callees := callees.toArray }
  let copies := (Array.range ps.size).filterMap fun i =>
    if can[i]! then some { fixP true ps[i]! with amo := true } else none
  return (ps.map (fixP false) ++ copies, first)

/-- 使えない手続きを呼ぶ手続きも使えない。答えが高々 1 つの手続きを決める（最大不動点）。 -/
def finish (st : CState) : Prog := Id.run do
  let mut ps := st.procs
  let mut changed := true
  while changed do
    changed := false
    for i in [0:ps.size] do
      let p := ps[i]!
      if p.bad.isNone then
        if let some j := p.callees.find? fun j => ps[j]!.bad.isSome then
          ps := ps.set! i { p with bad := some s!"{ps[j]!.bad.get!}（{p.key} から呼ぶ）" }
          changed := true
  for i in [0:ps.size] do
    let p := ps[i]!
    let hs := st.heads[i]!
    let ok := pairsOK ps p.clauses hs
    ps := ps.set! i { p with excl := exclusive hs, pairsOK := ok, amo := ok, clauses := shares p.clauses }
  changed := true
  while changed do
    changed := false
    for i in [0:ps.size] do
      let p := ps[i]!
      if p.amo && (detCallees p).any (fun j => !ps[j]!.amo) then
        ps := ps.set! i { p with amo := false }
        changed := true
  let (qs, first) := firstOnly ps
  return { procs := qs, names := st.names, ints := st.ints, first }

/-- 問い合わせの変数の出てくる回数。捨てる変数（`drop`）は答えに出さないので、ゴールの中だけを数える。 -/
def queryOcc (nq : Nat) (goal : Term) (drop : Array Bool) : Array Nat :=
  let occ := countVars (Array.replicate nq 0) goal
  occ.mapIdx fun v n => if drop.getD v false then n else n + 1

/-- 問い合わせの答えの式。捨てる変数は名前 `_` の定数にする（表示しない）。 -/
def queryOuts (nq : Nat) (g : Array Bool) (drop : Array Bool) : CM (Array Exp) :=
  (List.range nq).toArray.mapM fun v =>
    if drop.getD v false && !g[v]! then do return .const (.mk (← sym (.sym "_") 0) #[])
    else mkExp g (.var v)

/-- 問い合わせを翻訳する。問い合わせの変数は `0 .. nq-1` で、終わりにすべて決まっていないといけない
（`drop` の変数（名前が `_`、答えに出さない）は決まらなくてよい）。 -/
def compileQuery (P : Program) (nq : Nat) (goal : Term) (drop : Array Bool := #[]) : Except String (Prog × Code) :=
  let (P, qs) := desugar P [goal]
  let goal := qs.headD goal
  let db := PrologFast.mkDB P
  let m : CM Code := do
    let (is, _, g) ← mkGoal db (queryOcc nq goal drop) (Array.replicate nq false) goal (#[], #[])
    let outs ← queryOuts nq g drop
    drain db
    rewriteAll db
    return { nregs := nq, head := #[], body := is, outs }
  match (m.run).run {} with
  | (.error e, _) => .error e
  | (.ok code, st) =>
    let prog := finish st
    match code.body.findSome? fun | .call p _ _ => prog.procs[p]!.bad | _ => none with
    | some e => .error e
    | none => .ok (prog, { code with body := useFirst prog.first code.body })

/-- 問い合わせをまとめて翻訳する（手続きの表を共有する。C に書き出す時、手続きを 1 回だけ書くため）。
問い合わせごとに、翻訳できればその中身、できなければ理由。 -/
def compileQueries (P : Program) (qs : List (Nat × Term × Array Bool)) : Prog × List (Except String Code) :=
  let (P, gs) := desugar P (qs.map (·.2.1))
  let qs := (qs.zip gs).map fun ((nq, _, drop), g) => (nq, g, drop)
  let db := PrologFast.mkDB P
  let one (nq : Nat) (goal : Term) (drop : Array Bool) : CM (Except String Code) :=
    tryCatch (do
      let (is, _, g) ← mkGoal db (queryOcc nq goal drop) (Array.replicate nq false) goal (#[], #[])
      let outs ← queryOuts nq g drop
      return Except.ok { nregs := nq, head := #[], body := is, outs })
      (fun e => pure (Except.error e))
  let m : CM (List (Except String Code)) := do
    let cs ← qs.mapM fun (nq, goal, drop) => one nq goal drop
    drain db
    rewriteAll db
    return cs
  match (m.run).run {} with
  | (.error e, _) => ({ procs := #[], names := #[] }, qs.map fun _ => .error e)
  | (.ok cs, st) =>
    let prog := finish st
    (prog, cs.map fun
      | .ok code =>
        match code.body.findSome? fun | .call p _ _ => prog.procs[p]!.bad | _ => none with
        | some e => .error e
        | none => .ok { code with body := useFirst prog.first code.body }
      | .error e => .error e)

end PrologMercury
