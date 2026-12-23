import Fp.Translate

/-! # 等式を、述語の節に直す

`n` 個の入力の関数は、出力を足した述語にする。出力が 2 つ以上（`-> M : nat, even[M]`）なら、関数は組を返す。
組は計算の途中にだけあり、値にはならない（関数の結果、`let` の右、`case` の対象にだけ書ける）。

- 入れ子の呼び出しは、内側から左から右の順に（値呼び）、本体のゴールにする
- `let` は、式の値を変数に置き換える。式は 1 度だけ計算する
- `case`（`if` も）は、対象の変数がどれも頭の入力の変数なら、その場で節を分ける。途中の結果が入るなら、
  使う変数を入力に取る補助の関数を作り、その頭で分ける。停止性が通らなければ、変数に分ける前の入力ごと渡す
  形で作り直す（`packs`）。`case` の後の計算は、それぞれの場合の中に入れる。
  そのため補助の関数の出力の型は、いつも元の関数の出力の型になる
- 等式と `case` の場合は、上から順に試す。前の場合が受ける入力を後の場合から除いて、重ならない節にする
  （`subtract`）。核は「出力がある」ことだけを確かめるので、答えが 1 つに決まることは、ここが受け持つ

- 関数を返す関数は、入力を増やした関数にする（`Fn.given`）。等式の右の値に、増やした入力を渡す
- データに入れる関数は、`fun` や名前ごとの構成子（`clo1[使う変数..]`）にする。関数の型 `nat -> nat` を、その構成子を
  並べた値の型 `fn1` と読み、呼ぶ時は、構成子ごとに元の関数を呼ぶ関数 `apply1` を使う（`closeAs`、`applyClauses`）

補助の関数の入力の型と、除く時の構成子は、lean-union-dependent の検査器の型付けから決める。推論を間違えても、
できた節は検査器と核が調べるので、型の合わない関数が通ることはない。
この翻訳が等式の意味を保つことは、まだ証明していない。 -/
namespace Fp
open Mixfix
open Prolog (Term isVarName toTerm)
open UDep (Env Sig Arg St resolve walk)

/-- 名前を番号にした式。 -/
inductive Exp where
  | var (x : Nat)
  /-- 構成子か、関数の呼び出し（`call`）。`src` は元の式。 -/
  | app (call : Bool) (name : String) (args : List Exp) (src : Tree)
  /-- 関数を表す変数の呼び出し `F[X]`。 -/
  | apply (f : Nat) (args : List Exp) (src : Tree)
  /-- 式の値の関数を呼ぶ `(f[X]) Y`。 -/
  | appE (f : Exp) (args : List Exp) (src : Tree)
  /-- 入力の先頭だけを渡した、関数か構成子（`inc`、`plus[N]`）。 -/
  | part (name : String) (args : List Exp) (src : Tree)
  /-- `fun X Y => body`。入力ごとに、パターンと、書いてあれば型。`id` は場合の通し番号。
  `env` は外の変数（表示に使う）。 -/
  | lam (ps : List (Term × Option Term)) (body : Exp) (id : Nat) (src : Tree) (env : List (String × Nat))
  /-- 計算の済んだ値。 -/
  | val (t : Term)
  | letE (x : Nat) (e body : Exp)
  /-- `what` は `case` か `if`。場合ごとに、パターン、式、通し番号（書いた場所を表す）。 -/
  | caseE (what : String) (pos : Pos) (e : Exp) (arms : List (Term × Exp × Nat))
  deriving Inhabited

/-- 関数の値。計算の途中にだけあり、項の中では `#fun` に番号を付けた名前で表す（`CS.funs`）。関数を受け取る
入力に渡す所で、述語の名前、部分適用、`fun` から作った補助の関数のどれかに直す。 -/
inductive FunV where
  /-- 入力の先頭を渡した、関数か構成子。 -/
  | part (name : String) (args : List Term) (src : Tree)
  /-- 入力の先頭を渡した、関数を表す変数。`rest` は残りの入力の数。 -/
  | var (f : Nat) (args : List Term) (rest : Nat) (src : Tree)
  | lam (ps : List (Term × Option Term)) (body : Exp) (id : Nat) (src : Tree) (env : List (String × Nat))

def FunV.src : FunV → Tree
  | .part _ _ s | .var _ _ _ s | .lam _ _ _ s _ => s

/-- データに入れた関数。値は `ctor[使う変数..]` で、呼ぶと `fn[使う変数.., 入力..]` を計算する。 -/
structure Clo where
  ctor : String
  ty : FnTy
  fn : String
  /-- 使う変数の型。 -/
  caps : List Term
  /-- 表示する式。変数 `i` は、`i` 番目の使う変数の値。 -/
  shown : Term
  line : Nat

/-- 作っている途中の節。項は `σ` で置き換えて読む。 -/
structure Ctx where
  /-- 述語としての名前と、入力。 -/
  name : String
  ins : List Term
  goals : List Term := []
  σ : List (Nat × Term) := []
  line : Nat

structure CS where
  env : Env
  /-- 変数の名前。添字が変数の番号。等式の関数ごとに振り直す。 -/
  names : Array String := #[]
  /-- 今の等式で使った名前。 -/
  taken : List String := []
  /-- 今の等式で使える、入力の型にだけ出てくる索引（`D : plus[M, N, R]` の `R` など）。頭には現れないが、
  検査器が型の中の同じ名前の変数とつなぎ、実行時にも暗黙の入力として渡る。 -/
  impl : List Nat := []
  /-- 場合分けのために作った変数。 -/
  made : List Nat := []
  temps : List (String × Tree) := []
  nextTemp : Nat
  /-- できた節（新しい順）。 -/
  out : List UDep.PClause := []
  /-- 補助の関数の名前と、エラーで見せる言葉。 -/
  aux : List (String × String) := []
  /-- 今の関数と、補助の関数がどの関数のものか。 -/
  cur : String × Nat := ("", 0)
  curOuts : Nat := 1
  /-- 今作っている述語の出力の型を、まだ知らない（節ができてから推論する）。 -/
  unknown : Bool := false
  funs : Array FunV := #[]
  /-- `fun` から作った関数の数。 -/
  lams : Nat := 0
  origin : List (String × (String × Nat)) := []
  /-- `case` の場合の場所と、どれかの入力が届いた番号。 -/
  arms : Array Pos := #[]
  reached : List Nat := []
  clos : List Clo := []
  /-- データの中の関数の種類を見て、場合を分けた。 -/
  sawFn : Bool := false
  /-- 今の等式の入力の、関数を表す変数。変数、呼ぶ時の入力の数、入力の位置。 -/
  preds : List (Nat × Nat × Nat) := []

structure Env' where
  ns : Names
  ops : Ops
  nums : Option (String × String)
  /-- 補助の関数に、入力を変数に分けずに渡す関数（名前と、入力の数）。 -/
  packed : List (String × Nat) := []

abbrev C := ReaderT Env' (StateT CS (Except String))

instance {α} : Inhabited (C α) := ⟨fun _ _ => .error "（内部の誤り）"⟩

def failAt {α} (p : Pos) (msg : String) : C α := throw s!"{p}: {msg}"

/-- 今の等式で使っていない名前の変数を作る。 -/
def newVar (name : String) : C Nat := do
  let s ← get
  let rec go : Nat → String → String
    | 0, x => x
    | k + 1, x => if s.taken.contains x then go k (x ++ "'") else x
  let x := go s.taken.length name
  set { s with names := s.names.push x, taken := x :: s.taken }
  return s.names.size

/-! ## 組 -/

def tupLabel : Label := .sym "#tup"

def tup : List Term → Term
  | [t] => t
  | ts => .node none tupLabel ts

def untup : Term → List Term
  | .node _ (.sym "#tup") ts => ts
  | t => [t]

/-- 表示のために、組を `A, B` に戻す。 -/
def showTup (t : Term) : Term :=
  let rec go : List Term → Term
    | [] => .node none (.sym "_") []
    | [t] => t
    | t :: ts => .node none (.mix "_,_") [t, go ts]
  go (untup t)

/-! ## 名前を番号にする -/

/-- パターン。同じ名前は同じ変数。`ann` なら、判断の注釈 `(D : even[N])` を許す。 -/
partial def pattern (ann : Bool) (bound : List (String × Nat)) (t : Tree) : C (Term × List (String × Nat)) := do
  let ns := (← read).ns
  match t with
  | .node sp l cs =>
    if let .sym n := l then
      if n == "_" && cs.isEmpty then return (.var (← newVar "W"), bound)
      if isVarName n && cs.isEmpty then
        if let some i := bound.lookup n then return (.var i, bound)
        let i ← newVar n
        return (.var i, (n, i) :: bound)
      if isVarName n then failAt sp.start s!"パターンの中では、関数 '{n}' を呼べません"
      if ns.isKeyword n cs.length then failAt sp.start "この形はパターンに書けません"
      if let some f := ns.fn? n cs.length then
        failAt sp.start s!"パターンの中では、関数 '{f.name}' を呼べません"
    if let .mix p := l then
      unless ann do
        failAt sp.start (if p == "_:_" then "case のパターンに、判断の注釈は書けません" else s!"'{p}' はパターンに書けません")
    let mut as := []
    let mut bound := bound
    for c in cs do
      let (a, b) ← pattern ann bound c
      as := as ++ [a]
      bound := b
    return (.node (some sp) l as, bound)

/-- `fun` の入力に書いた型。大文字の名前は、値の変数か、今の関数の型の変数。 -/
partial def tyTerm (env : List (String × Nat)) : Tree → C Term
  | .node sp (.sym n) [] => return match env.lookup n with
    | some i => .var i
    | none => .node (some sp) (.sym n) []
  | .node sp (.mix "_->_") _ => failAt sp.start "fun の入力に、関数の型はまだ書けません"
  | .node sp l cs => return .node (some sp) l (← cs.mapM (tyTerm env))

/-- `X Y Z` の並び。 -/
partial def spaced : Tree → List Tree
  | .node _ (.mix "__") [a, b] => spaced a ++ [b]
  | t => [t]

partial def expr (env : List (String × Nat)) (t : Tree) : C Exp := do
  let ns := (← read).ns
  let bad {α} (p : Tree) (msg : String) : C α := failAt p.ann.start msg
  let arm (p e : Tree) : C (Term × Exp × Nat) := do
    noCallC ns p
    let mut ps := []
    let mut b := []
    for q in UDep.commas p do
      let (q', b') ← pattern false b q
      ps := ps ++ [q']
      b := b'
    let p' := tup ps
    let e' ← expr (b ++ env) e
    return (p', e', ← newArm p.ann.start)
  match t with
  | .node sp (.sym n) cs =>
    if ns.isKeyword n cs.length then
      match n, cs with
      | "let_in_", [b, body] =>
        let some (x, e) := binding? b | bad b "let の後は、変数 = 式 の形にします"
        let e' ← expr env e
        match x with
        | .node _ (.sym x) [] =>
          if isVarName x then
            let i ← newVar x
            return .letE i e' (← expr ((x, i) :: env) body)
        | _ => pure ()
        return .caseE "let" sp.start e' [← arm x body]
      | "if_then_else_", [c, a, b] =>
        unless ns.ctors.contains ("true", 0) && ns.ctors.contains ("false", 0) do
          bad t "if を使うには、bool ::= true | false のように、構成子 true と false の宣言が要ります"
        let k (n : String) (e : Tree) : C (Term × Exp × Nat) := do
          let e' ← expr env e
          let id := (← get).arms.size
          -- 使わない枝があっても（`if true then ..`）断らない
          modify fun s => { s with arms := s.arms.push e.ann.start, reached := id :: s.reached }
          return (.node none (.sym n) [], e', id)
        return .caseE "if" sp.start (← expr env c) [← k "true" a, ← k "false" b]
      | "case_of_", [e, as] =>
        let e' ← expr env e
        let as' ← (UDep.bars as).mapM fun
          | .node _ (.sym "_=>_") [p, e] => arm p e
          | a => bad a "case の場合は、パターン => 式 の形にします（場合の式の中の case は括弧に入れます）"
        return .caseE "case" sp.start e' as'
      | "fun_", [.node _ (.sym "_=>_") [xs, e]] =>
        let mut ps := []
        let mut b := []
        for x in spaced xs do
          noCallC ns x
          let (p, ty) ← match x with
            | .node _ (.mix "_:_") [p, ty] => pure (p, some (← tyTerm env ty))
            | p => pure (p, none)
          let (p', b') ← pattern false b p
          ps := ps ++ [(p', ty)]
          b := b'
        let id ← newArm xs.ann.start
        return .lam ps (← expr (b ++ env) e) id t env
      | "fun_", _ => bad t "無名関数は、fun X => 式 か fun X Y => 式 の形にします"
      | _, _ => bad t "この形は式の中に書けません"
    if n == "_" && cs.isEmpty then bad t "等式の右に '_' は書けません"
    for c in cs do if (UDep.commas c).length > 1 then bad c tupleMsg
    -- `N + _` は、`_` を入力に取る関数
    let mut holes := []
    let mut as := []
    for c in cs do
      if isHole c then
        let h ← newVar "X"
        holes := holes ++ [h]
        as := as ++ [.var h]
      else as := as ++ [← expr env c]
    let call := (ns.fn? n cs.length).isSome
    let whole ← if isVarName n then do
        let some i := env.lookup n | bad t s!"右辺の変数 '{n}' が左辺にありません"
        pure (if cs.isEmpty then .var i else .apply i as t)
      else do
        let rule := match (← get).env.ktor? n with
          | some k => k.isRule && cs.length < k.args.length
          | none => false
        if ns.partialUse n cs.length || rule then
          if !holes.isEmpty then bad t s!"'{n}' の入力の数が足りません"
          return .part n as t
        unless call do
          if let some e := badUse ns n cs.length then bad t e
        pure (.app call n as t)
    if holes.isEmpty then return whole
    -- `_` が後ろにだけ並ぶなら、補助の関数は要らない
    let given := cs.length - holes.length
    if !isVarName n && (cs.take given).all (!isHole ·) then return .part n (as.take given) t
    return .lam (holes.map (.var ·, none)) whole (← newArm sp.start) t env
  | .node _ (.mix "_,_") _ =>
    let ts := UDep.commas t
    -- `let X = E in A, B` は `(let X = E in A), B` と読まれる
    for (c, i) in ts.zipIdx do
      if let .node _ (.sym "let_in_") [b, _] := c then
        if let some (p, _) := binding? b then
          if ((ts.drop (i + 1)).flatMap varsOf).any fun x => (varsOf p).contains x && (env.lookup x).isNone then
            bad c "let の中で組を返す時は、括弧に入れます: let X = 式 in (A, B)"
    for c in ts do if (UDep.commas c).length > 1 then bad c tupleMsg
    return .app false "#tup" (← ts.mapM (expr env)) t
  | .node _ (.mix "__") [f, a] =>
    if (UDep.commas a).length > 1 then bad a tupleMsg
    return .appE (← expr env f) [← expr env a] t
  | .node _ (.mix p) _ => bad t s!"'{p}' は式の中に書けません"
  | _ => bad t "この形は式の中に書けません"
where
  newArm (p : Pos) : C Nat := do
    let id := (← get).arms.size
    modify fun s => { s with arms := s.arms.push p }
    return id
  noCallC (ns : Names) (p : Tree) : C Unit := do
    if let some (.node sp (.sym n) _) := findCall ns p then
      failAt sp.start s!"パターンの中では、関数 '{n}' を呼べません"

/-! ## 型付け -/

/-- 述語としての名前。引数の数が違う同じ名前があれば、読み込みが `f/3` に付け替えている。 -/
def predName (env : Env) (n : String) (k : Nat) : String :=
  ((env.sigs.find? fun s => UDep.plainName s.name == n && s.ins.length == k).map (·.name)).getD n

def Ctx.head (c : Ctx) (outs : List Term) : Term := .node none (.sym c.name) (c.ins.map (resolve c.σ) ++ outs)

/-- 節の変数の名前。この節に出てこない変数の名前は消す（検査器は、型の暗黙の変数と同じ名前をつなぐため）。
場合分けで作った変数は、同じものを指すパターンの変数の名前で呼ぶ。 -/
def clauseNames (σ : List (Nat × Term)) (ts : List Term) (more : List Nat := []) : C (List String) := do
  let s ← get
  let vs := (more ++ ts.flatMap Term.vars).eraseDups
  let alias := (List.range s.names.size).filterMap fun p =>
    if s.made.contains p then none else match walk σ (.var p) with
      | .var y => if y != p && s.made.contains y then some (y, s.names[p]!) else none
      | _ => none
  return (List.range s.names.size).map fun i =>
    if vs.contains i then (alias.lookup i).getD s.names[i]! else ""

def ctxOf (c : UDep.PClause) : C UDep.Ctx := return { env := (← get).env, ops := (← read).ops, self := 0, c }

/-- 節の本体の後の、型の状態。初めの `nIns` 個が入力。 -/
def typingClause (d : UDep.PClause) (nIns : Nat) : C (List (UDep.ISig × St)) := do
  let x ← ctxOf d
  let some p := UDep.sigOf x.env d.head | throw s!"{d.line} 行の節: 型がありません"
  let .node _ _ as := d.head | throw s!"{d.line} 行の節: 頭が関数ではありません"
  let ins := as.take nIns
  let outs := as.drop nIns
  let body := d.body
  let hs ← UDep.checkHead x p ins outs
  let mut res := []
  for ((ps, _), h) in hs do
    let mut cur : List (List Term × St) := [([], h)]
    let mut used := (ins.map UDep.stripAnn).flatMap Term.vars
    for g in body do
      let (c', u) ← UDep.goalStep x used cur g
      cur := c'
      used := u
    res := res ++ cur.map fun (_, st) => (ps, st)
  return res

/-- 今までのゴールの後の、型の状態。`outs` は、結果を表す変数。 -/
def typing (c : Ctx) (goals : Bool) (outs? : Option (List Nat) := none) : C (List (UDep.ISig × St)) := do
  let s ← get
  let ids := outs?.getD ((List.range s.curOuts).map (s.names.size + ·))
  let head := c.head (ids.map Term.var)
  let body := if goals then c.goals.map (resolve c.σ) else []
  let names ← clauseNames c.σ (head :: body) s.impl
  typingClause { head, body, names := names ++ (List.range s.curOuts).map (fun _ => ""), line := c.line } c.ins.length

/-! ## 上から順に試す -/

def unify? (σ : List (Nat × Term)) (a b : Term) : Option (List (Nat × Term)) :=
  (UDep.unifySt { σ, flexFrom := 0 } a b).map (·.σ)

/-- 型 `T` の値として直に入る、データの関数の型。決まっていない型では、`all` ならすべて。 -/
partial def arrowsOf (env : Env) (fs : List FnTy) (fuel : Nat) (all : Bool) (T : Term) : List FnTy :=
  if fuel == 0 then [] else
  match UDep.shape env T with
  | .union a b => arrowsOf env fs (fuel - 1) all a ++ arrowsOf env fs (fuel - 1) all b
  | .inter a _ => arrowsOf env fs (fuel - 1) all a
  | .data d as => match fs.find? (·.ty == d.name) with
    | some f => [f]
    | none => arrowsOf env fs (fuel - 1) all (UDep.unfold d as)
  | .var _ | .top => if all then fs else []
  | _ => []

/-- 頭の入力の変数 `y` を、型に合う構成子の形で置き換えた節。`none` は、型の変数の値なので分けられない。 -/
def splitOn (c : Ctx) (y : Nat) : C (Option (List Ctx)) := do
  let env := (← get).env
  let mut shapes : List (Label × Nat) := []
  for (_, st) in ← typing c false do
    let st := { st with flexFrom := 0 }
    let some T := UDep.typeOf? st y | return none
    let some ks := UDep.candidates env 20 (resolve st.σ T) | return none
    let fs := arrowsOf env (← read).ns.fnTys 20 false (resolve st.σ T)
    unless fs.isEmpty do modify fun s => { s with sawFn := true }
    for (l, n) in ks.eraseDups do
      if shapes.any (·.1 == l) then continue
      let m : UDep.M Unit := do
        let vs ← UDep.newVars n
        let t := Term.node none l vs
        UDep.M.modify fun s => { s with Γ := s.Γ.filter (·.1 != y) }
        discard (UDep.check env .pat (UDep.fuelOf t) t T)
        UDep.unify (.var y) t
        UDep.propagate env
      unless (m st).isEmpty do shapes := shapes ++ [(l, n)]
  let cs ← shapes.mapM fun (l, n) => do
    let k := match l with | .sym s => ((env.ktor? s).map (·.nimpl)).getD 0 | _ => 0
    let vs ← (List.range (n - k)).mapM fun _ => newVar "V"
    modify fun s => { s with made := vs ++ s.made }
    return { c with σ := (y, .node none l (vs.map .var)) :: c.σ }
  return some cs

/-- `σ` は値 `v` とパターンの単一化。変数が 1 対 1 に対応するだけなら、パターンは `v` のすべてを受ける。 -/
def takesAll (σ : List (Nat × Term)) (v : Term) : Bool :=
  let reps := v.vars.eraseDups.map fun y => walk σ (.var y)
  let vs := reps.filterMap fun | .var z => some z | _ => none
  vs.length == reps.length && vs.eraseDups.length == vs.length

/-- 節 `c` の値 `v` から、前の場合 `p` が受けるものを除く。`v` の変数は、頭の入力の変数。 -/
partial def subtract (err : String → C Unit) (v p : Term) (c : Ctx) : C (List Ctx) := do
  let some σ' := unify? c.σ v p | return [c]
  let ys := (resolve c.σ v).vars.eraseDups
  let split := ys.find? fun y => match walk σ' (.var y) with | .node .. => true | _ => false
  match split with
  | some y =>
    match ← splitOn c y with
    | some cs => return (← cs.mapM (subtract err v p)).flatten
    | none => err "型の変数の値は、場合に分けられません"; return []
  | none =>
    unless takesAll σ' (resolve c.σ v) do
      err "前の場合に同じ変数が 2 度あり、残りの場合を分けられません"
    return []

/-! ## 関数の値 -/

/-- 関数の値を表す項。 -/
def newFun (f : FunV) : C Term := do
  let n := (← get).funs.size
  modify fun s => { s with funs := s.funs.push f }
  return .node none (.sym s!"#fun{n}") []

def funOf (c : Ctx) (t : Term) : C (Option FunV) := do
  match walk c.σ t with
  | .node _ (.sym n) [] =>
    let fs := (← get).funs
    return if n.startsWith "#fun" then (n.drop 4).toNat?.bind (fs[·]?) else none
  | _ => return none

def noFun (c : Ctx) (t : Term) (msg : String) : C Unit := do
  if let some f ← funOf c t then failAt f.src.ann.start msg

def dataMsg : String := "関数の値は、場合に分けられません（変数で受けて、呼びます）"

/-- まだ直していない関数の値が、項の中にあるか。 -/
partial def hasFun : Term → Bool
  | .node _ (.sym n) as => n.startsWith "#fun" || as.any hasFun
  | .node _ _ as => as.any hasFun
  | .var _ => false

/-- 関数を表す入力の変数を、関数の値にする（データに入れる所で使う）。 -/
def wrapPred (c : Ctx) (src : Tree) (t : Term) : C Term := do
  match walk c.σ t with
  | .var y => match (← get).preds.lookup y with
    | some (n, _) => newFun (.var y [] n src)
    | none => return t
  | _ => return t

/-- 構成子 `l` の、型 `T` の中での引数の型の候補。決まらない所は `top`。 -/
partial def argTypes (env : Env) (fuel : Nat) (l : Label) (n : Nat) (T : Term) : List (List Term) :=
  if fuel == 0 then [] else
  let any : Term := .node none (.sym "top") []
  match UDep.shape env T with
  | .union a b => argTypes env (fuel - 1) l n a ++ argTypes env (fuel - 1) l n b
  | .inter a _ => argTypes env (fuel - 1) l n a
  | .data d as => argTypes env (fuel - 1) l n (UDep.unfold d as)
  | .con l' Ts => if l == l' && Ts.length == n then [Ts] else []
  | .fam .. => [List.replicate n any]
  | .bot => []
  | .var _ | .top =>
    match env.datas.flatMap fun d => d.alts.filterMap fun
        | .node _ l' Ts => if l == l' && Ts.length == n then some (Ts.map (·.sub fun _ => any)) else none
        | _ => none with
    | [] => [List.replicate n any]
    | r => r

/-- 関数 `f` の入力 `i` を値の型にして、翻訳し直すことを頼む印（`load` が読む）。 -/
def asDataMark : String := "#data"

def FnTy.show (ops : Ops) (f : FnTy) : String :=
  let (t, names) := toTerm [] f.tree
  s!"({UDep.showTy ops names t})"

/-- 式の中で決まる変数。 -/
partial def Exp.binders : Exp → List Nat
  | .var _ | .val _ => []
  | .app _ _ as _ | .apply _ as _ | .part _ as _ => as.flatMap binders
  | .appE f as _ => f.binders ++ as.flatMap binders
  | .lam ps e _ _ _ => ps.flatMap (·.1.vars) ++ e.binders
  | .letE x a b => x :: (a.binders ++ b.binders)
  | .caseE _ _ e arms => e.binders ++ arms.flatMap fun (p, e, _) => p.vars ++ e.binders

partial def Exp.rename (f : Nat → Nat) : Exp → Exp
  | .var x => .var (f x)
  | .val t => .val (t.sub (.var <| f ·))
  | .app c n as s => .app c n (as.map (rename f)) s
  | .apply x as s => .apply (f x) (as.map (rename f)) s
  | .part n as s => .part n (as.map (rename f)) s
  | .appE g as s => .appE (g.rename f) (as.map (rename f)) s
  | .lam ps e i s env => .lam (ps.map fun (p, t) => (p.sub (.var <| f ·), t.map (·.sub (.var <| f ·)))) (e.rename f) i s
      (env.map fun (n, x) => (n, f x))
  | .letE x a b => .letE (f x) (a.rename f) (b.rename f)
  | .caseE w p e arms => .caseE w p (e.rename f) (arms.map fun (p, e, i) => (p.sub (.var <| f ·), e.rename f, i))

/-- 同じ `fun` を 2 度使っても変数がぶつからないように、中で決まる変数を新しくする。 -/
def freshLam (ps : List (Term × Option Term)) (body : Exp) : C (List (Term × Option Term) × Exp) := do
  let old := (ps.flatMap (·.1.vars) ++ body.binders).eraseDups
  let new ← old.mapM fun x => do newVar ((← get).names[x]!)
  let m := old.zip new
  let f (x : Nat) := (m.lookup x).getD x
  return (ps.map fun (p, t) => (p.sub (.var <| f ·), t), body.rename f)

/-- そのまま述語の値として渡せる形（変数か、述語の名前と先頭の入力）。だめなら、補助の関数が要る。 -/
partial def direct? (c : Ctx) (t : Term) : C (Option Term) := do
  match ← funOf c t with
  | none => return some (resolve c.σ t)
  | some (.part n as src) =>
    unless (← read).ns.fns.any (·.name == n) do return none
    -- データとして渡す入力に関数の値があれば、呼び出しの中で直す
    let env := (← get).env
    let poss := env.sigs.filter fun q => UDep.plainName q.name == n && q.ins.length > as.length
    let preds := (← get).preds
    for (a, i) in as.zipIdx do
      let isPred := poss.any fun q => ((q.ins[i]?).bind fun x => UDep.predTy? x.ty).isSome
      if !isPred && (hasFun (resolve c.σ a) || (match walk c.σ a with
          | .var y => (preds.lookup y).isSome
          | _ => false)) then return none
    let as' ← as.mapM (direct? c)
    if as'.all (·.isSome) then return some (.node (some src.ann) (.sym n) (as'.filterMap id)) else return none
  | some _ => return none

/-- 呼ぶ相手。関数の名前か、関数を表す変数。 -/
inductive Callee where
  | fn (q : Sig)
  | var (f : Nat)

/-- まだ直していない関数の値が渡される入力の、型の候補（単一化の後の形）。すぐ渡せる入力の型と、`tail` なら
今の関数の結果の型から決める。`known` 以上の番号は型付けの中の変数で、値の決まっていないものを一緒に返す。 -/
def expected (c : Ctx) (callee : Callee) (what : String) (vs : List (Term × Option Term))
    (anns : List (List (Option Term))) (tail : Bool) : C (List (List Term × List Nat)) := do
  let env := (← get).env
  let hint := tail && !(← get).unknown
  let some (ps, st) := (← typing c true).head? | return []
  let x ← ctxOf { head := .var 0, body := [], names := (← get).names.toList, line := c.line }
  let types : UDep.M (List (Option Term × Term) × List (Option Term × Term)) := do
    match callee with
    | .fn q =>
      let q ← UDep.instSig q
      let f (a : Arg) := (a.binder.map Term.var, a.ty)
      return (q.ins.map f, q.outs.map f)
    | .var y =>
      let s ← UDep.M.get
      let some pt := (UDep.typeOf? s y).bind fun T => UDep.predTy? (resolve s.σ T) | UDep.M.fail
      let pt := pt.freshen (← UDep.newVars pt.locals.length)
      return (pt.ins, pt.outs)
  let isVar : Term → Bool := fun | .var _ => true | _ => false
  let prep : UDep.M (List (Option Term × Term) × List (Option Term × Term)) := do
    let (ins, outs) ← types
    for ((b, _), (_, d)) in ins.zip vs do
      if let (some b, some d) := (b, d) then UDep.unify b d
    return (ins, outs)
  -- すぐ渡せる入力を、変数、構成子の順に調べる
  let some ((ins, outs), st) := (prep st).head? | throw s!"{c.line} 行の節: {what} が呼べません"
  let known := (ins.zip vs).filterMap fun ((_, T), (_, d)) => d.map (·, T)
  let mut sts := [st]
  for (d, T) in known.filter (isVar ·.1) ++ known.filter (!isVar ·.1) do
    let next := sts.flatMap fun s => (UDep.check env .body (UDep.fuelOf d) d T s).map (·.2)
    if next.isEmpty then throw (UDep.explain x s!"{what} の入力" d T (sts.headD st))
    sts := next
  -- `fun (X : nat) => ..` の型
  let annotate : UDep.M Unit := do
    for ((_, T), as) in ins.zip anns do
      let s ← UDep.M.get
      if let some pt := UDep.predTy? (resolve s.σ T) then
        for ((_, U), a) in pt.ins.zip as do if let some a := a then UDep.unify U a
  sts := sts.flatMap fun s => (annotate s).map (·.2)
  if sts.isEmpty then throw s!"{c.line} 行の節: {what} に渡す fun の入力の型が、書いた型と合いません"
  -- 結果の型が合うように決める。合わない時は、後で検査器が断る
  if hint && outs.length == ps.outs.length then
    let fit : UDep.M Unit := do
      for ((b, T), a) in outs.zip ps.outs do
        if let (some b, some b') := (b, a.binder) then UDep.unify b (.var b')
        UDep.sub env 40 [] T a.ty
    let fitted := sts.flatMap fun s => (fit s).map (·.2)
    if !fitted.isEmpty then sts := fitted
  let cands := (sts.take 50).map fun s =>
    let Ts := ins.map fun (_, T) => resolve s.σ T
    (Ts, (Ts.flatMap Term.vars).eraseDups.filter fun v => v ≥ s.flexFrom)
  return (cands.foldl (fun acc c => if acc.any fun d => Term.same.sameList d.1 c.1 then acc else acc ++ [c]) []).take 8

/-! ## 節を作る -/

/-- 型の中の、固定した型の変数（大文字の定数）。 -/
partial def tyConsts : Term → List String
  | .node _ (.sym n) [] => if isVarName n then [n] else []
  | .node _ _ as => as.flatMap tyConsts
  | .var _ => []

partial def constsToVars (m : List (String × Nat)) : Term → Term
  | t@(.node _ (.sym n) []) => match m.lookup n with | some i => .var i | none => t
  | .node sp l as => .node sp l (as.map (constsToVars m))
  | t => t

/-- 補助の関数の型。入力は、型 `packs` の入力と `keep` の変数で、変数の型は `tys` から取る。 -/
def auxSig (name : String) (packs : List Term) (keep : List Nat) (tys : List (Nat × Term)) (res : List (Nat × Term))
    (known : Nat) (pos : Pos) : C Sig := do
  let s ← get
  let ins := keep.filterMap fun x => (tys.lookup x).map (x, ·)
  let ts := packs ++ ins.map (·.2) ++ res.map (·.2)
  -- 使わない変数を型に残すと、述語として渡す時に、値が決まらない変数になる
  let vs := (keep ++ ts.flatMap Term.vars).eraseDups
  let consts := (ts.flatMap tyConsts).eraseDups
  let cm := consts.zipIdx.map fun (n, i) => (n, vs.length + i)
  let ren (t : Term) := (t.sub fun v => .var ((vs.idxOf? v).getD 0)) |> constsToVars cm
  -- `known` 以上の番号は、型付けの中で作られた変数
  let names := vs.map (fun v => if v < known then s.names[v]! else s!"I{v}'") ++ consts
  let sig : Sig := { name, nvars := names.length, names,
                     ins := packs.map (fun T => { binder := none, ty := ren T }) ++
                       ins.map fun (x, T) => { binder := vs.idxOf? x, ty := ren T },
                     -- 名前は、ほかの出力の型に出てくる時だけ
                     outs := res.map fun (x, T) =>
                       { binder := if res.any (·.2.vars.contains x) then vs.idxOf? x else none, ty := ren T } }
  match UDep.prepareSig s.env sig with
  | .ok q => return q
  | .error e => failAt pos s!"場合分けの補助の関数の型が作れません: {e}"

/-- 型の中に出てくるために、落とせない変数を足す。 -/
def closeKeep (scope : List Nat) (tys : List (Nat × Term)) (res : List (Nat × Term)) (keep : List Nat) : List Nat := Id.run do
  let mut keep := keep
  for _ in List.range (scope.length + 1) do
    let inTys := keep.flatMap fun x => ((tys.lookup x).map Term.vars).getD []
    let need := inTys ++ (res.flatMap (·.2.vars)).filter (!(res.map (·.1)).contains ·)
    let lost := need.filter fun v => !keep.contains v && !scope.contains v && !inTys.contains v
    keep := scope.filter fun x => keep.contains x || need.contains x ||
      ((tys.lookup x).map (·.vars.any lost.contains)).getD false
  return keep

def setSig (env : Env) (q : Sig) : Env :=
  if env.sigs.any (·.name == q.name) then { env with sigs := env.sigs.map fun s => if s.name == q.name then q else s }
  else { env with sigs := env.sigs ++ [q] }

/-- 頭の入力 `cond[C, A, B]` を、変数に分けずに補助の関数に渡すための型 `case1T ::= cond[e, e, e]`。
渡した先でも `A` や `B` は入力の真部分項なので、そこからの再帰が小さくなると分かる。
タグのない union なので、元の値がそのままこの型に入る。型が値に依存する所では作らない。 -/
def packs (name : String) (ins : List Term) (tys : List (Nat × Term)) (res : List (Nat × Term)) : C (List (Term × Term)) := do
  let env := (← get).env
  let mut out := []
  for (t, i) in ins.zipIdx do
    let .node _ (.sym n) _ := t | continue
    let vs := t.vars
    let others := (ins.zipIdx.filter (·.2 != i)).flatMap (·.1.vars)
    -- 型に出てくる変数は、名前が要る
    let inTypes := res.flatMap (·.2.vars) ++ tys.flatMap (·.2.vars)
    if vs.isEmpty || vs.eraseDups.length != vs.length || (env.ktor? n).isSome || vs.any (others ++ inTypes).contains then continue
    if vs.any fun v => (tys.lookup v).isNone then continue
    let body := t.sub fun v => (tys.lookup v).getD (.var v)
    let free := body.vars.eraseDups
    let consts := (tyConsts body).eraseDups
    let cm := consts.zipIdx.map fun (n, i) => (n, free.length + i)
    let alt := constsToVars cm (body.sub fun v => .var ((free.idxOf? v).getD 0))
    let d := s!"{name}T{if out.isEmpty then "" else toString out.length}"
    modify fun s => { s with env := { s.env with datas := s.env.datas ++
      [{ name := d, params := free.length + consts.length, alts := [alt] }] } }
    out := out ++ [(t, .node none (.sym d) (free.map .var ++ consts.map fun n => .node none (.sym n) []))]
  return out

/-- 今までに計算した変数と、その型。`sts` は型の付け方。 -/
def scopeTypes (c : Ctx) (sts : List (UDep.ISig × St)) : C (List Nat × List (Nat × Term)) := do
  let goals := c.goals.map (resolve c.σ)
  let scope := (((c.ins.map (resolve c.σ)).map UDep.stripAnn ++ goals).flatMap Term.vars ++ (← get).impl).eraseDups
  let tys := scope.filterMap fun x =>
    match sts.filterMap fun (_, st) => (UDep.typeOf? st x).map (resolve st.σ) with
    | [] => none
    | ts => some (x, unionOf ts)
  return (scope.filter fun x => (tys.lookup x).isSome, tys)
where
  -- 頭の型の付け方がいくつもあれば、型はその union（関数の型は、付け方ごとに局所の変数の番号が違うだけ）
  unionOf (ts : List Term) : Term := match ts.find? fun t => (UDep.predTy? t).isSome with
    | some t => t
    | none => UDep.mkUnion (ts.foldl (fun acc t => if acc.any (·.same t) then acc else acc ++ [t]) [])

/-- 型付けの中で作られた変数（`known` 以上）を、ここの番号の変数にする。 -/
def adopt (known : Nat) (ts : List Term) : C (List Term) := do
  let vs := (ts.flatMap Term.vars).eraseDups.filter (· ≥ known)
  let ws ← vs.mapM fun _ => newVar "I"
  let m := vs.zip ws
  return ts.map (·.sub fun v => .var ((m.lookup v).getD v))

/-- できた節から、述語 `name` の出力の型を推論する。節ごとの型の union。 -/
def inferOuts (name : String) (nOuts : Nat) (pos : Pos) (what : String) : C (List Term) := do
  let env := (← get).env
  let ds := (← get).out.reverse.filter fun d => UDep.symName d.head == some name
  -- 出力ごとに、値と、その型付けの状態と、型
  let mut found : List (List (Term × St × Term)) := (List.range nOuts).map fun _ => []
  for d in ds do
    let .node _ _ as := d.head | continue
    let nIns := as.length - nOuts
    for (_, st) in ← typingClause d nIns do
      let mut next := []
      for (t, old) in (as.drop nIns).zip found do
        let fits (e : Term × St) (T : Term) := !(UDep.check env .body (UDep.fuelOf e.1) e.1 T e.2).isEmpty
        let st := { st with flexFrom := st.next }
        let r := (do let vs ← UDep.newVars 1
                     discard (UDep.check env .body (UDep.fuelOf t) t vs.head!)
                     return vs.head! : UDep.M Term) st
        let some (v, st') := r.head? | failAt pos s!"{what}の結果の型が決まりません"
        let T := resolve st'.σ v
        let closed (T : Term) := T.vars.all (· < d.names.length)
        if old.any fun (_, _, U) => closed U && fits (t, st) U then next := next ++ [old]
        else
          let old := if closed T then old.filter fun (u, su, _) => !fits (u, su) T else old
          -- `closed` でない型の変数の番号は、後の節の番号とぶつからないようにする
          let [T] ← adopt d.names.length [T] | continue
          next := next ++ [old ++ [(t, st, T)]]
      found := next
  return found.map fun es => UDep.mkUnion (es.foldl (fun acc (_, _, t) => if acc.any (·.same t) then acc else acc ++ [t]) [])

/-- 作った補助の関数の、使わなかった入力を落として、型を決める。`fixed` は `scope` の後の、落とさない入力。
呼ぶ時に渡す変数を返す。 -/
def finishAux (name : String) (packs : List Term) (scope fixed : List Nat) (tys res : List (Nat × Term))
    (known : Nat) (pos : Pos) (before : List UDep.PClause) : C (List Nat) := do
  let made := (← get).out
  let k := packs.length
  let mine (d : UDep.PClause) := UDep.symName d.head == some name
  let argsOf : Term → List Term | .node _ _ as => as | _ => []
  let used := scope.zipIdx.filterMap fun (x, j) =>
    if (made.filter mine).all fun d => match (argsOf d.head)[k + j]? with
        | some (.var y) => ((d.head :: d.body).flatMap Term.vars).count y == 1
        | _ => false
    then none else some x
  let params := fixed.filterMap fun x => (tys.lookup x).map (x, ·)
  let keep := closeKeep scope tys (res ++ params) used
  let sig ← auxSig name packs (keep ++ fixed) tys res known pos
  let drop (t : Term) : Term := match t with
    | .node sp l as => .node sp l ((as.zipIdx.filter fun (_, j) => j < k || match scope[j - k]? with
        | some x => keep.contains x
        | none => true).map (·.1))
    | t => t
  modify fun s => { s with env := setSig s.env sig,
                           out := made.map (fun d => if mine d then { d with head := drop d.head } else d) ++ before }
  return keep

mutual

/-- 式を計算するゴールを `c` に足し、値を `k` に渡す。場合分けの後の計算も `k` なので、場合の数だけ呼ばれる。 -/
partial def eval (tail : Bool) (e : Exp) (c : Ctx) (k : Ctx → Term → C Unit) : C Unit :=
  match e with
  | .var x => k c (.var x)
  | .val t => k c t
  | .letE x e body => eval false e c fun c v => eval tail body { c with σ := (x, v) :: c.σ } k
  | .part n es src => evalArgs es [] c fun c vs => do k c (← newFun (.part n vs src))
  | .lam ps body id src env => do k c (← newFun (.lam ps body id src env))
  | .apply f es src => evalArgs es [] c fun c vs => do
    if vs.any fun v => (untup (resolve c.σ v)).length > 1 then failAt src.ann.start tupleMsg
    applyTerm tail (.var f) vs src c k
  | .appE f es src => eval false f c fun c g => evalArgs es [] c fun c vs => do
    if vs.any fun v => (untup (resolve c.σ v)).length > 1 then failAt src.ann.start tupleMsg
    applyTerm tail g vs src c k
  | .app call n es src => evalArgs es [] c fun c vs => do
    if vs.any fun v => (untup (resolve c.σ v)).length > 1 then failAt src.ann.start tupleMsg
    if !call then
      -- 関数の値は、型の決まる所（`closeT`）でデータにする
      k c (.node (some src.ann) (.sym n) (← vs.mapM (wrapPred c src)))
    else
      let env := (← get).env
      let some f := (← read).ns.fn? n vs.length | failAt src.ann.start s!"関数 '{n}' がありません"
      let some q := env.sigs.find? (·.name == predName env n vs.length) | failAt src.ann.start s!"関数 '{n}' がありません"
      callGoal tail (.fn q) n f.outs vs src c k
  | .caseE what pos e arms => eval false e c fun c v => do
    if let (p, body, id) :: _ := arms then
      let n := (untup (resolve c.σ v)).length
      let pos' := (← get).arms[id]!
      for (p, _, id) in arms do
        let m := (untup p).length
        if m > 1 && m != n then failAt (← get).arms[id]! s!"{m} 個の組で受けますが、値は {n} 個です"
      -- 初めの場合がどの値も受けるなら（`let M, D = ..`）、分けなくてよい
      if let some σ' := unify? c.σ v p then
        if takesAll σ' (resolve c.σ v) then
          modify fun s => { s with reached := id :: s.reached }
          return ← eval tail body { c with σ := σ', line := if what == "let" || what == "fun" then c.line else pos'.line } k
    for u in untup (resolve c.σ v) do noFun c u dataMsg
    let headVars := ((c.ins.map (resolve c.σ)).map UDep.stripAnn).flatMap Term.vars
    if (resolve c.σ v).vars.all headVars.contains then branches tail v arms [] c k
    else viaAux tail what pos v arms c k

/-- 値 `t` を関数として呼ぶ。 -/
partial def applyTerm (tail : Bool) (t : Term) (vs : List Term) (src : Tree) (c : Ctx) (k : Ctx → Term → C Unit) : C Unit := do
  if let some g ← funOf c t then return ← applyFun tail g vs src c k
  if let some F ← fnTyOf c t then return ← applyFun tail (.part F.apply [walk c.σ t] src) vs src c k
  match walk c.σ t with
  | .var y => applyVar tail y vs src c k
  | t =>
    let r ← read
    failAt src.ann.start s!"'{Prolog.show' r.ops (showTup (resolve c.σ t)) (← get).names.toList}' は関数ではありません"

/-- データの関数なら、その型。 -/
partial def fnTyOf (c : Ctx) (t : Term) : C (Option FnTy) := do
  let fs := (← read).ns.fnTys
  if fs.isEmpty then return none
  match walk c.σ t with
  | .var y =>
    if ((← get).preds.lookup y).isSome then return none
    let some T := (← typing c true).head?.bind fun (_, st) => (UDep.typeOf? st y).map (resolve st.σ) | return none
    return fs.find? fun f => UDep.symName T == some f.ty
  | .node _ (.sym n) _ =>
    let datas := (← get).env.datas
    return fs.find? fun f => datas.any fun d => d.name == f.ty && d.alts.any (UDep.symName · == some n)
  | _ => return none

/-- 関数を表す変数を呼ぶ。入力が足りなければ、関数の値のまま。 -/
partial def applyVar (tail : Bool) (f : Nat) (vs : List Term) (src : Tree) (c : Ctx) (k : Ctx → Term → C Unit) : C Unit := do
  let own := (← get).names[f]!
  let name := match src with | .node _ (.sym n) _ => n | _ => own
  let some pt := (← typing c true).head?.bind fun (_, st) =>
      (UDep.typeOf? st f).bind fun T => UDep.predTy? (resolve st.σ T)
    | failAt src.ann.start s!"'{name}' は関数ではありません"
  if vs.length > pt.ins.length then
    failAt src.ann.start s!"関数 '{name}' の入力は {pt.ins.length} 個ですが、{vs.length} 個あります"
  if vs.length < pt.ins.length then k c (← newFun (.var f vs (pt.ins.length - vs.length) src))
  else callGoal tail (.var f) name pt.outs.length vs src c k

/-- 関数の値 `g` に、入力を渡す。 -/
partial def applyFun (tail : Bool) (g : FunV) (vs : List Term) (src : Tree) (c : Ctx) (k : Ctx → Term → C Unit) : C Unit := do
  match g with
  | .var f as _ _ => applyVar tail f (as ++ vs) src c k
  | .part n as _ =>
    let all := as ++ vs
    let ns := (← read).ns
    if (ns.fn? n all.length).isSome then eval tail (.app true n (all.map .val) src) c k
    else match ← ctorArity n with
      | some m =>
        if all.length == m then eval tail (.app false n (all.map .val) src) c k
        else if all.length < m then k c (← newFun (.part n all src))
        else failAt src.ann.start s!"'{n}' の入力は {m} 個ですが、{all.length} 個あります"
      | none =>
        if ns.partialUse n all.length then k c (← newFun (.part n all src))
        else failAt src.ann.start s!"関数 '{n}' の入力の数が合いません（{all.length} 個あります）"
  | .lam ps body id lsrc env =>
    if vs.length < ps.length then
      -- 残りの入力を取る関数
      let ys ← (ps.drop vs.length).mapM fun _ => newVar "Y"
      return ← k c (← newFun (.lam (ys.map (.var ·, none)) (.appE (.lam ps body id lsrc env) (vs.map .val ++ ys.map .var) src) id src []))
    if ps.length < vs.length then
      return ← eval tail (.appE (.appE (.lam ps body id lsrc env) ((vs.take ps.length).map .val) src) ((vs.drop ps.length).map .val) src) c k
    let (ps, body) ← freshLam ps body
    eval tail (.caseE "fun" src.ann.start (.val (tup vs)) [(tup (ps.map (·.1)), body, id)]) c k

/-- 値の構成子か規則の、入力の数。 -/
partial def ctorArity (n : String) : C (Option Nat) := do
  match (← read).ns.ctors.find? (·.1 == n) with
  | some (_, m) => return some m
  | none => return ((← get).env.ktor? n).map (·.args.length)

/-- 呼び出しのゴールを足し、結果の変数を `k` に渡す。 -/
partial def callGoal (tail : Bool) (callee : Callee) (name : String) (nOuts : Nat) (vs : List Term) (src : Tree)
    (c : Ctx) (k : Ctx → Term → C Unit) : C Unit := do
    let vs ← passFuns tail callee name vs src c
    let xs ← (List.range nOuts).mapM fun _ => do
      let s ← get
      let t := s!"{(← read).ns.pre}{s.nextTemp}"
      set { s with nextTemp := s.nextTemp + 1, temps := (t, src) :: s.temps }
      let x ← newVar t
      -- 組は `let M, D = ..` で受けるので、受けた変数の名前で呼ぶ
      if nOuts > 1 then modify fun s => { s with made := x :: s.made }
      return x
    let g := match callee with
      | .fn q => Term.node (some src.ann) (.sym q.name) (vs ++ xs.map .var)
      | .var f => Term.node (some src.ann) (.sym "call") (.var f :: vs ++ xs.map .var)
    k { c with goals := c.goals ++ [g] } (tup (xs.map .var))

/-- 入力の中の関数の値を、述語として渡せる形に直す。型の決まるものから順に、補助の関数を作る。 -/
partial def passFuns (tail : Bool) (callee : Callee) (name : String) (vs : List Term) (src : Tree) (c : Ctx) : C (List Term) := do
  let kinds : List Bool ← match callee with
    | .fn q => pure (q.ins.map fun a => (UDep.predTy? a.ty).isSome)
    | .var f => do
      let some (_, st) := (← typing c true).head? | pure []
      let some pt := (UDep.typeOf? st f).bind fun T => UDep.predTy? (resolve st.σ T) | pure []
      pure (pt.ins.map fun a => (UDep.predTy? a.2).isSome)
  let vs ← (vs.zip kinds).mapM fun (v, isPred) => do
    if !isPred then wrapPred c src v else
    -- データの関数は、適用の関数に渡した形 `apply1[F]` で渡す
    if (← funOf c v).isSome then return v
    match ← fnTyOf c v with
    | some F => return .node (some src.ann) (.sym F.apply) [v]
    | none => return v
  let fs ← (vs.zip kinds).mapM fun (v, isPred) => if isPred then funOf c v else pure none
  let ds ← (vs.zip kinds).mapM fun (v, isPred) => do
    if isPred then direct? c v else
    let v := resolve c.σ v
    return if hasFun v then none else some v
  if ds.all (·.isSome) then return ds.filterMap id
  let anns := fs.map fun | some (.lam ps ..) => ps.map (·.2) | _ => []
  let cands ← expected c callee name (vs.zip ds) anns tail
  let mut firstErr : Option String := none
  for (Ts, flex) in cands do
    let mut ready := none
    for (((T, d), f), i) in ((Ts.zip ds).zip fs).zipIdx do
      if d.isSome || ready.isSome then continue
      let some f := f | continue
      let some pt := UDep.predTy? T | failAt f.src.ann.start dataMsg
      let locals := pt.locals.flatMap Term.vars
      if (pt.ins.flatMap (·.2.vars)).all fun v => !flex.contains v || locals.contains v then
        ready := some (f, pt, flex.filter (!locals.contains ·), i)
    -- データの中の関数の値
    let inData := ((ds.zip kinds).zipIdx).findSome? fun ((d, isPred), i) => if d.isNone && !isPred then some i else none
    match ready, inData with
    | none, none =>
      let pos := ((ds.zip fs).findSome? fun (d, f) => if d.isNone then f.map (·.src.ann.start) else none).getD src.ann.start
      firstErr := firstErr <|> some s!"{pos}: fun の入力の型が決まりません。fun (X : nat) => .. のように型を書きます"
    | none, some i =>
      try
        let t ← closeT (Ts.getD i (.node none (.sym "top") [])) (vs.getD i (.var 0)) c
        return ← passFuns tail callee name (vs.set i t) src c
      catch e => firstErr := firstErr <|> some e
    | some (f, pt, flex, i), _ =>
      try
        let t ← makeLam f pt flex c
        return ← passFuns tail callee name (vs.set i t) src c
      catch e => firstErr := firstErr <|> some e
  throw (firstErr.getD s!"{src.ann.start}: '{name}' に渡す関数の型が決まりません")

/-- 節を 1 つ作る。結果の中の関数の値は、結果の型に合わせてデータにする。 -/
partial def emit (c : Ctx) (out : Term) : C Unit := do
  let outs := untup (resolve c.σ out)
  let want := (← get).curOuts
  unless outs.length == want do
    throw s!"{c.line} 行の節: 結果は {want} 個ですが、{outs.length} 個あります"
  let outs ← outs.mapM (wrapPred c (.node ⟨⟨c.line, 1⟩, ⟨c.line, 1⟩⟩ (.sym "_") []))
  let outs ← if !outs.any hasFun then pure outs else do
    let Ts ← if (← get).unknown then pure [] else do
      pure (((← typing c true).head?.map fun (ps, st) => ps.outs.map fun a => resolve st.σ a.ty).getD [])
    outs.zipIdx.mapM fun (o, i) => closeT (Ts.getD i (.node none (.sym "top") [])) o c
  let head := c.head outs
  let body := c.goals.map (resolve c.σ)
  let names ← clauseNames c.σ (head :: body)
  modify fun s => { s with out := { head, body, names, line := c.line } :: s.out }

/-- 項 `t` の中の関数の値を、型 `T` に合わせてデータにする。 -/
partial def closeT (T : Term) (t : Term) (c : Ctx) : C Term := do
  let t := resolve c.σ t
  if !hasFun t then return t
  let env := (← get).env
  match ← funOf c t with
  | some f =>
    let r ← read
    let fs := arrowsOf env r.ns.fnTys 20 true T
    if fs.isEmpty then
      match UDep.shape env T with
      | .var _ | .top => failAt f.src.ann.start "ここで関数を値にするには、型の宣言のどこかに、その関数の型が要ります（list[(nat -> nat)] など）"
      | _ => failAt f.src.ann.start s!"ここの値の型 {UDep.showTy r.ops (← get).names.toList T} は、関数の型ではありません"
    closeFun f fs c
  | none =>
    let .node sp l as := t | return t
    let mut firstErr := none
    for Ts in argTypes env 20 l as.length T do
      try return .node sp l (← (as.zip Ts).mapM fun (a, A) => closeT A a c)
      catch e => firstErr := firstErr <|> some e
    throw (firstErr.getD s!"{(sp.map (·.start)).getD ⟨c.line, 1⟩}: 関数を入れたデータが、型に合いません")

/-- 関数の値を、データの関数の型 `fs` のどれかにする。型付けできる初めのものを選ぶ。 -/
partial def closeFun (f : FunV) (fs : List FnTy) (c : Ctx) : C Term := do
  let r ← read
  let pos := f.src.ann.start
  let mut firstErr := none
  for F in fs do
    try return ← closeAs F f (fs.length > 1) c
    catch e => firstErr := firstErr <|> some e
  if fs.length == 1 || ((firstErr.getD "").startsWith asDataMark) then throw (firstErr.getD "")
  failAt pos s!"関数の型が決まりません。データに入れる関数の型 {", ".intercalate (fs.map (·.show r.ops))} の、どれにも合いません"

/-- 関数の値を、型 `F` のデータ `clo[使う変数..]` にする。`strict` なら、できた節の型をここで確かめる。 -/
partial def closeAs (F : FnTy) (f : FunV) (strict : Bool) (c : Ctx) : C Term := do
  let r ← read
  let pos := f.src.ann.start
  let env := (← get).env
  if let .part n [t] _ := f then if n == F.apply && !hasFun (resolve c.σ t) then return resolve c.σ t
  -- 構成子そのもの（`s`）は、前に作ったものを使う
  if let .part n [] _ := f then
    if let some k := (← get).clos.find? fun k => k.ty.ty == F.ty && k.caps.isEmpty && k.shown.same (.node none (.sym n) []) then
      return .node (some f.src.ann) (.sym k.ctor) []
  let some q := env.sigs.find? (·.name == predName env F.apply (F.arity + 1)) | failAt pos "（内部の誤り）適用の関数がありません"
  -- 適用の関数の型の変数は、ここの番号とぶつからない番号にする
  let off := (← get).names.size + 1000000
  let sh (t : Term) := t.sub fun v => .var (off + v)
  let arg (a : Arg) := (a.binder.map fun v => Term.var (off + v), sh a.ty)
  let ins := (q.ins.drop 1).map arg
  let outs := q.outs.map arg
  let locals := ((ins ++ outs).flatMap fun (b, t) => (b.map Term.vars).getD [] ++ t.vars).eraseDups
  let pt : UDep.PredTy := { locals := locals.map .var, ins, outs }
  -- 使う変数の型。関数そのもの（述語の型）は、データに入れられない
  let split (t : Term) : C (Option (Sig × List Term)) := do
    let .node _ (.sym n) as := t | return none
    let env := (← get).env
    let k := as.length + F.arity
    return (env.sigs.find? fun q => (q.name == n || q.name == s!"{n}/{k + F.outs}") && q.ins.length == k).map (·, as)
  let isPred (a : Arg) := (UDep.predTy? a.ty).isSome
  let direct ← match f with
    | .part .. => do
      let me ← newFun f
      match ← direct? c me with
      | some t => match ← split t with
        | some (q, as) => if (q.ins.take as.length).any isPred then pure none else do
          let known := (← get).names.size
          let sts ← typing c true
          let ok := sts.any fun (_, st) =>
            let st := { st with next := max st.next (off + q.nvars + locals.foldl max 0 + 1) }
            !(UDep.check env .body (UDep.fuelOf t) t pt.toTerm { st with flexFrom := max known st.flexFrom }).isEmpty
          unless ok do
            let (u, names) := toTerm [] f.src
            failAt pos s!"関数 {Prolog.show' r.ops u names} は、型 {F.show r.ops} に合いません"
          pure (some t)
        | none => pure none
      | none => pure none
    | _ => pure none
  let n0 := (← get).out.length
  let t ← match direct with
    | some t => pure t
    | none => do
      if let .var y _ _ _ := f then askData c (.var y) pos
      makeLam f pt [] c
  let some (q, as) ← split t | failAt pos "（内部の誤り）補助の関数がありません"
  if strict then
    let now := (← get).out
    let env := (← get).env
    for d in now.take (now.length - n0) do
      if UDep.symName d.head == some q.name then
        let .node _ _ hs := d.head | continue
        let good := (← typingClause d q.ins.length).any fun (ps, st) =>
          ((hs.drop q.ins.length).zip ps.outs).all fun (o, a) =>
            !(UDep.check env .body (UDep.fuelOf o) o a.ty { st with flexFrom := st.next }).isEmpty
        unless good do failAt pos s!"この関数は、型 {F.show r.ops} に合いません"
  let values := q.impl ++ (q.ins ++ q.outs).filterMap (·.binder)
  let mut caps := []
  for (a, u) in q.ins.zip as do
    if isPred a then askData c u pos
    if a.ty.vars.any values.contains then
      failAt pos "値に依存する型の変数（証明など）を使う関数は、データに入れられません"
    caps := caps ++ [a.ty.sub fun _ => .node none (.sym "top") []]
  let s ← get
  let ctor := match s.clos.find? fun k => k.fn == q.name && k.caps.length == as.length && k.ty.ty == F.ty with
    | some k => k.ctor
    | none => s!"{r.ns.clo}{s.clos.length + 1}"
  unless s.clos.any (·.ctor == ctor) do
    let clo : Clo := { ctor, ty := F, fn := q.name, caps, shown := ← shownOf f as c, line := pos.line }
    let alt : Term := .node none (.sym ctor) caps
    let add (d : UDep.DataDef) : UDep.DataDef :=
      let known := d.alts.any fun a => UDep.symName a == some ctor
      if d.name != F.ty || known then d else { d with alts := d.alts ++ [alt] }
    modify fun s => { s with clos := s.clos ++ [clo], env := { s.env with datas := s.env.datas.map add } }
  return .node (some f.src.ann) (.sym ctor) as

/-- 関数を表す入力をデータに入れる時: その入力を値の型にして、翻訳し直す。 -/
partial def askData (_c : Ctx) (t : Term) (pos : Pos) : C Unit := do
  let s ← get
  if let .var y := t then
    if let some (_, i) := s.preds.lookup y then
      throw s!"{asDataMark} {s.cur.1} {s.cur.2} {i} {pos.line}"
  failAt pos "ここで受け取った関数は、データに入れられません"

/-- 表示する式。使う変数を、`as` の中の位置で表す。 -/
partial def shownOf (f : FunV) (as : List Term) (c : Ctx) : C Term := do
  let ids := as.zipIdx.filterMap fun | (.var y, i) => some (y, i) | _ => none
  let place (t : Term) : Option Term :=
    let t := resolve c.σ t
    if !hasFun t && t.vars.all fun v => (ids.lookup v).isSome then some (t.sub fun v => .var ((ids.lookup v).getD 0)) else none
  let con (n : String) : Term := .node none (.sym n) []
  match f with
  | .part n vs _ =>
    return .node none (.sym n) (if vs.length == as.length then (List.range vs.length).map .var
      else vs.map fun v => (place v).getD (con "_"))
  | .var y vs _ _ => return .node none (.sym (← get).names[y]!) (vs.map fun v => (place v).getD (con "_"))
  | .lam _ _ _ src env =>
    let inner := boundIn src
    let (t, names) := toTerm [] (spread (fun n => !inner.contains n && (env.lookup n).isSome) src)
    return t.sub fun v =>
      let n := names.getD v "_"
      let val := if inner.contains n then none else (env.lookup n).bind fun x => place (.var x)
      val.getD (con n)
where
  -- 値に置き換える変数の呼び出し `G[X]` を、`G X` の形にする
  spread (out : String → Bool) : Tree → Tree
    | .node sp (.sym n) cs =>
      let cs := cs.map (spread out)
      if out n && !cs.isEmpty then cs.foldl (fun f a => .node sp (.mix "__") [f, a]) (.node sp (.sym n) [])
      else .node sp (.sym n) cs
    | .node sp l cs => .node sp l (cs.map (spread out))
  -- 式の中で決まる名前
  boundIn : Tree → List String
    | .node _ (.sym "_=>_") [p, e] => varsOf p ++ boundIn e
    | .node _ (.sym "let_in_") [b, e] => ((binding? b).map fun (p, d) => varsOf p ++ boundIn d).getD [] ++ boundIn e
    | .node _ _ cs => cs.flatMap boundIn

/-- 関数の値から、型 `pt` の補助の関数 `lam1[使う変数.., 入力..]` を作り、`lam1[使う変数..]` を返す。
`flex` は、まだ決まっていない型の変数。結果の型にあれば、本体から推論する。 -/
partial def makeLam (f : FunV) (pt : UDep.PredTy) (flex : List Nat) (c : Ctx) : C Term := do
  let pos := f.src.ann.start
  let n := pt.ins.length
  let known := (← get).names.size
  let unknown := (pt.outs.flatMap (·.2.vars)).any flex.contains
  let (scope, tys) ← scopeTypes c (← typing c true)
  -- 型付けの中の変数を、ここの番号にする（入力と結果の名前も）
  let all ← adopt known (pt.ins.map (·.2) ++ pt.outs.map (·.2) ++ (pt.ins ++ pt.outs).filterMap (·.1) ++ tys.map (·.2))
  let insT := all.take n
  let outsT := (all.drop n).take pt.outs.length
  let mut bs := (all.drop (n + pt.outs.length))
  let mut binders : List (Option Term) := []
  for (b, _) in pt.ins ++ pt.outs do
    if b.isSome then binders := binders ++ [bs.head?]; bs := bs.drop 1
    else binders := binders ++ [none]
  let tys := (tys.map (·.1)).zip bs
  let xs ← (List.range n).mapM fun _ => newVar "X"
  modify fun s => { s with made := xs ++ s.made }
  let rs ← pt.outs.mapM fun _ => newVar "Out"
  let m := (binders.zip (xs ++ rs)).filterMap fun
    | (some (.var v), x) => some (v, x)
    | _ => none
  let ren (t : Term) := t.sub fun v => .var ((m.lookup v).getD v)
  let known := (← get).names.size
  let tys := tys ++ xs.zip (insT.map ren)
  let res := rs.zip (if unknown then outsT.map fun _ => .node none (.sym "top") [] else outsT.map ren)
  let args := xs.map Exp.var
  let (what, body) ← match f with
    | .lam ps body id _ _ => do
      if ps.length > n then failAt pos s!"入力が {n} 個の関数を渡す所ですが、この fun の入力は {ps.length} 個です"
      -- 中の変数は、この補助の関数の中でだけ決まるので、新しくしなくてよい
      -- `fun X => (fun Y => ..)` は、残りの入力を中の関数に渡す
      let e := Exp.caseE "fun" pos (.val (tup ((xs.take ps.length).map .var))) [(tup (ps.map (·.1)), body, id)]
      pure ("fun", if ps.length < n then .appE e ((xs.drop ps.length).map .var) f.src else e)
    | .var y as _ src => pure ("関数", .apply y (as.map .val ++ args) src)
    | .part g as src => do
      let k := as.length + n
      let call := ((← read).ns.fn? g k).isSome
      let m ← ctorArity g
      unless call || m == some k do failAt pos s!"入力が {n} 個の関数を渡す所ですが、'{g}' の残りの入力は {n} 個ではありません"
      pure (s!"関数 '{g}'", .app call g (as.map .val ++ args) src)
  let s ← get
  let name := s!"{(← read).ns.lam}{s.lams + 1}"
  let sig ← auxSig name [] (scope ++ xs) tys res known pos
  let s ← get
  let before := s.out
  set { s with lams := s.lams + 1, aux := (name, s!"{pos.line} 行の {what}") :: s.aux, curOuts := pt.outs.length, unknown,
               origin := (name, s.cur) :: s.origin, env := setSig s.env sig, out := [] }
  eval true body { name, ins := (scope ++ xs).map .var, σ := c.σ, line := pos.line } emit
  let res ← if unknown then do
      let ts ← inferOuts name rs.length pos s!"{pos.line} 行の {what} "
      pure (rs.zip ts)
    else pure res
  let now := (← get).names.size
  let keep ← finishAux name [] scope xs tys res now pos before
  modify fun t => { t with curOuts := s.curOuts, unknown := s.unknown }
  return .node (some f.src.ann) (.sym name) (keep.map .var)

partial def evalArgs (es : List Exp) (done : List Term) (c : Ctx) (k : Ctx → List Term → C Unit) : C Unit :=
  match es with
  | [] => k c done
  | e :: es => eval false e c fun c v => evalArgs es (done ++ [v]) c k

/-- 頭の入力の変数だけでできた値 `v` を、場合ごとの節に分ける。`before` は前の場合のパターン。 -/
partial def branches (tail : Bool) (v : Term) (arms : List (Term × Exp × Nat)) (before : List Term) (c : Ctx)
    (k : Ctx → Term → C Unit) : C Unit := do
  let (p, e, id) :: rest := arms | return
  if let some σ' := unify? c.σ v p then
    let pos := (← get).arms[id]!
    let mut cs := [{ c with σ := σ', line := pos.line }]
    for q in before do
      cs := (← cs.mapM (subtract (fun m => failAt pos s!"この場合は、前の場合と重なります。{m}") v q)).flatten
    for c' in cs do
      -- 形が値の型に合わなければ、ここで断る（検査器に任せると、どの場合か分からない）
      try discard (typing c' false) catch _ =>
        let sts ← typing c false
        let r ← read
        let names := (← get).names.toList
        let ty := (match resolve c.σ v with
          | .var y => sts.head?.bind fun (_, st) => (UDep.typeOf? st y).map (resolve st.σ)
          | _ => none).map fun T => s!"値の型は {UDep.showTy r.ops names T} です"
        failAt pos s!"この場合の形 {Prolog.show' r.ops (showTup p) names} が、値の型に合いません。{ty.getD ""}"
    unless cs.isEmpty do modify fun s => { s with reached := id :: s.reached }
    for c' in cs do eval tail e c' k
  branches tail v rest (before ++ [p]) c k

/-- 途中の結果での場合分け。補助の関数を作り、その頭で分ける。 -/
partial def viaAux (tail : Bool) (what : String) (pos : Pos) (v : Term) (arms : List (Term × Exp × Nat)) (c : Ctx)
    (k : Ctx → Term → C Unit) : C Unit := do
  let n := (← get).curOuts
  let outIds ← (List.range n).mapM fun _ => newVar "Out"
  let unknown := (← get).unknown
  let known := (← get).names.size
  let sts ← typing c true outIds
  let (scope, tys) ← scopeTypes c sts
  let res := outIds.zipIdx.map fun (x, i) =>
    (x, scopeTypes.unionOf (sts.filterMap fun (ps, st) => ps.outs[i]?.map fun a => resolve st.σ a.ty))
  let s ← get
  let name := s!"{(← read).ns.aux}{s.aux.length + 1}"
  let ps ← if (← read).packed.contains s.cur then packs name ((c.ins.map (resolve c.σ)).map UDep.stripAnn) tys res else pure []
  let inPack := ps.flatMap (·.1.vars)
  let scope := scope.filter (!inPack.contains ·)
  let sig ← auxSig name (ps.map (·.2)) scope tys res known pos
  let s ← get
  let before := s.out
  set { s with aux := (name, s!"{pos.line} 行の {what}") :: s.aux,
               origin := (name, s.cur) :: s.origin, env := setSig s.env sig, out := [] }
  branches tail v arms [] { name, ins := ps.map (·.1) ++ scope.map .var, σ := c.σ, line := pos.line } k
  let res ← if unknown then do
      let ts ← inferOuts name n pos s!"{pos.line} 行の {what} "
      pure (outIds.zip ts)
    else pure res
  -- 推論の中で足した変数も、名前のある変数
  let now := (← get).names.size
  let known := if unknown then now else known
  let keep ← finishAux name (ps.map (·.2)) scope [] tys res known pos before
  let rs ← (List.range n).mapM fun _ => newVar "Res"
  let c := { c with goals := c.goals ++ [.node none (.sym name) (ps.map (·.1) ++ keep.map .var ++ rs.map .var)] }
  emit c (tup (rs.map .var))

end

/-- 1 つの関数の等式を、節に直す。 -/
def function (f : Fn) (eqs : List Eqn) : C Unit := do
  modify fun s => { s with names := #[], impl := [], preds := [], made := [], taken := [], cur := (f.name, f.arity), curOuts := f.outs,
                           unknown := f.isQuery }
  if f.isQuery then
    -- 問い合わせの式: 入力は値が 1 つだけの型、結果の型は後で推論する
    let u := (← read).ns.query ++ "U"
    let datas := (← get).env.datas
    unless datas.any (·.name == u ++ "T") do
      modify fun s => { s with env := { s.env with datas := datas ++
        [{ name := u ++ "T", params := 0, alts := [.node none (.sym u) []] }] } }
    let sig ← querySig f ((List.range f.outs).map fun _ => .node none (.sym "top") [])
    modify fun s => { s with env := setSig s.env sig, aux := (f.name, s!"{f.pos.line} 行の問い合わせ") :: s.aux }
  let env := (← get).env
  let name := predName env f.name f.arity
  let mut before : List (Term × Nat) := []
  for e in eqs do
    modify fun s => { s with taken := [] }
    let .node _ _ ps := e.lhs
    let mut bound := []
    let mut ins := []
    for p in ps do
      let (t, b) ← pattern true bound p
      ins := ins ++ [t]
      bound := b
    let q := env.sigs.find? (·.name == name)
    -- 返す関数の入力
    let more ← (List.range (f.arity - f.given)).mapM fun _ => newVar "X"
    ins := ins ++ more.map .var
    modify fun s => { s with preds := (ins.zipIdx.zip ((q.map (·.ins)).getD [])).filterMap fun
      | ((.var y, i), a) => (UDep.predTy? a.ty).map fun pt => (y, pt.ins.length, i)
      | _ => none }
    let hidden ← ((q.map fun q => q.impl.map (q.names.getD · "_")).getD []).filterMapM fun n => do
      if isVarName n && (bound.lookup n).isNone then return some (n, ← newVar n) else return none
    modify fun s => { s with impl := hidden.map (·.2) }
    let rhs ← expr (bound ++ hidden) e.rhs
    let rhs := if more.isEmpty then rhs else .appE rhs (more.map .var) e.rhs
    -- 判断の注釈 `(S : step[C, C2])` を、規則ごとの頭に展開する。`body` は、どう置き換えたかを知るため
    let outs ← (List.range f.outs).mapM fun _ => newVar "Out"
    let n := (← get).names.size
    let vs := (List.range n)
    let ds ← UDep.expandAnn env { head := .node none (.sym name) (ins ++ outs.map .var), body := vs.map .var,
                                  names := (← get).names.toList, line := e.pos.line }
    let mut some? := false
    let mut mine := []
    for d in ds do
      -- 展開で足した変数を、ここの番号にする
      let k := d.names.length - n
      let ws ← (List.range k).mapM fun _ => newVar "V"
      let ren (t : Term) := t.sub fun v => if v < n then .var v else .var (ws.getD (v - n) v)
      let .node _ _ as := ren d.head | continue
      let σ := (vs.zip (d.body.map ren)).filter fun (v, t) => !t.same (.var v)
      let c : Ctx := { name, ins := as.take f.arity, σ, line := e.pos.line }
      let tuple := Term.node none (.sym name) (c.ins.map UDep.stripAnn)
      let mut cs := [c]
      for (p, line) in before do
        let err (m : String) : C Unit := do
          let r ← read
          let names := (← get).names.toList
          let shown := match unify? [] tuple p with
            | some σ =>
              let t := resolve σ tuple
              Prolog.show' r.ops ((r.nums.map fun (z, s) => UDep.showNums z s t).getD t) names
            | none => ""
          failAt e.pos s!"'{f.name}' の等式が、{line} 行の等式と重なります（{shown}）。{m}"
        cs := (← cs.mapM (subtract err tuple p)).flatten
      if !cs.isEmpty then some? := true
      for c' in cs do eval true rhs c' emit
      mine := mine ++ [(tuple, e.pos.line)]
    unless some? do
      failAt e.pos s!"'{f.name}' のこの等式には、どの入力も届きません（前の等式がすべて受けます）"
    before := before ++ mine
  if f.isQuery then
    let ts ← inferOuts name f.outs f.pos s!"{f.pos.line} 行の問い合わせ "
    -- 決まらない所（`nil` の要素など）は、何でもよい型にする
    let sig ← querySig f (ts.map (·.sub fun _ => .node none (.sym "top") []))
    modify fun s => { s with env := setSig s.env sig }
where
  querySig (f : Fn) (ts : List Term) : C Sig := do
    let u := (← read).ns.query ++ "UT"
    let rs ← ts.mapM fun _ => newVar "Q"
    auxSig f.name [.node none (.sym u) []] [] [] (rs.zip ts) (← get).names.size f.pos

/-- 値のない関数の型は `fn1 ::= fn1e[fn1]` とする（値は作れない。適用の節は、中の値を呼ぶだけ）。 -/
def emptyCtor (f : FnTy) : String := s!"{f.ty}e"

/-- 適用の関数 `apply1[clo1[使う変数..], 入力.., 結果..] :- lam1[使う変数.., 入力.., 結果..]`。 -/
def applyClauses (env : Env) (fs : List FnTy) (clos : List Clo) : List UDep.PClause :=
  let empty : List Clo := fs.filterMap fun f =>
    if clos.any (·.ty.ty == f.ty) then none else
    some { ctor := emptyCtor f, ty := f, fn := predName env f.apply (f.arity + 1), caps := [.node none (.sym f.ty) []],
           shown := .var 0, line := f.tree.ann.start.line }
  (clos ++ empty).map fun k =>
    let n := k.caps.length
    let m := k.ty.arity + k.ty.outs
    let caps := (List.range n).map Term.var
    let rest := (List.range m).map fun i => Term.var (n + i)
    let names := (List.range (n + m)).map fun i =>
      if i < n then s!"C{i + 1}'" else if i < n + k.ty.arity then s!"X{i - n + 1}'" else s!"R{i - n - k.ty.arity + 1}'"
    { head := .node none (.sym (predName env k.ty.apply (k.ty.arity + 1))) (.node none (.sym k.ctor) caps :: rest)
      body := [.node none (.sym k.fn) (caps ++ rest)], names, line := k.line }

/-- 使わなかった、データの関数の型を消す。 -/
partial def pruneFnTys (fs : List FnTy) (env : Env) : List FnTy :=
  let isFn (n : String) := fs.any fun f => f.ty == n || f.apply == UDep.plainName n
  let rec syms : Term → List String
    | .node _ (.sym n) as => n :: as.attach.flatMap fun ⟨a, _⟩ => syms a
    | .node _ _ as => as.attach.flatMap fun ⟨a, _⟩ => syms a
    | .var _ => []
  let ofSig (q : Sig) := (q.ins ++ q.outs).flatMap (syms ·.ty)
  let roots := (env.sigs.filter fun q => !isFn q.name).flatMap ofSig ++
    (env.datas.filter fun d => !isFn d.name).flatMap fun d => d.alts.flatMap syms
  let rec go : Nat → List String → List String
    | 0, ns => ns
    | k + 1, ns => go k (ns ++ (env.datas.filter fun d => isFn d.name && ns.contains d.name).flatMap (·.alts.flatMap syms) ++
        (env.sigs.filter fun q => fs.any fun f => f.apply == UDep.plainName q.name && ns.contains f.ty).flatMap ofSig).eraseDups
  let used := go fs.length roots
  fs.filter fun f => used.contains f.ty

/-- エラーで見せる言葉。長い名前から置き換える（`fn12` を `fn1` より先に）。 -/
def fnWords (ops : Ops) (fs : List FnTy) : List (String × String) :=
  fs.reverse.flatMap fun f => [(f.ty, f.show ops), (f.apply, s!"データに入れた関数 {f.show ops} の呼び出し")]

structure Compiled where
  src : UDep.Source
  temps : List (String × Tree)
  aux : List (String × String)
  /-- 作った節の行。 -/
  lines : List Nat
  clos : List Clo := []

partial def compileWith (ops : Ops) (nums : Option (String × String)) (sp : Split) (src : UDep.Source)
    (packed : List (String × Nat)) (seed : List (String × List Term) := []) (rounds : Nat := 8) :
    Except String (Compiled × List (String × Nat)) := do
  -- データの関数の型の構成子は、翻訳しながら足していく
  let fnTys := sp.names.fnTys
  let setAlts (env : Env) (m : List (String × List Term)) : Env :=
    { env with datas := env.datas.map fun d => match m.lookup d.name with | some alts => { d with alts } | none => d }
  let altsOf (clos : List Clo) := fnTys.map fun f =>
    (f.ty, match clos.filter (·.ty.ty == f.ty) with
      | [] => [Term.node none (.sym (emptyCtor f)) [.node none (.sym f.ty) []]]
      | ks => ks.map fun k => .node none (.sym k.ctor) k.caps)
  let seed := if seed.isEmpty then altsOf [] else seed
  let env0 := setAlts src.env seed
  let m : C Unit := do
    for f in sp.names.fns do
      let eqs := sp.eqns.filter fun e => e.fn.name == f.name && e.fn.arity == f.arity
      unless eqs.isEmpty do function f eqs
    let s ← get
    for (p, id) in s.arms.toList.zipIdx do
      unless s.reached.contains id do
        failAt p "この場合には、どの値も届きません（前の場合がすべて受けるか、形が合いません）"
  let (_, s) ← (m { ns := sp.names, ops, nums, packed }).run
    { env := env0, temps := sp.temps, nextTemp := sp.temps.length + 1 }
  -- 関数の種類で場合を分けた所があれば、種類がそろってから分け直す
  let now := altsOf s.clos
  let same := now.all fun (n, alts) =>
    let old := (seed.lookup n).getD []
    alts.length == old.length && alts.all fun a => old.any a.same
  if s.sawFn && !same then
    if rounds == 0 then throw "データに入れた関数の種類が決まりません（関数の型の値を場合に分けている所を、変数で受けてください）"
    return ← compileWith ops nums sp src packed now (rounds - 1)
  let s := { s with env := setAlts s.env now }
  let used := pruneFnTys fnTys s.env
  let gone := fnTys.filter fun f => !used.any (·.ty == f.ty)
  let env := { s.env with datas := s.env.datas.filter fun d => !gone.any (·.ty == d.name),
                          sigs := s.env.sigs.filter fun q => !gone.any (·.apply == UDep.plainName q.name) }
  let s := { s with env, clos := s.clos.filter fun k => !gone.any (·.ty == k.ty.ty) }
  let made := s.out.reverse ++ applyClauses env used s.clos
  let src := { src with env := s.env, clauses := src.clauses ++ made }
  -- 補助の関数が入っていて、停止性の通らない群
  let plain := src.clauses.map fun c => { c with head := UDep.stripAnn c.head }
  let graph := UDep.callGraph s.env plain
  let stuck := (UDep.sccs graph).filter fun g =>
    g.any (fun k => (graph.getD k []).any g.contains) && (UDep.decreasingGroup s.env g plain).isNone
  let fns := stuck.flatten.filterMap fun k => (s.env.sigs[k]?).bind fun q => s.origin.lookup q.name
  return ({ src, temps := s.temps, aux := s.aux ++ fnWords ops fnTys, clos := s.clos, lines := (made.map (·.line)).eraseDups }, fns.eraseDups)

def compile (ops : Ops) (nums : Option (String × String)) (sp : Split) (src : UDep.Source) : Except String Compiled := do
  let (c, stuck) ← compileWith ops nums sp src []
  if stuck.isEmpty then return c
  let (c', stuck') ← compileWith ops nums sp src stuck
  -- 直らなければ、分かりやすい初めの形でエラーを出す
  return if stuck'.isEmpty then c' else c

end Fp
