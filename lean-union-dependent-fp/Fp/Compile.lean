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

補助の関数の入力の型と、除く時の構成子は、lean-union-dependent の検査器の型付けから決める。推論を間違えても、
できた節は検査器と核が調べるので、型の合わない関数が通ることはない。
この翻訳が等式の意味を保つことは、まだ証明していない。 -/
namespace Fp
open Mixfix
open Prolog (Term isVarName)
open UDep (Env Sig Arg St resolve walk)

/-- 名前を番号にした式。 -/
inductive Exp where
  | var (x : Nat)
  /-- 構成子か、関数の呼び出し（`call`）。`src` は元の式。 -/
  | app (call : Bool) (name : String) (args : List Exp) (src : Tree)
  | letE (x : Nat) (e body : Exp)
  /-- `what` は `case` か `if`。場合ごとに、パターン、式、通し番号（書いた場所を表す）。 -/
  | caseE (what : String) (pos : Pos) (e : Exp) (arms : List (Term × Exp × Nat))
  deriving Inhabited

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
  origin : List (String × (String × Nat)) := []
  /-- `case` の場合の場所と、どれかの入力が届いた番号。 -/
  arms : Array Pos := #[]
  reached : List Nat := []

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
    let id := (← get).arms.size
    modify fun s => { s with arms := s.arms.push p.ann.start }
    return (p', e', id)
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
      | _, _ => bad t "この形は式の中に書けません"
    if isVarName n || n == "_" then
      if !cs.isEmpty then bad t s!"変数 '{n}' を関数として呼ぶことは、まだできません（段 4）"
      if n == "_" then bad t "等式の右に '_' は書けません"
      let some i := env.lookup n | bad t s!"右辺の変数 '{n}' が左辺にありません"
      return .var i
    for c in cs do if (UDep.commas c).length > 1 then bad c tupleMsg
    let as ← cs.mapM (expr env)
    let call := (ns.fn? n cs.length).isSome
    unless call do
      if let some e := badUse ns n cs.length then bad t e
    return .app call n as t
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
  | .node _ (.mix "__") _ => bad t "関数の適用は f[X, Y] と書きます"
  | .node _ (.mix p) _ => bad t s!"'{p}' は式の中に書けません"
  | _ => bad t "この形は式の中に書けません"
where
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

/-- 今までのゴールの後の、型の状態。`outs` は、結果を表す変数。 -/
def typing (c : Ctx) (goals : Bool) (outs? : Option (List Nat) := none) : C (List (UDep.ISig × St)) := do
  let s ← get
  let ids := outs?.getD ((List.range s.curOuts).map (s.names.size + ·))
  let outs := ids.map Term.var
  let head := c.head outs
  let body := if goals then c.goals.map (resolve c.σ) else []
  let names ← clauseNames c.σ (head :: body) s.impl
  let x : UDep.Ctx := { env := s.env, ops := (← read).ops, self := 0,
                        c := { head, body, names := names ++ (List.range s.curOuts).map (fun _ => ""), line := c.line } }
  let some p := UDep.sigOf s.env head | throw s!"{c.line} 行の節: '{c.name}' の型がありません"
  let ins := c.ins.map (resolve c.σ)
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

/-! ## 上から順に試す -/

def unify? (σ : List (Nat × Term)) (a b : Term) : Option (List (Nat × Term)) :=
  (UDep.unifySt { σ, flexFrom := 0 } a b).map (·.σ)

/-- 頭の入力の変数 `y` を、型に合う構成子の形で置き換えた節。`none` は、型の変数の値なので分けられない。 -/
def splitOn (c : Ctx) (y : Nat) : C (Option (List Ctx)) := do
  let env := (← get).env
  let mut shapes : List (Label × Nat) := []
  for (_, st) in ← typing c false do
    let st := { st with flexFrom := 0 }
    let some T := UDep.typeOf? st y | return none
    let some ks := UDep.candidates env 20 (resolve st.σ T) | return none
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

/-! ## 節を作る -/

def emit (c : Ctx) (out : Term) : C Unit := do
  let outs := untup (resolve c.σ out)
  let want := (← get).curOuts
  unless outs.length == want do
    throw s!"{c.line} 行の節: 結果は {want} 個ですが、{outs.length} 個あります"
  let head := c.head outs
  let body := c.goals.map (resolve c.σ)
  let names ← clauseNames c.σ (head :: body)
  modify fun s => { s with out := { head, body, names, line := c.line } :: s.out }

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
  let vs := (keep ++ res.map (·.1) ++ ts.flatMap Term.vars).eraseDups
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

mutual

/-- 式を計算するゴールを `c` に足し、値を `k` に渡す。場合分けの後の計算も `k` なので、場合の数だけ呼ばれる。 -/
partial def eval (e : Exp) (c : Ctx) (k : Ctx → Term → C Unit) : C Unit :=
  match e with
  | .var x => k c (.var x)
  | .letE x e body => eval e c fun c v => eval body { c with σ := (x, v) :: c.σ } k
  | .app call n es src => evalArgs es [] c fun c vs => do
    if vs.any fun v => (untup (resolve c.σ v)).length > 1 then failAt src.ann.start tupleMsg
    if !call then k c (.node (some src.ann) (.sym n) vs) else
    let some f := (← read).ns.fn? n vs.length | failAt src.ann.start s!"関数 '{n}' がありません"
    let xs ← (List.range f.outs).mapM fun _ => do
      let s ← get
      let t := s!"{(← read).ns.pre}{s.nextTemp}"
      set { s with nextTemp := s.nextTemp + 1, temps := (t, src) :: s.temps }
      let x ← newVar t
      -- 組は `let M, D = ..` で受けるので、受けた変数の名前で呼ぶ
      if f.outs > 1 then modify fun s => { s with made := x :: s.made }
      return x
    let g := Term.node (some src.ann) (.sym (predName (← get).env n vs.length)) (vs ++ xs.map .var)
    k { c with goals := c.goals ++ [g] } (tup (xs.map .var))
  | .caseE what pos e arms => eval e c fun c v => do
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
          return ← eval body { c with σ := σ', line := if what == "let" then c.line else pos'.line } k
    let headVars := ((c.ins.map (resolve c.σ)).map UDep.stripAnn).flatMap Term.vars
    if (resolve c.σ v).vars.all headVars.contains then branches v arms [] c k
    else viaAux what pos v arms c k

partial def evalArgs (es : List Exp) (done : List Term) (c : Ctx) (k : Ctx → List Term → C Unit) : C Unit :=
  match es with
  | [] => k c done
  | e :: es => eval e c fun c v => evalArgs es (done ++ [v]) c k

/-- 頭の入力の変数だけでできた値 `v` を、場合ごとの節に分ける。`before` は前の場合のパターン。 -/
partial def branches (v : Term) (arms : List (Term × Exp × Nat)) (before : List Term) (c : Ctx)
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
    for c' in cs do eval e c' k
  branches v rest (before ++ [p]) c k

/-- 途中の結果での場合分け。補助の関数を作り、その頭で分ける。 -/
partial def viaAux (what : String) (pos : Pos) (v : Term) (arms : List (Term × Exp × Nat)) (c : Ctx)
    (k : Ctx → Term → C Unit) : C Unit := do
  let n := (← get).curOuts
  let outIds ← (List.range n).mapM fun _ => newVar "Out"
  let known := (← get).names.size
  let sts ← typing c true outIds
  let goals := c.goals.map (resolve c.σ)
  let scope := (((c.ins.map (resolve c.σ)).map UDep.stripAnn ++ goals).flatMap Term.vars ++ (← get).impl).eraseDups
  -- 頭の型の付け方がいくつもあれば、型はその union
  let union (ts : List Term) := UDep.mkUnion (ts.foldl (fun acc t => if acc.any (·.same t) then acc else acc ++ [t]) [])
  let tys := scope.filterMap fun x =>
    match sts.filterMap fun (_, st) => (UDep.typeOf? st x).map (resolve st.σ) with
    | [] => none
    | ts => some (x, union ts)
  let res := outIds.zipIdx.map fun (x, i) =>
    (x, union (sts.filterMap fun (ps, st) => ps.outs[i]?.map fun a => resolve st.σ a.ty))
  let scope := scope.filter fun x => (tys.lookup x).isSome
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
  branches v arms [] { name, ins := ps.map (·.1) ++ scope.map .var, σ := c.σ, line := pos.line } k
  -- 使わなかった入力を落とす
  let made := (← get).out
  let mine (d : UDep.PClause) := UDep.symName d.head == some name
  let argsOf : Term → List Term | .node _ _ as => as | _ => []
  let used := scope.zipIdx.filterMap fun (x, j) =>
    if (made.filter mine).all fun d => match (argsOf d.head)[ps.length + j]? with
        | some (.var y) => ((d.head :: d.body).flatMap Term.vars).count y == 1
        | _ => false
    then none else some x
  let keep := closeKeep scope tys res used
  let sig ← auxSig name (ps.map (·.2)) keep tys res known pos
  let drop (t : Term) : Term := match t with
    | .node sp l as => .node sp l ((as.zipIdx.filter fun (_, j) => j < ps.length || match scope[j - ps.length]? with
        | some x => keep.contains x
        | none => true).map (·.1))
    | t => t
  modify fun s => { s with env := setSig s.env sig,
                           out := made.map (fun d => if mine d then { d with head := drop d.head } else d) ++ before }
  let rs ← (List.range n).mapM fun _ => newVar "Res"
  let c := { c with goals := c.goals ++ [.node none (.sym name) (ps.map (·.1) ++ keep.map .var ++ rs.map .var)] }
  emit c (tup (rs.map .var))

end

/-- 1 つの関数の等式を、節に直す。 -/
def function (f : Fn) (eqs : List Eqn) : C Unit := do
  modify fun s => { s with names := #[], impl := [], made := [], taken := [], cur := (f.name, f.arity), curOuts := f.outs }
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
    let hidden ← ((q.map fun q => q.impl.map (q.names.getD · "_")).getD []).filterMapM fun n => do
      if isVarName n && (bound.lookup n).isNone then return some (n, ← newVar n) else return none
    modify fun s => { s with impl := hidden.map (·.2) }
    let rhs ← expr (bound ++ hidden) e.rhs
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
      for c' in cs do eval rhs c' emit
      mine := mine ++ [(tuple, e.pos.line)]
    unless some? do
      failAt e.pos s!"'{f.name}' のこの等式には、どの入力も届きません（前の等式がすべて受けます）"
    before := before ++ mine

structure Compiled where
  src : UDep.Source
  temps : List (String × Tree)
  aux : List (String × String)
  /-- 作った節の行。 -/
  lines : List Nat

def compileWith (ops : Ops) (nums : Option (String × String)) (sp : Split) (src : UDep.Source)
    (packed : List (String × Nat)) : Except String (Compiled × List (String × Nat)) := do
  let m : C Unit := do
    for f in sp.names.fns do
      let eqs := sp.eqns.filter fun e => e.fn.name == f.name && e.fn.arity == f.arity
      unless eqs.isEmpty do function f eqs
    let s ← get
    for (p, id) in s.arms.toList.zipIdx do
      unless s.reached.contains id do
        failAt p "この場合には、どの値も届きません（前の場合がすべて受けるか、形が合いません）"
  let (_, s) ← (m { ns := sp.names, ops, nums, packed }).run
    { env := src.env, temps := sp.temps, nextTemp := sp.temps.length + 1 }
  let made := s.out.reverse
  let src := { src with env := s.env, clauses := src.clauses ++ made }
  -- 補助の関数が入っていて、停止性の通らない群
  let plain := src.clauses.map fun c => { c with head := UDep.stripAnn c.head }
  let graph := UDep.callGraph s.env plain
  let stuck := (UDep.sccs graph).filter fun g =>
    g.any (fun k => (graph.getD k []).any g.contains) && (UDep.decreasingGroup s.env g plain).isNone
  let fns := stuck.flatten.filterMap fun k => (s.env.sigs[k]?).bind fun q => s.origin.lookup q.name
  return ({ src, temps := s.temps, aux := s.aux, lines := (made.map (·.line)).eraseDups }, fns.eraseDups)

def compile (ops : Ops) (nums : Option (String × String)) (sp : Split) (src : UDep.Source) : Except String Compiled := do
  let (c, stuck) ← compileWith ops nums sp src []
  if stuck.isEmpty then return c
  let (c', stuck') ← compileWith ops nums sp src stuck
  -- 直らなければ、分かりやすい初めの形でエラーを出す
  return if stuck'.isEmpty then c' else c

end Fp
