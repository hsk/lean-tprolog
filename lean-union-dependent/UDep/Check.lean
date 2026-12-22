import UDep.Load

/-!
# 証明の検査と補完（試作。正しさは未証明）

述語 `p :: X : A -> Y : B` が証明になるのは、次の 3 つが成り立つとき。
1. 型: どの節も、入力が型に合えば、出力が型に合う。検査しながら暗黙の引数を補い、実行する節を作る
2. 網羅性: どんな入力にも、頭の合う節がある（`cover`）
3. 停止性: 呼び合う述語の群（呼び出しのグラフの強連結成分）の中で呼ぶときは、述語ごとに決めた
   入力の位置で、引数が頭の形の真部分項（`decreasingGroup`）

述語は、型を書いたどの述語も呼べる（相互再帰）。
-/
namespace UDep
open Mixfix (Ops)
open Prolog (Term)

def sigOf (env : Env) : Term → Option Sig
  | .node _ (.sym n) as => env.sigs.find? fun s => s.name == n && s.ins.length + s.outs.length == as.length
  | _ => none

def famOf (env : Env) : Term → Option FamDef
  | .node _ (.sym n) as => env.fams.find? fun f => f.name == n && f.idx.length == as.length
  | _ => none

structure ISig where
  ins : List Arg
  outs : List Arg
  impl : List Term
  implTypes : List Term

/-- 述語の型を写す。`rigid` なら型の変数（索引でも名前でもない変数）を、固定した定数にする
（節を書く側では、型の変数は「任意の型」）。 -/
def instSig (s : Sig) (rigid : Bool := false) : M ISig := do
  let r0 ← fresh s.nvars
  let binders := (s.ins ++ s.outs).filterMap (·.binder)
  let locals := sigLocals s
  let isTy (i : Nat) := !s.impl.contains i && !binders.contains i && !locals.contains i
  let r : Term → Term := if rigid then
      Term.sub fun i => if i < s.nvars && isTy i then .node none (.sym (match s.names.getD i "_" with | "_" => s!"T{i}" | n => n)) []
        else r0 (.var i)
    else r0
  let f (a : Arg) : Arg :=
    { binder := a.binder.map fun i => match r (.var i) with | .var j => j | _ => i, ty := r a.ty }
  return { ins := s.ins.map f, outs := s.outs.map f, impl := s.impl.map (fun i => r (.var i)),
           implTypes := s.implTypes.map r }

/-- 暗黙の入力の型を付ける（頭では型を付け、呼ぶ側では確かめる）。 -/
def typeImpl (env : Env) (mode : Mode) (ps : ISig) : M Unit :=
  (ps.impl.zip ps.implTypes).forM fun (t, T) => discard (check env mode (fuelOf t) t T)

def bindArg (a : Arg) (t : Term) : M Unit :=
  match a.binder with
  | some b => unify (.var b) t
  | none => pure ()

/-! ## 表示 -/

partial def showSigTy (ops : Ops) (names : List String) (T : Term) : String :=
  match predTy? T with
  | some pt =>
    let one : Option Term × Term → String := fun (b, A) =>
      let sv := match b with
        | some v => Prolog.show' ops v names
        | none => "_"
      -- 読み込みで振った名前（`_`）は書かない
      if sv == "_" then showSigTy ops names A else s!"{sv} : {showSigTy ops names A}"
    let os := if pt.outs.isEmpty then "" else s!" -> {", ".intercalate (pt.outs.map one)}"
    s!"({", ".intercalate (pt.ins.map one)}{os})"
  | none => Prolog.show' ops T names

def showSig (ops : Ops) (s : Sig) : String :=
  let ty (T : Term) := showSigTy ops s.names T
  let arg (a : Arg) := match a.binder with
    | some b =>
      -- 読み込みで振った名前（`_`）は書かない
      if s.names.getD b "?" == "_" then ty a.ty
      else s!"{s.names.getD b "?"} : {ty a.ty}"
    | none => ty a.ty
  let ins := ", ".intercalate (s.ins.map arg)
  if s.outs.isEmpty then ins else s!"{ins} -> {", ".intercalate (s.outs.map arg)}"

/-! ## 節の検査 -/

def stepV (sts : List St) (m : St → M α) (err : St → String) : Except String (List (α × St)) :=
  let r := sts.flatMap fun s => m s s
  if r.isEmpty then .error (err (sts.headD {})) else .ok r

structure Ctx where
  env : Env
  ops : Ops
  c : PClause
  self : Nat

def Ctx.label (x : Ctx) : String := s!"{x.c.line} 行の節"

/-- 表示の名前: 節の変数は節の名前、名前のない変数（呼んだ述語の型の変数など）は、出てきた順に `?A`、`?B` … -/
def dispNames (base : List String) (ts : List Term) : List String :=
  let all := ts.flatMap Term.vars
  let fresh := (all.eraseDups.filter (· ≥ base.length))
  let mx := all.foldl max 0
  let letter (k : Nat) : String :=
    if k < 26 then "?" ++ toString (Char.ofNat ('A'.toNat + k)) else s!"?T{k}"
  (List.range (max (mx + 1) base.length)).map fun i =>
    if h : i < base.length then base[i] else match fresh.idxOf? i with
      | some k => letter k
      | none => s!"?{i}"

/-- 型の表示。述語の型は `(A -> B)` の形にする。 -/
partial def showTy (ops : Ops) (names : List String) (T : Term) : String :=
  match predTy? T with
  | some pt =>
    -- 名前が型のどこにも出てこないなら書かない（読み込みで振った名前など）
    let used := (pt.ins ++ pt.outs).flatMap (·.2.vars)
    let one : Option Term × Term → String := fun (b, A) =>
      let sv := match b with
        | some (.var v) => if used.contains v then Prolog.show' ops (.var v) names else "_"
        | some v => Prolog.show' ops v names
        | none => "_"
      if sv == "_" then showTy ops names A else s!"{sv} : {showTy ops names A}"
    let os := if pt.outs.isEmpty then "" else s!" -> {", ".intercalate (pt.outs.map one)}"
    s!"({", ".intercalate (pt.ins.map one)}{os})"
  | none =>
    -- `?A` は読み直せない名前なので、仮の名前で書いてから置き換える
    let tmp := names.zipIdx.map fun (n, i) => if n.startsWith "?" then s!"QQ{i}QQ" else n
    let out := Prolog.show' ops (plainNames T) tmp
    names.zipIdx.foldl (fun acc (n, i) =>
      if n.startsWith "?" then acc.replace s!"QQ{i}QQ" n else acc) out

/-- 述語の型の、型のどこにも出てこない名前（読み込みで振った名前など）を落とす。 -/
partial def dropUnusedBinders : Term → Term
  | t@(.node sp l args) => match predTy? t with
    | some pt =>
      let used := (pt.ins ++ pt.outs).flatMap (·.2.vars)
      let f : Option Term × Term → Option Term × Term := fun (b, A) =>
        let b' := match b with
          | some (.var v) => if used.contains v then b else none
          | _ => b
        (b', dropUnusedBinders A)
      PredTy.toTerm { pt with ins := pt.ins.map f, outs := pt.outs.map f }
    | none => .node sp l (args.map dropUnusedBinders)
  | t => t

/-- いくつかの項を、名前を揃えて表示する。 -/
def Ctx.showMany (x : Ctx) (s : St) (ts : List Term) : List String :=
  let ts := ts.map fun t => dropUnusedBinders (hide x.env (resolve s.σ t))
  let names := dispNames x.c.names ts
  ts.map (showTy x.ops names)

def Ctx.show (x : Ctx) (s : St) (t : Term) : String :=
  (x.showMany s [t]).headD ""

def mismatch (x : Ctx) (what : String) (t T : Term) (s : St) : String :=
  let unbound := (resolve s.σ t).vars.filter fun v => (typeOf? s v).isNone
  if !unbound.isEmpty then
    s!"{x.label}: {what} {x.show s t} に、値の決まっていない変数があります: " ++
      ", ".intercalate (unbound.map fun v => x.show s (.var v))
  else
    let gotT := match walk s.σ t with
      | .var v => typeOf? s v
      | _ => none
    let shown := x.showMany s ([t, T] ++ gotT.toList)
    let got := match shown[2]? with
      | some A => s!"\n    項の型:   {A}"
      | none => ""
    -- 述語を渡した所なら、渡した述語の型も出す
    let passed := match predTy? (resolve s.σ T), walk s.σ t with
      | some _, .node _ (.sym f) _ =>
        let qs := x.env.sigs.filter fun (q : Sig) => q.name == f || q.name.startsWith (f ++ "/")
        String.join (qs.map fun q => s!"\n    渡した述語: {f} :: {showSig x.ops q}")
      | _, _ => ""
    s!"{x.label}: {what} {shown.headD ""} が型に合いません\n    求める型: {shown[1]?.getD ""}{got}{passed}"

/-- 型に合わない理由: 述語を渡した所なら、先に渡した引数のどれが合わないかを探して、そこを指す。 -/
partial def explain (x : Ctx) (what : String) (t T : Term) (s : St) : String :=
  match predTy? (resolve s.σ T), walk s.σ t with
  | some pt, .node _ l args =>
    match (passPrep x.env l args pt s).head? with
    | some ((q, r), s1) => Id.run do
      let mut cur := s1
      for (u, a) in args.zip q.ins do
        match (check x.env .body (fuelOf u) u (r a.ty) cur).head? with
        | some (_, c) => cur := c
        | none => return explain x s!"{q.name} に先に渡した入力" u (r a.ty) cur
      return mismatch x what t T s
    | none => mismatch x what t T s
  | _, _ => mismatch x what t T s

/-- 補った節（まだ状態の置き換えをしていない）。 -/
structure Elab where
  head : Term := .var 0
  body : List Term := []

/-- 本体のゴールを 1 つ進める。補ったゴールを返す。 -/
partial def goalStep (x : Ctx) (used : List Nat) (sts : List (List Term × St)) (g : Term) :
    Except String (List (List Term × St) × List Nat) := do
  -- 述語の引数を呼ぶ: call[F, 入力.., 出力..]
  if let .node sp (.sym "call") (f :: rest) := g then
    -- 名前を直接書いたなら、ふつうの呼び出し
    if let .node _ (.sym n) caps := f then
      return ← goalStep x used sts (.node sp (.sym n) (caps ++ rest))
    let .var fv := f | throw s!"{x.label}: call の最初の引数は、述語の引数（変数）か述語の名前にします"
    let mut res := []
    let mut outVars : List Nat := []
    let mut firstErr : Option String := none
    for (done, s) in sts do
      let some A := typeOf? s fv | throw s!"{x.label}: call の {x.show {} f} は、述語の型の引数ではありません"
      let some pt0 := predTy? (resolve s.σ A)
        | throw s!"{x.label}: call の {x.show {} f} の型 {x.show s A} は、述語の型ではありません"
      unless pt0.ins.length + pt0.outs.length == rest.length do
        throw s!"{x.label}: call の {x.show {} f} は、引数を {pt0.ins.length + pt0.outs.length} 個取ります"
      let ai := pt0.ins
      let ao := pt0.outs
      let ins := rest.take ai.length
      let outs := rest.drop ai.length
      outVars := []
      for o in outs do
        match o with
        | .var v =>
          if used.contains v || outVars.contains v then
            throw s!"{x.label}: call の出力 {x.show {} o} は、新しい変数にします"
          outVars := outVars ++ [v]
        | _ => throw s!"{x.label}: call の出力 {x.show {} o} は、変数にします"
      let m : M Term := do
        -- 局所の変数は、呼ぶたびに新しくする
        let pt := pt0.freshen (← newVars pt0.locals.length)
        for ((b, _), t) in pt.ins.zip ins ++ pt.outs.zip outs do
          if let some v := b then unify v t
        let ins' ← (ins.zip pt.ins).mapM fun (t, (_, T)) => check x.env .body (fuelOf t) t T
        for (v, (_, T)) in outVars.zip pt.outs do
          M.modify fun s => { s with Γ := s.Γ ++ [(v, T)] }
        freeze
        return .node sp (.sym "call") (f :: ins' ++ outs)
      match m s with
      | r@(_ :: _) => res := res ++ r.map fun (g', s') => (done ++ [g'], s')
      | [] =>
        let err := Id.run do
          let mut cur := s
          for (t, (_, T)) in ins.zip ai do
            match (check x.env .body (fuelOf t) t T cur).head? with
            | some (_, c) => cur := c
            | none => return explain x s!"call の入力" t T cur
          return s!"{x.label}: call が型に合いません"
        firstErr := firstErr <|> some err
    if res.isEmpty then throw (firstErr.getD s!"{x.label}: call が型に合いません")
    return (res, used ++ outVars)
  let some q := sigOf x.env g | throw s!"{x.label}: 型のない述語を呼んでいます: {x.show {} g}"
  let .node sp l args := g | throw s!"{x.label}: ゴールが述語ではありません"
  let ins := args.take q.ins.length
  let outs := args.drop q.ins.length
  let mut outVars : List Nat := []
  for o in outs do
    match o with
    | .var v =>
      if used.contains v || outVars.contains v then
        throw s!"{x.label}: {q.name} の出力 {x.show {} o} は、新しい変数にします"
      outVars := outVars ++ [v]
    | _ => throw s!"{x.label}: {q.name} の出力 {x.show {} o} は、変数にします（形を書くと失敗しうる）"
  let mut res := []
  let mut firstErr : Option String := none
  for (done, s) in sts do
    let m : M Term := do
      let qs ← instSig q
      (qs.ins.zip ins).forM fun (a, t) => bindArg a t
      (qs.outs.zip outs).forM fun (a, t) => bindArg a t
      -- 変数の入力を先に検査して型の変数を決め、構成子で作る入力（`vl` など、暗黙の引数の型を
      -- 確かめる必要があるもの）は後にする。結果は元の順に戻す
      let order := (List.range ins.length).filter (fun i => match ins[i]? with | some (.var _) => true | _ => false) ++
        (List.range ins.length).filter (fun i => match ins[i]? with | some (.var _) => false | _ => true)
      let checked ← order.filterMapM fun i => do
        match ins[i]?, qs.ins[i]? with
        | some t, some a => return some (i, ← check x.env .body (fuelOf t) t a.ty)
        | _, _ => return none
      let ins' := (List.range ins.length).map fun i => ((checked.find? (·.1 == i)).map (·.2)).getD ins[i]!
      typeImpl x.env .body qs
      for (v, a) in outVars.zip qs.outs do
        M.modify fun s => { s with Γ := s.Γ ++ [(v, a.ty)] }
      freeze
      return .node sp l (qs.impl ++ ins' ++ outs)
    match m s with
    | r@(_ :: _) => res := res ++ r.map fun (g', s') => (done ++ [g'], s')
    | [] =>
      -- どの入力で失敗したかを探す
      let err := Id.run do
        let some (qs, s1) := (instSig q false s).head? | return s!"{x.label}: {q.name} が呼べません"
        let mut cur := s1
        for (a, t) in qs.ins.zip ins do
          if let some (_, c) := (bindArg a t cur).head? then cur := c
        for (a, t) in qs.outs.zip outs do
          if let some (_, c) := (bindArg a t cur).head? then cur := c
        let pairs := ins.zip qs.ins
        for (t, a) in pairs.filter (fun (t, _) => match t with | .var _ => true | _ => false) ++
            pairs.filter (fun (t, _) => match t with | .var _ => false | _ => true) do
          match (check x.env .body (fuelOf t) t a.ty cur).head? with
          | some (_, c) => cur := c
          | none => return explain x s!"{q.name} の入力" t a.ty cur
        return s!"{x.label}: {q.name} が呼べません"
      firstErr := firstErr <|> some err
  if res.isEmpty then throw (firstErr.getD s!"{x.label}: {q.name} が呼べません")
  return (res, used ++ outVars)

/-- 変数を 0 から振り直した Prolog の節。 -/
def toClause (names : List String) (head : Term) (body : List Term) : Prolog.Clause × List String :=
  let vs := ((head :: body).flatMap Term.vars).eraseDups
  -- 節の変数（名前のあるもの）を先に、同じ番号で
  let named := (List.range names.length).filter vs.contains
  let order := named ++ vs.filter (· ≥ names.length)
  let ren (t : Term) := t.sub fun v => .var ((order.idxOf? v).getD 0)
  let nm := order.map fun v => names.getD v "_"
  ({ name := "", head := ren head, body := body.map ren, nvars := order.length }, nm)

/-- 節の頭に型を付ける。付け方ごとの、写した述語の型、補った入力、状態を返す。 -/
def checkHead (x : Ctx) (p : Sig) (ins outs : List Term) : Except String (List ((ISig × List Term) × St)) :=
  let env := x.env
  let c := x.c
  let st0 : St := { next := c.names.length }
  -- 頭の入力: すべての変数を決めてよい
  stepV [st0] (fun _ => do
      let ps ← instSig p (rigid := true)
      -- 型の中の暗黙の名前を、節で同じ名前の変数として使える
      for (i, t) in p.impl.zip ps.impl do
        if let some j := c.names.idxOf? (p.names.getD i "") then unify (.var j) t
      (ps.ins.zip ins).forM fun (a, t) => bindArg a t
      (ps.outs.zip outs).forM fun (a, t) => bindArg a t
      typeImpl env .pat ps
      ps.ins.forM fun a => wfType env .pat a.ty
      let ins' ← (ins.zip ps.ins).mapM fun (t, a) => check env .pat (fuelOf t) t a.ty
      propagate env
      freeze
      return (ps, ins'))
    (fun _ => s!"{x.label}: 入力の形が型に合いません")

/-- 節が型に合うかを調べ、暗黙の引数を補った節を返す。 -/
def checkClause (env : Env) (ops : Ops) (self : Nat) (c : PClause) : Except String (List Prolog.Clause) := do
  let x : Ctx := { env, ops, c, self }
  let some p := sigOf env c.head | throw s!"{x.label}: 型のない述語の節です: {x.show {} c.head}"
  let .node sp l args := c.head | throw s!"{x.label}: 頭が述語ではありません"
  let ins := args.take p.ins.length
  let outs := args.drop p.ins.length
  let heads ← checkHead x p ins outs
  -- 頭の型の付け方のすべてで、本体と出力を調べる。付け方ごとに、補った節を作る
  let mut clauses : List Prolog.Clause := []
  for ((ps, ins'), h) in heads do
    -- 出力にだけ出てくる「ある」の変数（`prdStep[ins, V, eprdS]` の `V`）は、出力の導出の型で決めてよい
    let inVars := (ps.impl ++ ins').flatMap (fun t => (resolve h.σ t).vars)
    let bodyVars := c.body.flatMap Term.vars
    let cands := (ps.outs.filterMap (·.binder)).map Term.var ++
      (outs.flatMap Term.vars |>.filter (fun v => !bodyVars.contains v && !(ins.flatMap Term.vars).contains v)).map Term.var
    let extra := cands.filterMap fun t => match walk h.σ t with
      | .var v => if inVars.contains v then none else some v
      | _ => none
    let h := { h with flexExtra := extra }
    let mut cur : List (List Term × St) := [([], h)]
    let mut used := (ins.map stripAnn).flatMap Term.vars
    for g in c.body do
      let (c', u') ← goalStep x used cur g
      cur := c'
      used := u'
    let mut best : Option String := none
    let mut done : Option Prolog.Clause := none
    for (goals, s) in cur do
      if done.isSome then break
      let m0 : M (List Term) := (outs.zip ps.outs).mapM fun (t, a) => check env .body (fuelOf t) t a.ty
      -- 決まっていない変数の出力（`prdStep[ins, V, eprdS]` の `V`）は、ほかの出力の型から決まる。
      -- そのため、元の順で通らなければ、その変数の出力を後に調べる
      let isVar (t : Term) := match walk s.σ t with | .var v => s.flexExtra.contains v | _ => false
      let idx := (List.range outs.length).filter (fun i => !isVar outs[i]!) ++
        (List.range outs.length).filter (fun i => isVar outs[i]!)
      let m1 : M (List Term) := do
        let r ← idx.mapM fun i => do
          match outs[i]?, ps.outs[i]? with
          | some t, some a => return (i, ← check env .body (fuelOf t) t a.ty)
          | _, _ => M.fail
        return (List.range outs.length).map fun i => ((r.find? (·.1 == i)).map (·.2)).getD outs[i]!
      match ((m0 s).head? <|> (m1 s).head?) with
      | some (outs', s') =>
        let head := resolve s'.σ (.node sp l (ps.impl ++ ins' ++ outs'))
        let body := goals.map (resolve s'.σ)
        done := some (toClause c.names head body).1
      | none =>
        -- 失敗した出力を探す
        let mut s1 := s
        for (t, a) in outs.zip ps.outs do
          match (check env .body (fuelOf t) t a.ty s1).head? with
          | some (_, s2) => s1 := s2
          | none => best := best <|> some (mismatch x "出力" t a.ty s1); break
    match done with
    | some cl =>
      unless clauses.any (fun d => d.head.same cl.head && Term.same.sameList d.body cl.body) do
        clauses := clauses ++ [cl]
    | none => throw (best.getD s!"{x.label}: 出力が型に合いません")
  return clauses

/-! ## 網羅性 -/

/-- 構成子の暗黙の引数は、明示の引数から決まるので、比べない。 -/
partial def matchT (env : Env) (m : List (Nat × Term)) : Term → Term → Option (List (Nat × Term))
  | .var x, t => match m.lookup x with
    | some u => if u.same t then some m else none
    | none => some ((x, t) :: m)
  | .node _ l ps, .node _ l' ts =>
    if l == l' && ps.length == ts.length then
      let k := match l with | .sym n => (env.ktor? n).map (·.nimpl) |>.getD 0 | _ => 0
      ((ps.drop k).zip (ts.drop k)).foldlM (fun m (p, t) => matchT env m p t) m
    else none
  | _, _ => none

partial def splitVar (env : Env) : Term → Term → Option Nat
  | .var _, _ => none
  | .node .., .var x => some x
  | .node _ l ps, .node _ l' ts =>
    if l == l' && ps.length == ts.length then
      let k := match l with | .sym n => (env.ktor? n).map (·.nimpl) |>.getD 0 | _ => 0
      ((ps.drop k).zip (ts.drop k)).findSome? fun (p, t) => splitVar env p t
    else none

/-- 型の値の、頭の構成子の候補（名前と、項の中の引数の数）。`none` は分けられない型（型の変数か top）。 -/
partial def candidates (env : Env) (fuel : Nat) (T : Term) : Option (List (Mixfix.Label × Nat)) :=
  if fuel == 0 then none else
  match shape env T with
  | .union a b => do return (← candidates env (fuel - 1) a) ++ (← candidates env (fuel - 1) b)
  | .inter a _ => candidates env (fuel - 1) a
  | .data d as => candidates env (fuel - 1) (unfold d as)
  | .con l as => if (match l with | .sym n => Prolog.isVarName n | _ => false) && as.isEmpty then none
                 else some [(l, as.length)]
  | .fam f _ => some <| (env.ktors.filter fun k => symName k.result == some f).map
      fun k => (.sym k.name, k.nimpl + k.args.length)
  | .bot => some []
  | .top | .var _ => none

partial def coverCase (env : Env) (ops : Ops) (pats : List (List Term)) (fuel : Nat)
    (case : List Term) (s : St) : Except String Unit := do
  let case := case.map (resolve s.σ)
  if pats.any fun ps => ps.length == case.length &&
      ((ps.zip case).foldlM (fun m (p, t) => matchT env m p t) []).isSome then return
  let blank (t : Term) := t.sub fun _ => .node none (.sym "_") []
  let shown := ", ".intercalate (case.map fun t => Prolog.show' ops (hide env (blank t)) [])
  let split (x : Nat) : Option (List St) := do
    let T ← typeOf? s x
    -- 述語の型の値は分けられない（構成子がないのは、値がないからではない）
    if (predTy? (resolve s.σ T)).isSome then none
    let ks ← candidates env 20 (resolve s.σ T)
    return ks.eraseDups.flatMap fun (l, n) =>
      let m : M Unit := do
        let vs ← newVars n
        let t := Term.node none l vs
        M.modify fun s => { s with Γ := s.Γ.filter (·.1 != x) }
        discard (check env .pat (fuelOf t) t T)
        unify (.var x) t
        propagate env
      (m s).map (·.2)
  match pats.findSome? fun ps => (ps.zip case).findSome? fun (p, t) => splitVar env p t with
  | some x =>
    if fuel == 0 then throw s!"入力 {shown} で、場合分けが深すぎます"
    let some sts := split x
      | throw s!"入力 {shown} の中の値は、型の変数の値なので場合分けできません"
    for s' in sts do coverCase env ops pats (fuel - 1) case s'
  | none =>
    -- 節が分けない入力でも、どの構成子も索引が合わなければ、値がないので覆えている
    let vars := (case.flatMap Term.vars).eraseDups
    unless vars.any (fun x => (split x).any List.isEmpty) do
      throw s!"入力 {shown} に合う節がありません"

/-- `pats` は補った節の、明示の入力。 -/
def cover (env : Env) (ops : Ops) (p : Sig) (pats : List (List Term)) : Except String Unit := do
  let m : M (List Term) := do
    let ps ← instSig p (rigid := true)
    let ys ← newVars ps.ins.length
    (ps.ins.zip ys).forM fun (a, y) => bindArg a y
    typeImpl env .pat ps
    ps.ins.forM fun a => wfType env .pat a.ty
    (ps.ins.zip ys).forM fun (a, y) => discard (check env .pat (fuelOf y) y a.ty)
    return ys
  for (ys, s) in m {} do
    coverCase env ops pats 12 ys s

/-! ## 停止性 -/

/-- `a` は `t` の真部分項（位置は無視）。仕様と、大きさが減ることは `UDepProofs/Measure.lean`。 -/
def properSub (a : Term) : Term → Bool
  | .node _ _ cs => properSubList cs
  | .var _ => false
where
  properSubList : List Term → Bool
    | [] => false
    | c :: cs => c.same a || properSub a c || properSubList cs

/-- `call[f[..], ..]` は `f[.., ..]` の呼び出し。 -/
def directCall : Term → Term
  | .node sp (.sym "call") (.node _ (.sym n) caps :: rest) => .node sp (.sym n) (caps ++ rest)
  | g => g

/-- ゴールが述語の引数に渡す述語の番号（名前が同じものはすべて）。渡した述語は、後で呼ばれうる。 -/
def passedPreds (env : Env) (g : Term) : List Nat :=
  match sigOf env g, g with
  | some q, .node _ _ args =>
    (List.range q.ins.length).flatMap fun i =>
      match q.ins[i]?, (args[i]? : Option Term) with
      | some a, some (Term.node _ (.sym f) _) =>
        if (predTy? a.ty).isSome then
          (List.range env.sigs.length).filter fun k => match env.sigs[k]? with
            | some s => s.name == f || s.name.startsWith (f ++ "/")
            | none => false
        else []
      | _, _ => []
  | _, _ => []

/-- 高階に関わる述語: 述語の型の引数を持つか、本体で述語を渡すか `call` を使う。
物差し（並べた入力で実行する）は述語の値を作れないので、対象から外す（証明書は核が確かめる）。 -/
def usesHO (env : Env) (cs : List PClause) : List String :=
  env.sigs.filterMap fun p =>
    let hasArrow := p.ins.any fun a => (predTy? a.ty).isSome
    let mine := cs.filter fun c => match sigOf env c.head with
      | some q => q.name == p.name
      | none => false
    let passes := mine.any fun c => c.body.any fun g =>
      symName g == some "call" || !(passedPreds env g).isEmpty
    if hasArrow || passes then some p.name else none

/-- 述語の番号ごとの、呼ぶ述語の番号（節の本体から）。 -/
def callGraph (env : Env) (cs : List PClause) : List (List Nat) :=
  (List.range env.sigs.length).map fun i => match env.sigs[i]? with
    | none => []
    | some p =>
      let mine := cs.filter fun c => match sigOf env c.head with
        | some q => q.name == p.name
        | none => false
      mine.flatMap fun c => c.body.flatMap fun g =>
        let direct := match sigOf env (directCall g) with
          | some q => (env.sigs.findIdx? (·.name == q.name)).toList
          | none => []
        direct ++ passedPreds env g

/-- 呼び合う述語の群（強連結成分）。呼ばれる側の群が先に来る順に並べる。 -/
def sccs (g : List (List Nat)) : List (List Nat) := Id.run do
  let n := g.length
  -- 到達できる述語（推移閉包）
  let mut reach : Array (List Nat) := (g.map (·.eraseDups)).toArray
  for _ in List.range n do
    reach := reach.map fun r => (r ++ r.flatMap fun k => reach.getD k []).eraseDups
  let comp (i : Nat) := (List.range n).filter fun k => k == i || ((reach.getD i []).contains k && (reach.getD k []).contains i)
  let mut done : List Nat := []
  let mut out : List (List Nat) := []
  for _ in List.range n do
    for i in List.range n do
      if !done.contains i then
        let c := comp i
        -- 群の外で呼ぶ述語が、すべて済んでいる
        if c.all fun k => (g.getD k []).all fun m => c.contains m || done.contains m then
          out := out ++ [c]
          done := done ++ c
  return out

/-- 群の述語ごとに入力の位置を選び、群の中の呼び出しで、引数が頭の真部分項になるようにする。
同じ項で呼ぶのは、その呼び出しが輪を作らない時だけよい（述語に順位を付け、大きさと順位の辞書式で減る）。 -/
def decreasingGroup (env : Env) (grp : List Nat) (cs : List PClause) : Option (List (Nat × Nat)) :=
  let calls := grp.flatMap fun i => match env.sigs[i]? with
    | none => []
    | some p => (cs.filter fun c => symName c.head == some p.name).flatMap fun c =>
      let hs := match c.head with | .node _ _ as => as | _ => []
      c.body.filterMap fun g => match sigOf env (directCall g) with
        | some q => match env.sigs.findIdx? (·.name == q.name) with
          | some qi => if grp.contains qi then
              some (i, qi, hs, match directCall g with | .node _ _ as => as | _ => []) else none
          | none => none
        | none => none
  let choices := grp.foldr (fun i acc => match env.sigs[i]? with
    | some p => (List.range p.ins.length).flatMap fun j => acc.map ((i, j) :: ·)
    | none => []) [[]]
  -- 呼び出しごとに: 0 は失敗、1 は真部分項、2 は同じ項（順位で減らす）
  let kind (js : List (Nat × Nat)) (e : Nat × Nat × List Term × List Term) : Nat :=
    let (i, qi, hs, as) := e
    match js.lookup i, js.lookup qi with
    | some j, some jq => match hs[j]?, as[jq]? with
      | some h, some a => if properSub a h then 1 else if a.same h then 2 else 0
      | _, _ => 0
    | _, _ => 0
  choices.find? fun js =>
    let ks := calls.map (kind js)
    ks.all (· != 0) &&
      -- 同じ項での呼び出しが輪を作らない
      (let eq := (calls.zip ks).filterMap fun ((i, qi, _, _), k) => if k == 2 then some (i, qi) else none
       let step (rs : List (Nat × Nat)) : List (Nat × Nat) := rs.map fun (i, r) =>
         (i, eq.foldl (fun m (x, y) => if x == i then max m ((rs.lookup y).getD 0 + 1) else m) r)
       let rs := (List.range (grp.length + 1)).foldl (fun rs _ => step rs) (grp.map (·, 0))
       eq.all fun (x, y) => (rs.lookup y).getD 0 < (rs.lookup x).getD 0)

/-! ## 全体 -/

structure Report where
  errors : List String
  proved : List String
  /-- 証明できた述語の型（`proved` と同じ順）。 -/
  provedSigs : List Sig := []
  /-- 補った節（証明の述語）。 -/
  program : Prolog.Program

def checkAll (src : Source) : Report := Id.run do
  let env := src.env
  let mut errs : List String := []
  for c in src.clauses do
    if (sigOf env c.head).isNone then
      errs := errs ++ [s!"{c.line} 行の節: 型のない述語の節です: {Prolog.show' src.ops c.head c.names}"]
  let mut proved := []
  let mut provedSigs : List Sig := []
  let mut program := []
  -- 停止性は、頭の注釈 `(u : 型)` を外した形で調べる（注釈の型の中の変数は部分項ではない）
  let plain := src.clauses.map fun c => { c with head := stripAnn c.head }
  let graph := callGraph env plain
  let groups := sccs graph
  for (p, i) in env.sigs.zipIdx do
    let cs := src.clauses.filter fun c => match sigOf env c.head with
      | some q => q.name == p.name
      | none => false
    let mut es : List String := []
    let mut elabs := []
    for c in cs do
      match checkClause env src.ops i c with
      | .ok e => elabs := elabs ++ e
      | .error e => es := es ++ [e]
    if es.isEmpty then
      let pats := elabs.map fun c => match c.head with
        | .node _ _ as => (as.drop p.impl.length).take p.ins.length
        | _ => []
      if let .error e := cover env src.ops p pats then es := es ++ [s!"{p.name}: {e}"]
    let some grp := groups.find? (·.contains i) | continue
    let passesGroup := cs.any fun c => c.body.any fun g => (passedPreds env g).any grp.contains
    if passesGroup then
      es := es ++ [s!"{p.name}: 呼び合う述語（自分も）を、述語の引数に渡しています。停止が確かめられません"]
    let recursive := grp.any fun k => (graph.getD k []).any grp.contains
    if recursive && (decreasingGroup env grp plain).isNone then
      if grp.length == 1 then
        es := es ++ [s!"{p.name}: 自分を呼ぶ所で、小さくなる入力が見つかりません"]
      else
        let names := grp.filterMap fun k => env.sigs[k]?.map (·.name)
        es := es ++ [s!"{p.name}: 呼び合う述語 {names} で、小さくなる入力が見つかりません"]
    if es.isEmpty then
      proved := proved ++ [s!"{plainName p.name} :: {showSig src.ops p}"]
      provedSigs := provedSigs ++ [p]
    errs := errs ++ es
    program := program ++ elabs
  -- 暗黙の引数のある述語を call で呼べるように、暗黙の引数を補う中継ぎの節
  let wrappers := env.sigs.filterMap fun p =>
    if p.impl.isEmpty then none else
    let n := p.ins.length + p.outs.length
    let xs := (List.range n).map Term.var
    let is := (List.range p.impl.length).map fun i => Term.var (n + i)
    some { name := "", head := .node none (.sym p.name) xs,
           body := [.node none (.sym p.name) (is ++ xs)], nvars := n + p.impl.length : Prolog.Clause }
  return { errors := errs.map showOverloads, proved, provedSigs, program := program ++ wrappers }

/-! ## 問い合わせ -/

partial def conjList : Term → List Term
  | .node _ (.mix "_,_") [a, b] => conjList a ++ conjList b
  | t => [t]

/-- 問い合わせに暗黙の引数を補う。判断の型のゴールには、導出を受け取る変数を足す。 -/
def elabQuery (env : Env) (q : Prolog.Query) : Except String Prolog.Query := do
  let goals := conjList q.goal
  let m : M (List Term × List Nat) := do
    let mut out := []
    let mut proofs : List Nat := []
    for g in goals do
      let .node sp l args := g | M.fail
      if (famOf env g).isSome then
        wfType env .pat g
        let s ← M.get
        M.set { s with next := s.next + 1 }
        out := out ++ [.node sp l (args ++ [.var s.next])]
        proofs := proofs ++ [s.next]
      else if let some _ := famOf env (.node sp l args.dropLast) then
        -- 最後の引数が導出: plus[A, B, R, D]
        let J := Term.node sp l args.dropLast
        wfType env .pat J
        let some d := args.getLast? | M.fail
        let d' ← check env .pat (fuelOf d) d J
        out := out ++ [.node sp l (args.dropLast ++ [d'])]
      else if let some p := sigOf env g then
        let ps ← instSig p
        (ps.ins.zip (args.take p.ins.length)).forM fun (a, t) => bindArg a t
        (ps.outs.zip (args.drop p.ins.length)).forM fun (a, t) => bindArg a t
        let args' ← (args.zip (ps.ins ++ ps.outs)).mapM fun (t, a) => check env .pat (fuelOf t) t a.ty
        out := out ++ [.node sp l (ps.impl ++ args')]
      else M.fail
    return (out, proofs)
  match (m { next := q.names.length }).head? with
  | none => throw "問い合わせの型が合いません"
  | some ((gs, proofs), s) =>
    let gs := gs.map (resolve s.σ)
    let n := q.names.length
    let pname (i : Nat) := if proofs.length == 1 then "証明" else s!"証明{i + 1}"
    -- 補った時に値が決まった問い合わせの変数は、等式で残す
    let eqs := (List.range n).filterMap fun v => match resolve s.σ (.var v) with
      | .var w => if w == v then none else some (Term.node none (.mix "_=_") [.var v, .var w])
      | t => some (Term.node none (.mix "_=_") [.var v, t])
    let gs := eqs ++ gs
    let others := (gs.flatMap Term.vars).eraseDups.filter fun v => v ≥ n && !proofs.contains v
    let order := (List.range n) ++ proofs ++ others
    let ren (t : Term) := t.sub fun v => .var ((order.idxOf? v).getD 0)
    let names := q.names ++ (List.range proofs.length).map pname ++ others.map fun _ => "_"
    let goal := match gs.map ren with
      | [] => .node none (.sym "true") []
      | g :: rest => rest.foldl (fun a b => .node none (.mix "_,_") [a, b]) g
    return { goal, names }

end UDep
