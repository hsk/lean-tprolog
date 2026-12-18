import UDep.Load

/-!
# 証明の検査（試作。正しさは未証明）

述語 `p :: X : A -> Y : B` が証明になるのは、次の 3 つが成り立つとき。
1. 型: どの節も、入力が型に合えば、出力が型に合う（節ごとに検査）
2. 網羅性: どんな入力にも、頭の合う節がある（`cover`）
3. 停止性: 自分を呼ぶときは、ある入力の位置で、引数が頭の形の真部分項（`terminates`）

述語が呼べるのは、自分と、前に型を書いた述語だけ（相互再帰はまだない）。
-/
namespace UDep
open Mixfix (Ops)
open Prolog (Term)

def sigOf (env : Env) : Term → Option Sig
  | .node _ (.sym n) as => env.sigs.find? fun s => s.name == n && s.ins.length + s.outs.length == as.length
  | _ => none

def newVars (n : Nat) : M (List Term) := fun s =>
  [((List.range n).map fun i => .var (s.next + i), { s with next := s.next + n })]

/-- 述語の型を、新しい変数に写す。 -/
def instSig (s : Sig) : M (List Arg × List Arg) := do
  let r ← fresh s.nvars
  let f (a : Arg) : Arg :=
    { binder := a.binder.map fun i => match r (.var i) with | .var j => j | _ => i, ty := r a.ty }
  return (s.ins.map f, s.outs.map f)

def bindArg (a : Arg) (t : Term) : M Unit :=
  match a.binder with
  | some b => unify (.var b) t
  | none => pure ()

/-! ## 表示 -/

def showT (ops : Ops) (names : List String) (s : St) (t : Term) : String :=
  Prolog.show' ops (resolve s.σ t) names

def showSig (ops : Ops) (s : Sig) : String :=
  let arg (a : Arg) := match a.binder with
    | some b => s!"{s.names.getD b "?"} : {Prolog.show' ops a.ty s.names}"
    | none => Prolog.show' ops a.ty s.names
  let ins := ", ".intercalate (s.ins.map arg)
  if s.outs.isEmpty then ins else s!"{ins} -> {", ".intercalate (s.outs.map arg)}"

/-! ## 節の検査 -/

/-- 計算を、今ある状態のすべてで進める。どれでも失敗したら、`err` を返す。 -/
def step (sts : List St) (m : M Unit) (err : St → String) : Except String (List St) :=
  let r := sts.flatMap fun s => (m s).map (·.2)
  if r.isEmpty then .error (err (sts.headD {})) else .ok r

/-- 値を返す計算を、状態のすべてで進める。 -/
def stepV (sts : List St) (m : M α) (err : String) : Except String (List (α × St)) :=
  let r := sts.flatMap m
  if r.isEmpty then .error err else .ok r

structure Ctx where
  env : Env
  ops : Ops
  c : PClause
  /-- この節の述語の番号（呼べる述語の範囲）。 -/
  self : Nat

def Ctx.label (x : Ctx) : String := s!"{x.c.line} 行の節"

def Ctx.show (x : Ctx) (s : St) (t : Term) : String := showT x.ops x.c.names s t

/-- 型の合わない項の説明。 -/
def mismatch (x : Ctx) (what : String) (t T : Term) (s : St) : String :=
  let unbound := (resolve s.σ t).vars.filter fun v => (typeOf? s v).isNone
  if !unbound.isEmpty then
    s!"{x.label}: {what} {x.show s t} に、値の決まっていない変数があります: " ++
      ", ".intercalate (unbound.map fun v => x.show s (.var v))
  else
    let got := match walk s.σ t with
      | .var v => match typeOf? s v with
        | some A => s!"\n    項の型:   {x.show s A}"
        | none => ""
      | _ => ""
    s!"{x.label}: {what} {x.show s t} が型に合いません\n    求める型: {x.show s T}{got}"

/-- 本体のゴールを 1 つ進める。出力は新しい変数で受け取り、その型を覚える。 -/
def goalStep (x : Ctx) (used : List Nat) (sts : List St) (g : Term) :
    Except String (List St × List Nat) := do
  let some q := sigOf x.env g | throw s!"{x.label}: 型のない述語を呼んでいます: {x.show {} g}"
  let qi := (x.env.sigs.findIdx? (·.name == q.name)).getD 0
  if qi > x.self then
    throw s!"{x.label}: 後で型を書いた述語 {q.name} は呼べません（相互再帰はまだありません）"
  let .node _ _ args := g | throw s!"{x.label}: ゴールが述語ではありません"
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
  -- 型を写す。束縛の名前は、先に全部引数に結ぶ
  let sts ← stepV sts (do
      let (qi, qo) ← instSig q
      (qi.zip ins).forM fun (a, t) => bindArg a t
      (qo.zip outs).forM fun (a, t) => bindArg a t
      return qi.map (·.ty) ++ qo.map (·.ty))
    s!"{x.label}: {q.name} の引数が、型の中の名前と合いません"
  let mut res : List St := []
  let mut firstErr : Option String := none
  for (tys, s) in sts do
    let mut cur := [s]
    let mut ok := true
    for (t, T) in ins.zip (tys.take ins.length) do
      match step cur (check x.env false 60 t T) (mismatch x s!"{q.name} の入力" t T) with
      | .ok c => cur := c
      | .error e => ok := false; firstErr := firstErr <|> some e; break
    if ok then
      let tyOut := tys.drop ins.length
      cur := cur.map fun s =>
        let s := { s with Γ := s.Γ ++ (outVars.zip tyOut) }
        { s with flexFrom := s.next }
      res := res ++ cur
  if res.isEmpty then throw (firstErr.getD s!"{x.label}: {q.name} が呼べません")
  return (res, used ++ outVars)

/-- 節が型に合うか。頭の入力の型の付け方が複数あれば、そのすべてで本体と出力を調べる。 -/
def checkClause (env : Env) (ops : Ops) (self : Nat) (c : PClause) : Except String Unit := do
  let x : Ctx := { env, ops, c, self }
  let some p := sigOf env c.head | throw s!"{x.label}: 型のない述語の節です: {x.show {} c.head}"
  let .node _ _ args := c.head | throw s!"{x.label}: 頭が述語ではありません"
  let ins := args.take p.ins.length
  let outs := args.drop p.ins.length
  let st0 : St := { next := c.names.length }
  -- 頭の入力: すべての変数を決めてよい
  let sts ← stepV [st0] (do
      let (pi, po) ← instSig p
      (pi.zip ins).forM fun (a, t) => bindArg a t
      (po.zip outs).forM fun (a, t) => bindArg a t
      return pi.map (·.ty) ++ po.map (·.ty))
    s!"{x.label}: 引数が、型の中の名前と合いません"
  for (tys, s0) in sts do
    let mut heads := [s0]
    for (t, T) in ins.zip tys do
      heads ← step heads (check env true 60 t T)
        (fun s => s!"{x.label}: 入力の形 {x.show s t} が、型 {x.show s T} に合いません")
    heads ← step heads (propagate env) (fun _ => s!"{x.label}: 入力の形の型が矛盾しています")
    heads := heads.map fun s => { s with flexFrom := s.next }
    let used := ins.flatMap Term.vars
    -- 型の付け方のすべてで、本体と出力を調べる
    for h in heads do
      let mut cur := [h]
      let mut used := used
      for g in c.body do
        let (c', u') ← goalStep x used cur g
        cur := c'
        used := u'
      for (t, T) in outs.zip (tys.drop ins.length) do
        cur ← step cur (check env false 60 t T) (mismatch x "出力" t T)

/-! ## 網羅性 -/

partial def matchT (m : List (Nat × Term)) : Term → Term → Option (List (Nat × Term))
  | .var x, t => match m.lookup x with
    | some u => if u.same t then some m else none
    | none => some ((x, t) :: m)
  | .node _ l ps, .node _ l' ts =>
    if l == l' && ps.length == ts.length then
      (ps.zip ts).foldlM (fun m (p, t) => matchT m p t) m
    else none
  | _, _ => none

/-- 節の形が場合より細かい所の、場合の側の変数。 -/
partial def splitVar : Term → Term → Option Nat
  | .var _, _ => none
  | .node .., .var x => some x
  | .node _ l ps, .node _ l' ts =>
    if l == l' && ps.length == ts.length then (ps.zip ts).findSome? fun (p, t) => splitVar p t
    else none

/-- 型の値の、頭の構成子の候補。`none` は分けられない型。 -/
partial def candidates (env : Env) (fuel : Nat) (T : Term) : Option (List (Mixfix.Label × Nat)) :=
  if fuel == 0 then none else
  match shape env T with
  | .union a b => do return (← candidates env (fuel - 1) a) ++ (← candidates env (fuel - 1) b)
  | .inter a _ => candidates env (fuel - 1) a
  | .data d as => candidates env (fuel - 1) (unfold d as)
  | .con l as => some [(l, as.length)]
  | .fam f _ => some <| (env.ctors.filter fun c => symName c.result == some f).map
      fun c => (.sym c.name, c.args.length)
  | .bot => some []
  | .top | .var _ => none

def matchesAll (ps ts : List Term) : Bool :=
  ps.length == ts.length && ((ps.zip ts).foldlM (fun m (p, t) => matchT m p t) []).isSome

partial def coverCase (env : Env) (ops : Ops) (pats : List (List Term)) (fuel : Nat)
    (case : List Term) (s : St) : Except String Unit := do
  let case := case.map (resolve s.σ)
  if pats.any (matchesAll · case) then return
  let blank (t : Term) := t.sub fun _ => .node none (.sym "_") []
  let shown := ", ".intercalate (case.map fun t => Prolog.show' ops (blank t) [])
  let split (x : Nat) : Option (List St) := do
    let T ← typeOf? s x
    let cands ← candidates env 20 (resolve s.σ T)
    return cands.eraseDups.flatMap fun (l, n) =>
      let m : M Unit := do
        let vs ← newVars n
        let t := Term.node none l vs
        M.modify fun s => { s with Γ := s.Γ.filter (·.1 != x) }
        check env true 60 t T
        unify (.var x) t
        propagate env
      (m s).map (·.2)
  match pats.findSome? fun ps => (ps.zip case).findSome? fun (p, t) => splitVar p t with
  | some x =>
    if fuel == 0 then throw s!"入力 {shown} で、場合分けが深すぎます"
    let some sts := split x
      | throw s!"入力 {shown} の中の値は、その型で場合分けできません（型の変数か top）"
    for s' in sts do coverCase env ops pats (fuel - 1) case s'
  | none =>
    -- 節が分けない入力でも、型に値がなければ（どの構成子も索引が合わない）覆えている
    let vars := (case.flatMap Term.vars).eraseDups
    unless vars.any (fun x => (split x).any List.isEmpty) do
      throw s!"入力 {shown} に合う節がありません"

def cover (env : Env) (ops : Ops) (p : Sig) (cs : List PClause) : Except String Unit := do
  let pats := cs.map fun c => match c.head with
    | .node _ _ as => as.take p.ins.length
    | _ => []
  let m : M (List Term) := do
    let (pi, _) ← instSig p
    let ys ← newVars pi.length
    (pi.zip ys).forM fun (a, y) => do bindArg a y; check env true 60 y a.ty
    return ys
  for (ys, s) in m {} do
    coverCase env ops pats 12 ys s

/-! ## 停止性 -/

partial def properSub (a : Term) : Term → Bool
  | .node _ _ cs => cs.any fun c => c.same a || properSub a c
  | .var _ => false

/-- 自分を呼ぶ所で、いつも小さくなる入力の位置。 -/
def decreasing (p : Sig) (cs : List PClause) : Option Nat :=
  let calls := cs.flatMap fun c =>
    let hs := match c.head with | .node _ _ as => as | _ => []
    c.body.filterMap fun g => match g with
      | .node _ (.sym n) as => if n == p.name && as.length == hs.length then some (hs, as) else none
      | _ => none
  (List.range p.ins.length).find? fun i =>
    calls.all fun (hs, as) => match hs[i]?, as[i]? with
      | some h, some a => properSub a h
      | _, _ => false

/-! ## 全体 -/

structure Report where
  errors : List String
  proved : List String

def checkAll (src : Source) : Report := Id.run do
  let env := src.env
  let mut errs : List String := []
  for c in src.clauses do
    if (sigOf env c.head).isNone then
      errs := errs ++ [s!"{c.line} 行の節: 型のない述語の節です: {Prolog.show' src.ops c.head c.names}"]
  let mut proved := []
  for (p, i) in env.sigs.zipIdx do
    let cs := src.clauses.filter fun c => match sigOf env c.head with
      | some q => q.name == p.name
      | none => false
    let mut es : List String := []
    for c in cs do
      if let .error e := checkClause env src.ops i c then es := es ++ [e]
    if let .error e := cover env src.ops p cs then es := es ++ [s!"{p.name}: {e}"]
    let recursive := cs.any fun c => c.body.any fun g => symName g == some p.name
    if recursive && (decreasing p cs).isNone then
      es := es ++ [s!"{p.name}: 自分を呼ぶ所で、小さくなる入力が見つかりません"]
    if es.isEmpty then proved := proved ++ [s!"{p.name} :: {showSig src.ops p}"]
    errs := errs ++ es
  return { errors := errs, proved }

end UDep
