import UDep.Sem

/-!
# 証明書の検査器（核）

検査器（`UDep/Check.lean`）は `partial` で、正しさを Lean で推論できない。そこで、検査器の側
（`UDep/CertGen.lean`）に証明書（網羅の木、本体のゴールごとの型の写し）を作らせ、
ここの小さな検査器が確かめる。ここの関数はすべて停止が分かる再帰で書き、
`true` なら宣言的な規則が成り立つことを `UDepProofs/Kernel.lean` で証明する。
最後の定理 `predB_sound` は「`predB` が `true` なら述語は証明である（`Valid`）」。
-/
namespace UDep.Sem
open Prolog (Term)

/-! ## 置き換えの道具 -/

/-- 変数 `x` だけを `t` にする。 -/
def sing (x : Nat) (t : Term) : Nat → Term := fun v => if v = x then t else .var v

def mapEqs (s : Nat → Term) (eqs : List (Term × Term)) : List (Term × Term) :=
  eqs.map fun e => (e.1.sub s, e.2.sub s)

/-- 規則の変数を新しい変数 `zs` にする。 -/
def renOf (zs : List Nat) : Nat → Term := fun i => (zs.map Term.var).getD i top

def famNode (k : Ktor) (zs ws : List Nat) : Term :=
  .node none (.sym k.name) ((zs.take k.nimpl).map .var ++ ws.map .var)

def mapCtx (s : Nat → Term) (Δ : List (Nat × Term)) : List (Nat × Term) :=
  Δ.map fun e => (e.1, e.2.sub s)

/-- 単一化の写し `s` で文脈を写す。項目の変数が `s` で別の変数に移るなら、移った先の変数の項目も
前に足す（規則の暗黙の引数の型 `V : val` が、`V` と同じになった入力の変数にも付く）。 -/
def mapCtxR (s : Nat → Term) (Δ : List (Nat × Term)) : List (Nat × Term) :=
  Δ.filterMap (fun e => match s e.1 with
    | .var y => if y = e.1 then none else some (y, e.2.sub s)
    | _ => none) ++ mapCtx s Δ

/-- 構成子 `l`（引数 `n` 個）の項が型 `T` に入りうるか（保守的: 分からなければ真）。 -/
def conIn (env : Env) : Nat → Term → Mixfix.Label → Nat → Bool
  | 0, _, _, _ => true
  | f + 1, T, l, n => match shape env T with
    | .union A B => conIn env f A l n || conIn env f B l n
    | .inter A B => conIn env f A l n && conIn env f B l n
    | .data d us => conIn env f (unfold d us) l n
    | .con l' Ts => decide (l' = l) && decide (Ts.length = n)
    | .bot => false
    | _ => true

/-- 単一化 `s` が、閉じた型の文脈の項目の変数を、その型に入らない構成子の項に決めたか
（`eConst` の前提 `N : nat` の `N` が `add[..]` になる）。そうならその枝は空。 -/
def refutedB (env : Env) (fuel : Nat) (s : Nat → Term) (Γ : List (Nat × Term)) : Bool :=
  Γ.any fun e => e.2.ground && (match s e.1 with
    | .node _ l as => !conIn env fuel e.2 l as.length
    | _ => false)

/-- 場合分けで足す文脈。暗黙の引数の型は、型の引数のない規則だけ（型の引数の値は項にないので）。 -/
def famCtx (k : Ktor) (zs ws : List Nat) (Δ : List (Nat × Term)) : List (Nat × Term) :=
  (if k.nall = k.nimpl then (zs.take k.nimpl).zip (k.implTypes.map (·.sub (renOf zs))) else []) ++
    ws.zip (k.args.map (·.sub (renOf zs))) ++ Δ

def famEq (k : Ktor) (zs : List Nat) (A : Term) : List (Term × Term) := [(k.result.sub (renOf zs), A)]

/-- 述語の、述語の型の引数（名前と型）。 -/
def sigPars (p : Sig) : List (Nat × PredTy) :=
  p.ins.filterMap fun a => match a.binder, predTy? a.ty with
    | some b, some pt => some (b, pt)
    | _, _ => none

/-- 述語の型の引数を、`call` の述語の型として読んだもの。 -/
def parSigs (p : Sig) : List Sig := (sigPars p).map fun e => predSig e.1 e.2

/-- 述語の型の入力と暗黙の引数の文脈（網羅の木の根）。 -/
def inCtx (p : Sig) : List (Nat × Term) :=
  p.ins.filterMap (fun a => a.binder.map (·, semTy a)) ++ p.impl.zip p.implTypes

/-- 規則 `k` の変数を、パターンの暗黙の引数に写す。 -/
def implσ (k : Ktor) (ps : List Term) : Nat → Term :=
  fun i => if i < k.nimpl then ps.getD i top else top

/-- 組の列から写しを作る。ない変数は `top`。 -/
def ofListTop (l : List (Nat × Term)) : Nat → Term := fun v => (l.lookup v).getD top

/-- 組の列から写しを作る。ない変数はそのまま。 -/
def ofListVar (l : List (Nat × Term)) : Nat → Term := fun v => (l.lookup v).getD (.var v)

def detB (D : List Nat) (t : Term) : Bool := t.vars.all D.contains

def wfcB (D : List Nat) (Γ : List (Nat × Term)) : Bool := Γ.all fun e => D.contains e.1 && detB D e.2

def bindsAll (ρ : Nat → Term) (as : List Arg) (ts : List Term) : Bool :=
  (as.zip ts).all fun p => match p.1.binder with
    | some b => (ρ b).same p.2
    | none => true

def nonOut (outs : List Arg) (v : Nat) : Bool := outs.all fun a => a.binder != some v

/-! ## 部分型と項の型 -/

def subB (env : Env) : Nat → List (Term × Term) → Term → Term → Bool
  | 0, _, _, _ => false
  | fuel + 1, H, A, B =>
    A.same B || H.any (fun p => p.1.same A && p.2.same B) ||
    (match shape env A with
      | .bot => true
      | .union a1 a2 => subB env fuel H a1 B && subB env fuel H a2 B
      | .inter a1 a2 => subB env fuel H a1 B || subB env fuel H a2 B
      | .data d us => subB env fuel ((A, B) :: H) (unfold d us) B
      | _ => false) ||
    (match shape env B with
      | .top => true
      | .union b1 b2 => subB env fuel H A b1 || subB env fuel H A b2
      | .inter b1 b2 => subB env fuel H A b1 && subB env fuel H A b2
      | .data d us => (match shape env A with
        | .con _ _ => subB env fuel H A (unfold d us)
        | _ => false)
      | _ => false) ||
    (match shape env A, shape env B with
      | .con l as, .con l' bs => decide (l = l') && decide (as.length = bs.length) &&
          (as.zip bs).all fun p => subB env fuel H p.1 p.2
      | _, _ => false)

def hasB (env : Env) : Nat → List (Nat × Term) → Term → Term → Bool
  | 0, _, _, _ => false
  | fuel + 1, Δ, t, T =>
    (match t with
      | .var x => Δ.any fun e => e.1 == x && subB env fuel [] e.2 T
      | _ => false) ||
    (match shape env T with
      | .union a b => hasB env fuel Δ t a || hasB env fuel Δ t b
      | .inter a b => hasB env fuel Δ t a && hasB env fuel Δ t b
      | .top => true
      | .data d us => hasB env fuel Δ t (unfold d us)
      | .con l Ts => (match t with
        | .node _ l' ts => decide (l' = l) && decide (ts.length = Ts.length) &&
            (ts.zip Ts).all fun p => hasB env fuel Δ p.1 p.2
        | _ => false)
      | .fam f _ => (match t with
        | .node _ (.sym c) args => (match env.ktor? c with
          | some k =>
            let σ := implσ k args
            decide (symName k.result = some f) && decide (args.length = k.nimpl + k.args.length) &&
            decide (k.implTypes.length = k.nimpl) && (k.result.sub σ).same T &&
            ((args.drop k.nimpl).zip (k.args.map (·.sub σ))).all (fun p => hasB env fuel Δ p.1 p.2) &&
            ((args.take k.nimpl).zip (k.implTypes.map (·.sub σ))).all (fun p => hasB env fuel Δ p.1 p.2)
          | none => false)
        | _ => false)
      | _ => false)

/-! ## 単一化 -/

inductive URes where
  | ok (s : Nat → Term)
  | clash
  | fail

def unifyB : Nat → List (Term × Term) → URes
  | 0, _ => .fail
  | _ + 1, [] => .ok .var
  | fuel + 1, (a, b) :: eqs =>
    if a.same b then unifyB fuel eqs else
    match a, b with
    | .var x, t => match unifyB fuel (mapEqs (sing x t) eqs) with
      | .ok s => .ok fun v => (sing x t v).sub s
      | r => r
    | t, .var x => match unifyB fuel (mapEqs (sing x t) eqs) with
      | .ok s => .ok fun v => (sing x t v).sub s
      | r => r
    | .node _ l as, .node _ l' bs =>
      if l = l' ∧ as.length = bs.length then unifyB fuel (as.zip bs ++ eqs) else .clash

/-! ## 網羅の木 -/

/-- 網羅の木の証明書。`i` は文脈の何番目の変数で分けるか。 -/
inductive CovCert where
  | leaf (case : Nat) (s : List (Nat × Term))
  | union (i : Nat) (c1 c2 : CovCert)
  | inter (i : Nat) (c : CovCert)
  | data (i : Nat) (c : CovCert)
  | bot (i : Nat)
  | con (i : Nat) (ys : List Nat) (c : CovCert)
  /-- 規則ごとの枝（`branch`）の列。 -/
  | fam (i : Nat) (brs : List CovCert)
  | branch (name : String) (zs ws : List Nat) (c : CovCert)
  deriving Inhabited

def CovCert.name? : CovCert → Option String
  | .branch n .. => some n
  | _ => none

structure KParam where
  /-- 項の型と部分型の深さ。 -/
  fuel : Nat := 60
  /-- 単一化の手数。 -/
  ufuel : Nat := 200

def covB (env : Env) (hs : List (List Term × List (Nat × Term))) (K : KParam) :
    CovCert → List Nat → List Term → List (Nat × Term) → Bool
  | .leaf ci sl, _, qs, Δ => match hs[ci]? with
    | some (h, Γ0) =>
      let s := ofListVar sl
      Term.same.sameList (h.map (·.sub s)) qs && Γ0.all fun e => hasB env K.fuel Δ (s e.1) (e.2.sub s)
    | none => false
  | .union i c1 c2, D, qs, Δ => match Δ[i]? with
    | some (x, A) => match shape env A with
      | .union A1 A2 => covB env hs K c1 D qs ((x, A1) :: Δ) && covB env hs K c2 D qs ((x, A2) :: Δ)
      | _ => false
    | none => false
  | .inter i c, D, qs, Δ => match Δ[i]? with
    | some (x, A) => match shape env A with
      | .inter A1 A2 => covB env hs K c D qs ((x, A1) :: (x, A2) :: Δ)
      | _ => false
    | none => false
  | .data i c, D, qs, Δ => match Δ[i]? with
    | some (x, A) => match shape env A with
      | .data d us => covB env hs K c D qs ((x, unfold d us) :: Δ)
      | _ => false
    | none => false
  | .bot i, _, _, Δ => match Δ[i]? with
    | some (_, A) => match shape env A with
      | .bot => true
      | _ => false
    | none => false
  | .con i ys c, D, qs, Δ => match Δ[i]? with
    | some (x, A) => match shape env A with
      | .con l Ts => decide (ys.length = Ts.length) && decide ys.Nodup && ys.all (!D.contains ·) &&
          covB env hs K c (ys ++ D) (qs.map (·.sub (sing x (.node none l (ys.map .var)))))
            (ys.zip Ts ++ mapCtx (sing x (.node none l (ys.map .var))) Δ)
      | _ => false
    | none => false
  | .fam i brs, D, qs, Δ => match Δ[i]? with
    | some (x, A) => match shape env A with
      | .fam f _ =>
        (env.ktors.all fun k => symName k.result != some f || brs.any (·.name? == some k.name)) &&
        covBrs f x A brs D qs Δ
      | _ => false
    | none => false
  | .branch .., _, _, _ => false
where
  covBrs (f : String) (x : Nat) (A : Term) :
      List CovCert → List Nat → List Term → List (Nat × Term) → Bool
    | [], _, _, _ => true
    | .branch n zs ws c :: rest, D, qs, Δ =>
      (match env.ktor? n with
        | some k =>
          decide (symName k.result = some f) && decide (zs.length = k.nall) &&
          decide (ws.length = k.args.length) && decide (zs ++ ws).Nodup &&
          (zs ++ ws).all (!D.contains ·) &&
          (match unifyB K.ufuel (famEq k zs A) with
            | .clash => true
            | .ok s => refutedB env K.fuel s (famCtx k zs ws Δ) || covB env hs K c (zs ++ ws ++ D)
                ((qs.map (·.sub (sing x (famNode k zs ws)))).map (·.sub s))
                (mapCtxR s (famCtx k zs ws Δ))
            | .fail => false)
        | none => false) &&
      covBrs f x A rest D qs Δ
    | _ :: _, _, _, _ => false

/-! ## 節 -/

/-- 述語を渡す所の証明書: 渡す述語の型の写しと、先に渡した述語の分（その入力の名前ごと）。 -/
inductive PassW where
  | mk (τ : List (Nat × Term)) (sub : List (Nat × PassW))

instance : Inhabited PassW := ⟨.mk [] []⟩

def PassW.τ : PassW → List (Nat × Term)
  | .mk t _ => t

def PassW.sub : PassW → List (Nat × PassW)
  | .mk _ s => s

/-- 本体のゴール 1 つの証明書: 呼ぶ述語（`sigs` の何番目か）、その型の変数の写し、出力の変数。 -/
structure GoalCert where
  callee : Nat
  ρ : List (Nat × Term)
  outs : List Nat
  /-- 名前で述語を渡す所の、渡す述語の型の写し（渡す先の入力の名前ごと）。 -/
  pass : List (Nat × PassW) := []
  deriving Inhabited

def bodyB (env : Env) (sigs : List Sig)
    (callOk : Nat → List Term → (Nat → Term) → List (Nat × PassW) → List (Nat × Term) → Bool)
    (K : KParam) :
    List Nat → List (Nat × Term) → List Term → List GoalCert → Option (List Nat × List (Nat × Term))
  | D, Γ, [], [] => some (D, Γ)
  | D, Γ, g :: gs, gc :: gcs => match sigs[gc.callee]?, g with
    | some q, .node _ _ args =>
      let ρ := ofListTop gc.ρ
      let ins := (args.drop q.impl.length).take q.ins.length
      let outs := gc.outs
      if callOk gc.callee ins ρ gc.pass Γ &&
          g.same (.node none (.sym q.name) (q.impl.map ρ ++ ins ++ outs.map .var)) &&
          decide (ins.length = q.ins.length) && decide (outs.length = q.outs.length) &&
          bindsAll ρ q.ins ins && bindsAll ρ q.outs (outs.map .var) &&
          (q.ins.zip ins).all (fun p => hasB env K.fuel Γ p.2 ((semTy p.1).sub ρ)) &&
          (q.impl.zip q.implTypes).all (fun p => hasB env K.fuel Γ (ρ p.1) (p.2.sub ρ)) &&
          ins.all (detB D) && q.impl.all (fun v => detB D (ρ v)) &&
          gc.ρ.all (fun e => !nonOut q.outs e.1 || detB D e.2) &&
          decide outs.Nodup && outs.all (!D.contains ·)
      then bodyB env sigs callOk K (outs ++ D) (Γ ++ outs.zip (q.outs.map (·.ty.sub ρ))) gs gcs
      else none
    | _, _ => none
  | _, _, _, _ => none

/-- 節（頭の型の付け方 1 つ）の証明書。 -/
structure CaseCert where
  /-- プログラムの何番目の節か。 -/
  ci : Nat
  D0 : List Nat
  ρ : List (Nat × Term)
  Γ0 : List (Nat × Term)
  goals : List GoalCert
  deriving Inhabited

def headIns (p : Sig) (c : Prolog.Clause) : List Term := match c.head with
  | .node _ _ args => (args.drop p.impl.length).take p.ins.length
  | _ => []

def headOuts (p : Sig) (c : Prolog.Clause) : List Term := match c.head with
  | .node _ _ args => args.drop (p.impl.length + p.ins.length)
  | _ => []

/-- 呼んでよい: 前の群の述語（`done`）か、同じ群（`grp`、述語の番号と測る位置と順位）の述語で、
その位置 `jq` の引数が、頭の入力の `j` 番目の真部分項の時か、同じ項で呼ぶ述語の順位 `rq` が自分の順位 `r` より
小さい時（大きさと順位の辞書式。順位は群の述語の数より小さい）。`n` 番から後ろは述語の型の引数（`pars`）で、
名前と、型の局所でない変数の写しが、頭の写し `ρh` と同じ時。 -/
def callOkB (done : List Nat) (grp : List (Nat × Nat × Nat)) (j r : Nat) (hIns : List Term) (ρh : Nat → Term)
    (n : Nat) (pars : List (Nat × PredTy)) (qi : Nat) (ins : List Term) (ρ : Nat → Term) : Bool :=
  (decide (qi < n) && (done.contains qi || match grp.lookup qi with
    | some (jq, rq) => decide (rq < grp.length) && (match ins[jq]?, hIns[j]? with
      | some a, some h => properSub a h || (a.same h && decide (rq < r))
      | _, _ => false)
    | none => false)) ||
  (decide (n ≤ qi) && match pars[qi - n]? with
    | some (b, pt) => (b :: predOuter pt).all fun v => (ρ v).same (ρh v)
    | none => false)

/-- 述語の型 `f` に出てくる型の変数。 -/
def tyVarsB (f : Sig) : List Nat := (f.ins ++ f.outs).flatMap (·.ty.vars)

/-- 述語 `f` の型を写し `τ` で `s` に重ねられる（`Sem.Simulates`）。 -/
def bindOkB (f : Sig) (τ : Nat → Term) (fa sa : Arg) : Bool := match fa.binder with
  | some v => !(tyVarsB f).contains v || (match sa.binder with
    | some x => (τ v).same (.var x)
    | none => false)
  | none => true

/-- 一階の述語の型。 -/
def foB (pt : PredTy) : Bool := pt.ins.all fun a => (predTy? a.2).isNone

/-- 一階で、局所の変数も名前も持たない述語の型 `pf`、`ps` が、写すと同じ型（`Sem.PredMatch`）。 -/
def predMatchB (pf ps : PredTy) (τ κ : Nat → Term) : Bool :=
  foB pf && foB ps && pf.locals.isEmpty && ps.locals.isEmpty &&
  (pf.ins ++ pf.outs).all (·.1.isNone) && (ps.ins ++ ps.outs).all (·.1.isNone) &&
  decide (pf.ins.length = ps.ins.length) && decide (pf.outs.length = ps.outs.length) &&
  (pf.ins.zip ps.ins).all (fun (c, d) => (c.2.sub τ).same (d.2.sub κ)) &&
  (pf.outs.zip ps.outs).all (fun (c, d) => (c.2.sub τ).same (d.2.sub κ))

/-- `f` の入力 `fa` を、`s` の入力 `sa` に重ねる: 値の型なら部分型（入力は広げてよい）、述語の型なら
同じ一階の型（`sa` は名前を持ち、その名前は型に出てこない）。 -/
def inOkB (env : Env) (fuel : Nat) (τ κ : Nat → Term) (fa sa : Arg) : Bool :=
  match predTy? fa.ty, predTy? sa.ty with
  | none, none => subB env fuel [] (sa.ty.sub κ) (fa.ty.sub τ)
  | some pf, some ps => (match sa.binder with
      | some u => !(predOuter ps).contains u
      | none => false) && predMatchB pf ps τ κ
  | _, _ => false

def simB (env : Env) (fuel : Nat) (f s : Sig) (τ : Nat → Term) (κl : List (Nat × Term)) (k : Nat) : Bool :=
  let bindOk := bindOkB f τ
  let κ := ofListVar κl
  decide (f.ins.length = k + s.ins.length) && decide (f.outs.length = s.outs.length) &&
  (f.ins.take k).all (fun a => (match predTy? a.ty with
    | some pt => (predOuter pt).all fun v => !(f.ins.map (·.binder)).contains (some v)
    | none => true) && match a.binder with
    | some v => !(tyVarsB f).contains v
    | none => true) &&
  ((f.ins.drop k).zip s.ins).all (fun (fa, sa) => inOkB env fuel τ κ fa sa && bindOk fa sa) &&
  (f.outs.zip s.outs).all (fun (fa, sa) => subB env fuel [] (fa.ty.sub τ) (sa.ty.sub κ) && bindOk fa sa) &&
  κl.all (fun e => (s.outs.all fun a => a.binder != some e.1) &&
    e.2.vars.all fun u => s.outs.all fun a => a.binder != some u) &&
  decide ((f.ins.map (·.binder)).filterMap id).Nodup && decide ((s.outs.map (·.binder)).filterMap id).Nodup &&
  (tyVarsB f).all fun v => !(f.outs.all fun a => a.binder != some v) ||
    (τ v).vars.all fun x => s.outs.all fun a => a.binder != some x

/-- 規則の暗黙の引数の文脈。 -/
def implCtx (k : Ktor) : List (Nat × Term) := (List.range k.nimpl).zip k.implTypes

/-- 族 `fm` の `j` 番目の索引は、どの規則の結論でも型 `A` に入る（規則に型の引数はない）。 -/
def idxTypedB (env : Env) (fuel : Nat) (fm : String) (j : Nat) (A : Term) : Bool :=
  (env.datas.find? (·.name == fm)).isNone && env.fams.any (·.name == fm) &&
  env.ktors.all fun kt => symName kt.result != some fm || (kt.nall == kt.nimpl && match kt.result with
    | .node _ (.sym fm') rs => fm' == fm && match rs[j]? with
      | some r => hasB env fuel (implCtx kt) r A
      | none => false
    | _ => false)

/-- 述語 `f` の暗黙の引数は、閉じた型を持ち、入力の判断の型の索引にそのまま出てくる。 -/
def implTypedB (env : Env) (fuel : Nat) (f : Sig) : Bool :=
  (f.impl.zip f.implTypes).all fun (v, A) => A.ground && f.ins.any fun a => (predTy? a.ty).isNone && match a.ty with
    | .node _ (.sym fm) us => (List.range us.length).any fun j =>
      (match us[j]? with | some (.var w) => w == v | _ => false) && idxTypedB env fuel fm j A
    | _ => false

/-- 中継ぎの節 `f[xs] :- f[is, xs]` がプログラムにある。 -/
def wrapperB (P : Prolog.Program) (f : Sig) : Bool :=
  let n := f.ins.length + f.outs.length
  P.any fun c => match c.body with
    | [g] => c.head.same (.node none (.sym f.name) ((List.range n).map .var)) &&
      g.same (.node none (.sym f.name) ((List.range f.impl.length).map (fun i => .var (n + i)) ++
        (List.range n).map .var))
    | _ => false

/-- 拡張の変数の始まり。呼ぶ所の変数 `x` を、拡張の変数 `extBase + x` で表す。 -/
def extBase : Nat := 3000000

/-- 拡張の変数の値（呼ぶ所の変数）。 -/
def extη (u : Nat) : Term := .var (u - extBase)

/-- 述語の型の外の変数を、呼ぶ所で決まった項に決める（呼ぶ所の変数は拡張の変数に変える）。 -/
def kapList (pt : PredTy) (ρ : Nat → Term) : List (Nat × Term) :=
  (predOuter pt).map fun v => (v, (ρ v).sub fun x => .var (extBase + x))

/-- 拡張の変数は述語の型に出てこず、`κ` の項を写すと `ρ` に戻る（`Sem.KapOK`）。 -/
def kapOkB (b : Nat) (pt : PredTy) (κl : List (Nat × Term)) (ρ : Nat → Term) : Bool :=
  κl.all fun e => (predOuter pt).contains e.1 &&
    e.2.vars.all (fun u => (predOuter pt).contains u || !(predVars b pt).contains u) &&
    (e.2.sub (extS pt ρ extη)).same (ρ e.1)

/-- 頭で受け取った述語（`pars` のどれか）を、述語の型 `(b, pt)` の入力に渡す（`Sem.PassG` の 3 つ目）。 -/
def passParB (env : Env) (fuel : Nat) (pars : List (Nat × PredTy)) (ρh ρ : Nat → Term) (b : Nat) (pt : PredTy) (t : Term)
    (τ : Nat → Term) : Bool :=
  pars.any fun (b', pt') =>
    let bs := (predSig b' pt').ins.map (·.binder)
    t.same (ρh b') && simB env fuel (predSig b' pt') (predSig b pt) τ (kapList pt ρ) 0 && kapOkB b pt (kapList pt ρ) ρ &&
    (τ b').same (.var b) && !bs.contains (some b') &&
    (predOuter pt').all fun v => !bs.contains (some v) &&
      (τ v).vars.all (fun u => (predOuter pt).contains u || !(predVars b pt).contains u) &&
      ((τ v).sub (extS pt ρ extη)).same (ρh v)

/-- 述語の型 `(b, pt)` の値として項 `t` を渡す（`Sem.PassA`）: 前に確かめた述語の名前（先に渡す入力は、
値なら文脈 `Γ` で型を確かめ、述語ならまた同じように確かめる）か、頭で受け取った述語。写しは `w` にある。 -/
def passArgB (env : Env) (P : Prolog.Program) (K : KParam) (others : List Sig) (pars : List (Nat × PredTy))
    (ρh : Nat → Term) (Γ : List (Nat × Term)) : Nat → Term → Nat → PredTy → (Nat → Term) → PassW → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, t, b, pt, ρ, w =>
    let τ := ofListTop w.τ
    (match t with
      | .node _ (.sym nm) cs => match others.find? (·.name == nm) with
        | some f => simB env K.fuel f (predSig b pt) τ (kapList pt ρ) cs.length && kapOkB b pt (kapList pt ρ) ρ &&
          implTypedB env K.fuel f && (f.impl.isEmpty || wrapperB P f) &&
          (cs.zip f.ins).all (fun (c, a) => match predTy? a.ty, a.binder with
            | none, _ =>
              a.ty.vars.all (fun v => (τ v).vars.all fun u =>
                (predOuter pt).contains u || !(predVars b pt).contains u) &&
              hasB env K.fuel Γ c ((a.ty.sub τ).sub (extS pt ρ extη))
            | some ptj, some bj =>
              (predOuter ptj).all (fun v => (τ v).vars.all fun u =>
                (predOuter pt).contains u || !(predVars b pt).contains u) &&
              passArgB env P K others pars ρh Γ n c bj ptj (fun v => (τ v).sub (extS pt ρ extη))
                ((w.sub.lookup bj).getD default)
            | some _, none => true)
        | none => false
      | _ => false) ||
    passParB env K.fuel pars ρh ρ b pt t τ

/-- 呼ぶ述語 `qs[qi]` の、述語の型の入力に渡すもの: 自分（`self`）を呼ぶ時に、頭で受け取った述語を
そのまま渡す（型の局所でない変数は、頭と同じ）か、`passArgB`。 -/
def passB (env : Env) (P : Prolog.Program) (K : KParam) (qs : List Sig) (others : List Sig)
    (pars : List (Nat × PredTy)) (self : Nat) (ρh : Nat → Term)
    (qi : Nat) (ins : List Term) (ρ : Nat → Term) (w : List (Nat × PassW))
    (Γ : List (Nat × Term)) : Bool :=
  match qs[qi]? with
  | some q => (q.ins.zip ins).all fun (a, t) => match predTy? a.ty, a.binder with
    | some pt, some b =>
      (qi == self && t.same (ρh b) && (predOuter pt).all fun v => (ρ v).same (ρh v)) ||
      passArgB env P K others pars ρh Γ K.fuel t b pt ρ ((w.lookup b).getD default)
    | _, _ => true
  | none => false

def caseB (env : Env) (P : Prolog.Program) (sigs : List Sig) (done : List Nat) (grp : List (Nat × Nat × Nat))
    (self j r : Nat) (V : List Nat)
    (K : KParam) (cc : CaseCert) : Bool :=
  match P[cc.ci]?, sigs[self]? with
  | some c, some p =>
    let ρ := ofListTop cc.ρ
    let ins := headIns p c
    let outs := headOuts p c
    c.head.same (.node none (.sym p.name) (p.impl.map ρ ++ ins ++ outs)) &&
    decide (ins.length = p.ins.length) && decide (outs.length = p.outs.length) &&
    bindsAll ρ p.ins ins && bindsAll ρ p.outs outs &&
    ins.all (detB cc.D0) && V.all (fun v => detB cc.D0 (ρ v)) && wfcB cc.D0 cc.Γ0 &&
    (match bodyB env (sigs ++ parSigs p)
        (fun qi ins' ρ' w Γ => callOkB done grp j r ins ρ sigs.length (sigPars p) qi ins' ρ' &&
          passB env P K (sigs ++ parSigs p) (done.filterMap (sigs[·]?)) (sigPars p) self ρ qi ins' ρ' w Γ)
        K cc.D0 cc.Γ0 c.body cc.goals with
      | some (_, Γ') => (outs.zip p.outs).all fun q => hasB env K.fuel Γ' q.1 (q.2.ty.sub ρ)
      | none => false)
  | _, _ => false

/-! ## 述語 -/

structure PredCert where
  /-- 述語の型の変数（出力の名前でないもの）。 -/
  V : List Nat
  /-- 停止性の測り方（入力の何番目の大きさ）。 -/
  j : Nat
  /-- 群の中の順位（同じ大きさで呼べるのは、順位の小さい述語だけ）。 -/
  r : Nat := 0
  cases : List CaseCert
  cov : CovCert
  deriving Inhabited

def predB (env : Env) (P : Prolog.Program) (sigs : List Sig) (done : List Nat) (grp : List (Nat × Nat × Nat))
    (self : Nat) (K : KParam)
    (pc : PredCert) : Bool :=
  match sigs[self]? with
  | some p =>
    let V := pc.V
    V.all (nonOut p.outs) && p.impl.all V.contains &&
    p.outs.all (fun a => a.ty.vars.all fun v => V.contains v || !nonOut p.outs v) &&
    p.ins.all (fun a => a.ty.vars.all V.contains) &&
    p.ins.all (fun a => match a.binder with | some b => V.contains b | none => false) &&
    p.implTypes.all (fun a => a.vars.all V.contains) &&
    (sigPars p).all (fun e => V.contains e.1 && (predOuter e.2).all V.contains) &&
    pc.cases.all (caseB env P sigs done grp self pc.j pc.r V K) &&
    covB env (pc.cases.map fun cc => (V.map (ofListTop cc.ρ), cc.Γ0)) K pc.cov V (V.map .var) (inCtx p)
  | none => false

/-! ## プログラム全体

証明書は群の列。群は（述語の番号、証明書）の列で、測る位置は証明書の `j`。
群は前から順に確かめ、前の群の述語は自由に呼べる。すべての述語がどれかの群に入っていること。 -/

abbrev GroupCert := List (Nat × PredCert)

def GroupCert.grp (g : GroupCert) : List (Nat × Nat × Nat) := g.map fun (i, pc) => (i, pc.j, pc.r)

def progB (env : Env) (P : Prolog.Program) (K : KParam) (gs : List GroupCert) : Bool :=
  wfB env && go [] gs &&
    (List.range env.sigs.length).all fun i => gs.any fun g => g.any (·.1 == i)
where
  go (done : List Nat) : List GroupCert → Bool
    | [] => true
    | g :: rest => g.all (fun (i, pc) => predB env P env.sigs done g.grp i K pc) &&
        go (done ++ g.map (·.1)) rest

end UDep.Sem
