import UDep.Kernel

/-!
# 証明書を作る（検査器の側。信じなくてよい）

補った節（`checkAll` の `program`）から、述語ごとに証明書 `PredCert` を作る。
作った証明書は核（`UDep/Kernel.lean` の `predB`）が確かめるので、ここは探索で構わない。
-/
namespace UDep.Sem
open Prolog (Term)

partial def dbgT : Term → String
  | .var x => s!"_{x}"
  | .node _ (.sym c) [] => c
  | .node _ (.sym c) as => c ++ "[" ++ ", ".intercalate (as.map dbgT) ++ "]"
  | .node _ _ as => "?[" ++ ", ".intercalate (as.map dbgT) ++ "]"

/-- 理由の表示: 変数は `_`。 -/
partial def showPat : Term → String
  | .var _ => "_"
  | .node _ (.sym c) [] => c
  | .node _ (.sym c) as => c ++ "[" ++ ", ".intercalate (as.map showPat) ++ "]"
  | .node _ _ as => "?[" ++ ", ".intercalate (as.map showPat) ++ "]"

def dbgL (l : List (Nat × Term)) : String := ", ".intercalate (l.map fun (v, t) => s!"{v}:{dbgT t}")

/-- パターン `p` を型 `T` で付けた文脈の候補（付け方のすべて）。 -/
partial def patAll (env : Env) (fuel : Nat) (p T : Term) : List (List (Nat × Term)) :=
  if fuel == 0 then [] else
  let prod (xss yss : List (List (Nat × Term))) := xss.flatMap fun xs => yss.map (xs ++ ·)
  let all2 (ps Ts : List Term) : List (List (Nat × Term)) :=
    (ps.zip Ts).foldl (fun acc (p, T) => prod acc (patAll env (fuel - 1) p T)) [[]]
  match p with
  | .var x => [[(x, T)]]
  | .node _ l ps =>
    match shape env T with
    | .union a b => patAll env (fuel - 1) p a ++ patAll env (fuel - 1) p b
    | .inter a b => prod (patAll env (fuel - 1) p a) (patAll env (fuel - 1) p b)
    | .top | .var _ => [[]]
    | .bot => []
    | .data d us => patAll env (fuel - 1) p (unfold d us)
    | .con l' Ts => if l == l' && ps.length == Ts.length then all2 ps Ts else []
    | .fam _ _ => match l with
      | .sym c => match env.ktor? c with
        | some k =>
          let σ := implσ k ps
          if (k.result.sub σ).same T then
            let e := all2 (ps.drop k.nimpl) (k.args.map (·.sub σ))
            if k.nall == k.nimpl then prod e (all2 (ps.take k.nimpl) (k.implTypes.map (·.sub σ))) else e
          else [[]]
        | none => []
      | _ => []

/-- 一方向の単一化（パターンの変数だけを決める）。 -/
partial def matchT (m : List (Nat × Term)) : Term → Term → Option (List (Nat × Term))
  | .var x, t => match m.lookup x with
    | some u => if u.same t then some m else none
    | none => some (m ++ [(x, t)])
  | .node _ l ps, .node _ l' ts =>
    if l == l' && ps.length == ts.length then
      (ps.zip ts).foldlM (fun m (p, t) => matchT m p t) m
    else none
  | _, _ => none

/-- 述語の型の変数 `v` は、型の変数か（暗黙の引数でも名前でもない）。 -/
def isTyVar (p : Sig) (v : Nat) : Bool :=
  !p.impl.contains v && !(p.ins ++ p.outs).any (·.binder == some v)

/-- ゴールの述語の型の写し。型の変数は、入力の型を文脈の型と照合して決める。 -/
def goalRhoG (q : Sig) (tvs : List Nat) (pre : List (Nat × Term)) (args : List Term) (outs : List Nat)
    (Γ : List (Nat × Term)) : List (Nat × Term) := Id.run do
  let isTv (v : Nat) := isTyVar q v && tvs.contains v
  let n := q.impl.length
  let ins := (args.drop n).take q.ins.length
  let mut ρ : List (Nat × Term) := pre
  for (v, t) in q.impl.zip args do ρ := ρ ++ [(v, t)]
  for (a, t) in q.ins.zip ins do
    if let some b := a.binder then ρ := ρ ++ [(b, t)]
  for (a, y) in q.outs.zip outs do
    if let some b := a.binder then ρ := ρ ++ [(b, .var y)]
  -- 型の変数: 入力の型と、文脈での入力の型を照合する
  -- 型の変数でない所は照合しない（大きな番号の変数にして、後で捨てる）
  let wild := 1000000
  let mut tm : List (Nat × Term) := []
  for (ty, t) in (q.ins.map (·.ty)).zip ins ++ q.implTypes.zip (args.take n) do
    if let .var y := t then
      for (y', B) in Γ do
        if y' == y then
          let pat := ty.sub fun v => if isTv v then .var v else .var (wild + v)
          if let some m := matchT tm pat B then tm := m
  for v in tvs.filter isTv do
    ρ := ρ ++ [(v, (tm.lookup v).getD top)]
  return ρ

def goalRho (q : Sig) (args : List Term) (outs : List Nat) (Γ : List (Nat × Term)) :
    List (Nat × Term) := goalRhoG q (List.range q.nvars) [] args outs Γ

/-- 述語 `f` を述語の型 `s` に重ねる写し（`simB` で確かめる）。 -/
def simTau (f s : Sig) (κ : Nat → Term) (k : Nat) : List (Nat × Term) := Id.run do
  let mut m : List (Nat × Term) := []
  let fins := f.ins.drop k
  for (fa, sa) in fins.zip s.ins ++ f.outs.zip s.outs do
    if let (some v, some x) := (fa.binder, sa.binder) then m := m ++ [(v, .var x)]
  for (fa, sa) in fins.zip s.ins ++ f.outs.zip s.outs do
    if let some m' := matchT m fa.ty (sa.ty.sub κ) then m := m'
  return m

/-- 述語の型 `pt` の外の変数を、渡す述語 `f` の型から決める（閉じた値になるものだけ）。 -/
def outerFrom (f : Sig) (pt : PredTy) (k : Nat) : List (Nat × Term) := Id.run do
  let outer := predOuter pt
  let wild := 1000000
  let pat (t : Term) := t.sub fun v => if outer.contains v then .var v else .var (wild + v)
  let mut m : List (Nat × Term) := []
  for (ft, (_, st)) in ((f.ins.drop k).map (·.ty)).zip pt.ins ++ (f.outs.map (·.ty)).zip pt.outs do
    if let some m' := matchT m (pat st) ft then m := m'
  return m.filter fun (v, t) => outer.contains v && t.ground

/-- 決まらない型の変数に使う、大きな番号。 -/
def wild : Nat := 1000000

/-- 述語の型の値として渡す項 `t` の、入力（先に渡した分の後）と出力の型。前に確かめた述語の名前なら、
その型の変数を、先に渡した述語の型から決める（決まらないものは `wild` 以上の変数）。頭で受け取った
述語なら、その型を頭の写し `r` で写したもの。 -/
partial def passTy (others : List Sig) (pars : List (Nat × PredTy)) (r : Nat → Term) (Γ : List (Nat × Term))
    (t : Term) :
    Option (List Term × List Term) :=
  let named := match t with
    | .node _ (.sym nm) cs => (others.find? (fun (g : Sig) => g.name == nm)).map (·, cs)
    | _ => none
  match named with
  | some (f, cs) =>
    let m := (List.range cs.length).foldl (fun (m : List (Nat × Term)) (j : Nat) => match f.ins[j]?, cs[j]? with
      | some (a : Arg), some c => match predTy? a.ty, passTy others pars r Γ c with
        | some ptj, some (is, os) =>
          ((ptj.ins.map (fun (x : Option Term × Term) => x.2)).zip is ++
            (ptj.outs.map (fun (x : Option Term × Term) => x.2)).zip os).foldl
            (fun m (p, u) => (matchT m p u).getD m) m
        -- 先に渡した値が文脈の変数なら、その型から決める
        | none, _ => match c with
          | .var x => match Γ.lookup x with
            | some T => (matchT m a.ty T).getD m
            | none => m
          | _ => m
        | _, _ => m
      | _, _ => m) []
    let σ (v : Nat) : Term := (m.lookup v).getD (.var (wild + v))
    some ((f.ins.drop cs.length).map (fun (a : Arg) => a.ty.sub σ), f.outs.map (fun (a : Arg) => a.ty.sub σ))
  | none => match pars.find? (fun (e : Nat × PredTy) => (r e.1).same t) with
    | some (_, pt') => some (pt'.ins.map (fun (x : Option Term × Term) => x.2.sub r),
        pt'.outs.map (fun (x : Option Term × Term) => x.2.sub r))
    | none => none

/-- 述語の型 `(b, pt)` の値として項 `t` を渡す所の証明書（核の `passArgB` が確かめる）。 -/
partial def passWit (others : List Sig) (pars : List (Nat × PredTy)) (r : Nat → Term) (t : Term) (b : Nat)
    (pt : PredTy) (ρ : Nat → Term) : Option PassW :=
  let κ := ofListVar (kapList pt ρ)
  let named := match t with
    | .node _ (.sym nm) cs => (others.find? (fun (g : Sig) => g.name == nm)).map (·, cs)
    | _ => none
  match named with
  | some (f, cs) =>
    let τl := simTau f (predSig b pt) κ cs.length
    let τ := ofListTop τl
    let subs := (List.range cs.length).filterMap fun j => match f.ins[j]?, cs[j]? with
      | some (a : Arg), some c => match predTy? a.ty, a.binder with
        | some ptj, some bj => (passWit others pars r c bj ptj (fun v => (τ v).sub (extS pt ρ extη))).map (bj, ·)
        | _, _ => none
      | _, _ => none
    some (.mk τl subs)
  | none => match pars.find? (fun (e : Nat × PredTy) => (r e.1).same t) with
    | some (b', pt') => some (.mk ((b', .var b) :: simTau (predSig b' pt') (predSig b pt) κ 0) [])
    | none => none

structure GenSt where
  next : Nat
  log : List String := []
  /-- 網羅の木の探索で訪れた所の数。`limit` を超えたら探索をやめる（作れない時に、分け方の順を
  すべて試して止まらなくなるのを防ぐ）。 -/
  steps : Nat := 0
  limit : Nat := 5000000
  /-- 網羅の木で行き詰まった所のうち一番深いもの（残りの深さ、入力の形）。エラーの説明に使う。 -/
  stuck : Option (Nat × List Term) := none

partial def genCov (env : Env) (K : KParam) (hs : List (List Term × List (Nat × Term)))
    (fuel : Nat) (D : List Nat) (qs : List Term) (Δ : List (Nat × Term)) : StateM GenSt (Option CovCert) := do
  let st ← get
  if st.steps ≥ st.limit then return none
  set { st with steps := st.steps + 1 + hs.length }  -- 葉の照合は節の数だけする
  -- 葉
  for (h, _) in hs, ci in List.range hs.length do
    if h.length == qs.length then
      if let some m := (h.zip qs).foldlM (fun m (p, t) => matchT m p t) [] then
        let c := CovCert.leaf ci m
        if covB env hs K c D qs Δ then return some c
        modify fun s => if s.log.length > 40 then s else { s with log := s.log ++ [s!"leaf {ci} failed: qs={qs.map dbgT} m={dbgL m} D={D} Δ={dbgL Δ}"] }
  if fuel == 0 then return none
  let fresh (n : Nat) : StateM GenSt (List Nat) := do
    let s ← get
    set ({ s with next := s.next + n } : GenSt)
    return (List.range n).map (s.next + ·)
  -- 分ける変数: どれかの頭で形があり、入力では変数の所
  let rec splitVars : Term → Term → List Nat
    | .node _ _ ps, .node _ _ ts => (ps.zip ts).flatMap fun (p, t) => splitVars p t
    | .node .., .var x => [x]
    | _, _ => []
  let fromHeads := hs.flatMap fun (h, _) => (h.zip qs).flatMap fun (p, t) => splitVars p t
  let others := (qs.flatMap Term.vars)
  -- 頭が形を求める変数は何でも分ける。ほかの変数は、展開の止まる型（族、union など）だけ
  let cands := (fromHeads ++ others).eraseDups
  let isFam (x : Nat) := match Δ.find? (·.1 == x) with
    | some (_, A) => match shape env A with | .fam .. => true | _ => false
    | none => false
  -- 族の索引のうち、規則の結論が構成子を置く位置の変数（族より先に分ける）
  let pre := ((cands.filter isFam).take 1).flatMap fun x => match Δ.find? (·.1 == x) with
    | some (_, .node _ (.sym f) (as : List Term)) =>
      let ks := env.ktors.filter (symName ·.result == some f)
      (List.range as.length).filterMap fun i => match as[i]? with
        | some (Term.var y) =>
          if ks.any (fun k => match k.result with
              | .node _ _ rs => match rs[i]? with | some (.node ..) => true | _ => false
              | _ => false) then some y else none
        | _ => none
    | _ => []
  -- 索引を先に分けるのは、判断の型をそのまま分けて失敗した時だけ（先に分けると木が大きくなる）
  let isUnion (x : Nat) := match Δ.find? (·.1 == x) with
    | some (_, A) => match shape env A with | .union .. | .inter .. | .bot => true | _ => false
    | none => false
  let rest := cands.filter fun x => !isFam x && !isUnion x
  -- 値の型の項目を 2 つ以上持つ変数（`1 : tm` と、規則の前提の注釈から来た `1 : val`）は、細分の
  -- 情報を持つので先に分ける（後で族を分けて変数が項に決まると、その情報は使えなくなる）
  let has (x : Nat) (A : Term) : Bool := Δ.any fun e => e.1 == x && e.2.same A
  -- 型の違う項目の数（同じ型の項目が重なっても数えない）
  let nData (x : Nat) := ((Δ.filter fun e => e.1 == x && (match shape env e.2 with
    | .data .. | .inter .. => true | _ => false)).map (·.2)).foldl
      (fun acc T => if acc.any (·.same T) then acc else acc ++ [T]) [] |>.length
  let refined := cands.filter fun x => fromHeads.contains x && nData x ≥ 2
  for x in (refined ++ cands.filter isUnion ++ cands.filter isFam ++ rest ++ pre).eraseDups do
    let guided := fromHeads.contains x || pre.contains x
    let some i0 := Δ.findIdx? fun e => e.1 == x && (match shape env e.2 with
        | .union .. | .inter .. | .fam .. | .bot => true
        | .data .. | .con .. => guided
        | _ => false)
      | continue
    -- 同じ変数に値の型の項目がほかにもあれば（`1 : tm` と `1 : val` など）、それで分けることも試す
    let more := if guided && refined.contains x then (List.range Δ.length).filter fun i => i != i0 && match Δ[i]? with
        | some e => e.1 == x && (match shape env e.2 with | .data .. | .inter .. => true | _ => false)
        | none => false
      else []
    for i in more ++ [i0] do
      let (_, A) := Δ[i]!
      modify fun s => if s.log.length > 40 then s else { s with log := s.log ++ [s!"split {x} : {dbgT A} qs={qs.map dbgT} fuel={fuel}"] }
      match shape env A with
      | .union A1 A2 =>
        let some c1 ← genCov env K hs fuel D qs ((x, A1) :: Δ) | continue
        let some c2 ← genCov env K hs fuel D qs ((x, A2) :: Δ) | continue
        return some (.union i c1 c2)
      | .inter A1 A2 =>
        -- 分けた後の項目がもうあれば、分け直さない（堂々巡りを防ぐ）
        if has x A1 && has x A2 then continue
        let some c ← genCov env K hs fuel D qs ((x, A1) :: (x, A2) :: Δ) | continue
        return some (.inter i c)
      | .data d us =>
        if has x (unfold d us) then continue
        let some c ← genCov env K hs fuel D qs ((x, unfold d us) :: Δ) | continue
        return some (.data i c)
      | .bot => return some (.bot i)
      | .con l Ts =>
        let ys ← fresh Ts.length
        let qs' := qs.map (·.sub (sing x (.node none l (ys.map .var))))
        let some c ← genCov env K hs (fuel - 1) (ys ++ D) qs'
          (ys.zip Ts ++ mapCtx (sing x (.node none l (ys.map .var))) Δ) | continue
        return some (.con i ys c)
      | .fam f _ =>
        let mut brs : List CovCert := []
        let mut ok := true
        for k in env.ktors.filter (symName ·.result == some f) do
          let zs ← fresh k.nall
          let ws ← fresh k.args.length
          match unifyB K.ufuel (famEq k zs A) with
          | .clash => brs := brs ++ [.branch k.name zs ws (.bot 0)]
          | .ok s =>
            -- 閉じた型の項目の変数が、その型に入らない構成子に決まるなら、枝は空
            if refutedB env K.fuel s (famCtx k zs ws Δ) then
              brs := brs ++ [.branch k.name zs ws (.bot 0)]
              continue
            if !guided then ok := false; break
            let qs' := (qs.map (·.sub (sing x (famNode k zs ws)))).map (·.sub s)
            match ← genCov env K hs (fuel - 1) (zs ++ ws ++ D) qs' (mapCtxR s (famCtx k zs ws Δ)) with
            | some c => brs := brs ++ [.branch k.name zs ws c]
            | none => ok := false
          | .fail => ok := false
        if ok then return some (.fam i brs)
      | _ => continue
  modify fun s => if s.steps ≥ s.limit then s else match s.stuck with
    | some (f, _) => if fuel < f then { s with stuck := some (fuel, qs) } else s
    | none => { s with stuck := some (fuel, qs) }
  return none

/-- 証明書が作れない理由を、`genPred` の記録に残す時の印。 -/
def whyMark : String := "理由: "

/-- 網羅の木の探索が手数の上限に達したことを、`genPred` の記録に残す印。 -/
def capMark : String := "探索の上限"

/-- 述語 `sigs[self]` の証明書を、測る位置 `j`、順位 `r` で作る。`done` は前の群、`grp` はこの群。 -/
def genPred (env : Env) (P : Prolog.Program) (done : List Nat) (grp : List (Nat × Nat × Nat)) (self j : Nat)
    (rk : Nat := 0)
    (K : KParam := {}) (dbg := false) : Option PredCert × List String := Id.run do
  let mut dbgLog : List String := []
  let some p := env.sigs[self]? | return (none, [])
  let sigs := env.sigs
  let V := (List.range p.nvars).filter (nonOut p.outs)
  let n := p.impl.length + p.ins.length + p.outs.length
  let cls := (List.range P.length).filter fun ci => match P[ci]!.head with
    | .node _ (.sym m) args => m == p.name && args.length == n
    | _ => false
  do
    let mut cases : List CaseCert := []
    for ci in cls do
      let c := P[ci]!
      let ins := headIns p c
      let outs := headOuts p c
      let args := match c.head with | .node _ _ as => as | _ => []
      let tvs := V.filter (isTyVar p)
      -- 頭の写し
      let mut ρ : List (Nat × Term) := []
      for (v, t) in p.impl.zip args do ρ := ρ ++ [(v, t)]
      for (a, t) in p.ins.zip ins do
        if let some b := a.binder then ρ := ρ ++ [(b, t)]
      for (a, t) in p.outs.zip outs do
        if let some b := a.binder then ρ := ρ ++ [(b, t)]
      for (v, k) in tvs.zip (List.range tvs.length) do ρ := ρ ++ [(v, .var (c.nvars + k))]
      let r := ofListTop ρ
      let D0 := ((p.impl.map r ++ ins).flatMap Term.vars).eraseDups ++
        (List.range tvs.length).map (c.nvars + ·)
      -- 頭の文脈の候補
      let prod (xss yss : List (List (Nat × Term))) := xss.flatMap fun xs => yss.map (xs ++ ·)
      let pats := (ins.zip (p.ins.map (fun a => (semTy a).sub r))) ++ ((p.impl.map r).zip (p.implTypes.map (·.sub r)))
      let Γs := pats.foldl (fun acc (t, T) => prod acc (patAll env 40 t T)) [[]]
      let sub (a b : List (Nat × Term)) := a.all fun e => b.any fun e' => e.1 == e'.1 && e.2.same e'.2
      for Γ0 in Γs.take 256 do
        -- 同じ節で、文脈がこれより小さい場合がもうあれば、足しても網羅の役に立たない
        if cases.any (fun cc => cc.ci == ci && sub cc.Γ0 Γ0) then continue
        -- 本体のゴール
        let mut Γ := Γ0
        let mut D := D0
        let mut goals : List GoalCert := []
        for g in c.body do
          match g with
          | .node _ (.sym "call") (fv :: gargs) =>
            -- 引数の述語を呼ぶ: 頭で fv を受け取った、述語の型の入力を探す
            let pars := sigPars p
            let some k := pars.findIdx? fun e => (r e.1).same fv | break
            let some (b, pt) := pars[k]? | break
            let q := predSig b pt
            let outs := (gargs.drop q.ins.length).filterMap fun
              | .var y => some y
              | _ => none
            let pre := (b :: predOuter pt).map fun v => (v, r v)
            let ρq := goalRhoG q ((ptVars pt).filter (!(predOuter pt).contains ·)) pre (fv :: gargs) outs Γ
            -- 述語を受け取る述語の型なら、渡す述語の証明書
            let pass := (q.ins.zip (gargs.take q.ins.length)).filterMap fun (a, t) =>
              match predTy? a.ty, a.binder with
              | some pt', some b' =>
                (passWit (done.filterMap (sigs[·]?)) pars r t b' pt' (ofListTop ρq)).map (b', ·)
              | _, _ => none
            goals := goals ++ [{ callee := sigs.length + k, ρ := ρq, outs, pass }]
            Γ := Γ ++ outs.zip (q.outs.map (·.ty.sub (ofListTop ρq)))
            D := outs ++ D
          | .node _ (.sym qn) gargs =>
            let some qi := sigs.findIdx? fun q =>
                q.name == qn && q.impl.length + q.ins.length + q.outs.length == gargs.length
              | break
            let some q := sigs[qi]? | break
            let outs := (gargs.drop (q.impl.length + q.ins.length)).filterMap fun
              | .var y => some y
              | _ => none
            -- 受け取った述語をそのまま渡す所: その型の局所でない変数は、頭と同じ
            let qins := (gargs.drop q.impl.length).take q.ins.length
            let others := done.filterMap (sigs[·]?)
            let pre := (q.ins.zip qins).flatMap fun (a, t) => match predTy? a.ty, a.binder with
              | some pt, some b =>
                if qi == self && (r b).same t then (predOuter pt).map fun v => (v, r v)
                else match passTy others (sigPars p) r Γ t with
                  | some (fis, fos) =>
                    -- 呼ぶ先の外の変数を、渡す項の型（決まらない所は大きな番号の変数）と照合して決める
                    let outer := predOuter pt
                    let pat (t : Term) := t.sub fun v => if outer.contains v then .var v else .var (wild + v)
                    let m := ((pt.ins.map (·.2)).zip fis ++ (pt.outs.map (·.2)).zip fos).foldl (fun m (st, ft) =>
                      (matchT m (pat st) ft).getD m) []
                    m.filter fun (v, _) => outer.contains v
                  | none => []
              | _, _ => []
            let known (m : List (Nat × Term)) := m.filter fun (_, u) => u.vars.all (· < wild)
            let ρq0 := goalRhoG q (List.range q.nvars) (known pre) gargs outs Γ
            -- 渡す述語の型の変数は、ほかの入力から決まった型と照合して決める（`foldr[snoc, nil, L]` では、
            -- `L : list[nat]` から `A = nat`、`snoc` の型から `B = list[A]`）
            let solved := pre.foldl (fun (m : List (Nat × Term)) (v, u) =>
              if u.vars.all (· < wild) then m else match ρq0.lookup v with
                | some w => if w.same top then m else
                  -- 節の変数は、そのままの項として扱う
                  match matchT m u w with
                  | some m' => if m'.all fun (x, t) => x ≥ wild || t.same (.var x) then m' else m
                  | none => m
                | none => m) []
            -- 最後まで決まらない所は、何でもよい型にする
            let pre := pre.map fun (v, u) => (v, u.sub fun x => if x ≥ wild then (solved.lookup x).getD top else .var x)
            let ρq := goalRhoG q (List.range q.nvars) pre gargs outs Γ
            -- 名前で渡す述語の写し
            let ρqf := ofListTop ρq
            let pass := (q.ins.zip qins).filterMap fun (a, t) => match predTy? a.ty, a.binder with
              | some pt, some b => (passWit others (sigPars p) r t b pt ρqf).map (b, ·)
              | _, _ => none
            goals := goals ++ [{ callee := qi, ρ := ρq, outs, pass }]
            Γ := Γ ++ outs.zip (q.outs.map (·.ty.sub (ofListTop ρq)))
            D := outs ++ D
          | _ => break
        let cc : CaseCert := { ci, D0, ρ, Γ0, goals }
        if caseB env P sigs done grp self j rk V K cc then
          -- 要らない項目を落とす（網羅の葉で型付けできないことがあるため）
          let mut Γm := Γ0.eraseDups
          for e in Γ0.eraseDups do
            let Γt := Γm.erase e
            if caseB env P sigs done grp self j rk V K { cc with Γ0 := Γt } then Γm := Γt
          unless cases.any (fun cc => cc.ci == ci && sub cc.Γ0 Γm) do
            cases := cases ++ [{ cc with Γ0 := Γm }]
        else if dbg then dbgLog := dbgLog ++ [s!"case {ci} j={j} Γ0={dbgL Γ0} ρ={dbgL ρ} goals={goals.map (dbgL ·.ρ)}"]
      unless cases.any (·.ci == ci) do
        let shown := match c.head with
          | .node _ (.sym m) as => showPat (.node none (.sym (plainName m)) (as.drop p.impl.length))
          | h => showPat h
        dbgLog := dbgLog ++ [whyMark ++ s!"節 {shown} を、核の言葉で型付けできません（頭の型の付け方 {(Γs.take 256).length} 通りのどれでも）"]
    let hs := cases.map fun cc => (V.map (ofListTop cc.ρ), cc.Γ0)
    -- 深さの上限は、頭のパターンの深さに合わせる（判断の型を分けると 1 段に 2 つ使うことがあるので 2 倍）
    let rec depth : Term → Nat
      | .node _ _ as => 1 + (as.attach.map fun ⟨a, _⟩ => depth a).foldl max 0
      | .var _ => 0
    let dmax := (hs.flatMap (·.1)).foldl (fun m t => max m (depth t)) 0
    let (cov, st) := (genCov env K hs (max 10 (2 * dmax + 2)) V (V.map .var) (inCtx p)).run { next := 100000 }
    if dbg then dbgLog := dbgLog ++ st.log.take 12
    if st.steps ≥ st.limit then dbgLog := dbgLog ++ [capMark]
    if dbg then dbgLog := dbgLog ++ [s!"steps={st.steps} j={j} cases={cases.map (·.ci)} cov={cov.isSome} V={V} Δ={dbgL (inCtx p)} hs={hs.map fun h => (h.1.map dbgT, dbgL h.2)}"]
    if cov.isNone && st.steps < st.limit then
      if let some (_, qs) := st.stuck then
        let shown := (V.zip qs).map fun (v, t) => s!"{p.names.getD v "_"} = {showPat t}"
        dbgLog := dbgLog ++ [whyMark ++ s!"網羅の木が作れません。行き詰まった入力の形: {", ".intercalate shown}"]
    if let some cov := cov then
      let pc : PredCert := { V, j, r := rk, cases, cov }
      if predB env P sigs done grp self K pc then return (some pc, dbgLog)
      dbgLog := dbgLog ++ [whyMark ++ "作った証明書を核が通しません（作成器の誤り）"]
  return (none, dbgLog)

/-- 群の述語の順位。測る位置 `js` で、群の中の呼び出しの引数が頭の入力と同じ項なら、呼ぶ述語の順位を小さくする
（同じ項での呼び出しが輪にならなければ決まる）。 -/
def groupRanks (env : Env) (P : Prolog.Program) (js : List (Nat × Nat)) : Option (List (Nat × Nat × Nat)) :=
  let edges := js.flatMap fun (i, j) => match env.sigs[i]? with
    | none => []
    | some p => (P.filter fun c => symName c.head == some p.name).flatMap fun c =>
      c.body.filterMap fun g => match g, symName g with
        | .node _ _ args, some n => match env.sigs.findIdx? (·.name == n) with
          | some qi => match env.sigs[qi]?, js.lookup qi with
            | some q, some jq =>
              let ins := (args.drop q.impl.length).take q.ins.length
              match ins[jq]?, (headIns p c)[j]? with
              | some a, some h => if a.same h then some (i, qi) else none
              | _, _ => none
            | _, _ => none
          | none => none
        | _, _ => none
  let step (rs : List (Nat × Nat)) : List (Nat × Nat) := rs.map fun (i, r) =>
    (i, edges.foldl (fun m (a, b) => if a == i then max m ((rs.lookup b).getD 0 + 1) else m) r)
  let rs := (List.range (js.length + 1)).foldl (fun rs _ => step rs) (js.map fun (i, _) => (i, 0))
  if edges.all (fun (a, b) => (rs.lookup b).getD 0 < (rs.lookup a).getD 0) &&
      rs.all (fun (_, r) => r < js.length) then
    some (js.map fun (i, j) => (i, j, (rs.lookup i).getD 0))
  else none

/-- 項の中で、値の構成子でも規則でもない述語の名前（ゴールの入力なら、渡した述語）。 -/
partial def passedNames (env : Env) : Term → List String
  | .node _ (.sym n) as =>
    let isCtor := (env.ktor? n).isSome || env.datas.any fun d => d.alts.any fun a => symName a == some n
    (if !isCtor && env.sigs.any (·.name == n) then [n] else []) ++ as.flatMap (passedNames env)
  | .node _ _ as => as.flatMap (passedNames env)
  | .var _ => []

/-- 補った節での、述語の番号ごとの呼ぶ述語の番号。 -/
def progGraph (env : Env) (P : Prolog.Program) : List (List Nat) :=
  (List.range env.sigs.length).map fun i => match env.sigs[i]? with
    | none => []
    | some p => (P.filter fun c => symName c.head == some p.name).flatMap fun c =>
        c.body.flatMap fun g =>
          -- 渡した述語も、先に確かめておく
          let passed := match g with | .node _ _ as => as.flatMap (passedNames env) | _ => []
          ((symName g).toList ++ passed).filterMap fun n => env.sigs.findIdx? (·.name == n)

/-- 証明書を作る。作れなかった述語の名前と、そのうち網羅の木の探索が手数の上限に達した述語の名前も返す。 -/
def genProgInfo (env : Env) (P : Prolog.Program) (K : KParam := {}) :
    List GroupCert × List String × List String × List (String × List String) := Id.run do
  let mut why : List (String × List String) := []
  let mut done : List Nat := []
  let mut out : List GroupCert := []
  let mut bad : List String := []
  let mut capped : List String := []
  for grp in sccs (progGraph env P) do
    let choices := grp.foldr (fun i acc => match env.sigs[i]? with
      | some p => (List.range (max 1 p.ins.length)).flatMap fun j => acc.map ((i, j) :: ·)
      | none => []) [[]]
    let mut found : Option GroupCert := none
    let mut hitCap := false
    let mut lastWhy : List (String × List String) := []
    for js in choices do
      let some jr := groupRanks env P js | continue
      let certs := jr.map fun (i, j, r) => (i, genPred env P done jr i j r K)
      if certs.any (·.2.2.contains capMark) then hitCap := true
      lastWhy := certs.filterMap fun (i, c) => match env.sigs[i]?, c.1 with
        | some p, none => some (p.name, (c.2.filter (·.startsWith whyMark)).map (·.drop whyMark.length |>.toString))
        | _, _ => none
      if certs.all (·.2.1.isSome) then
        found := some (certs.filterMap fun (i, c) => c.1.map (i, ·))
        break
    match found with
    | some g => out := out ++ [g]
    | none =>
      let ns := grp.filterMap fun i => env.sigs[i]?.map (·.name)
      bad := bad ++ ns
      why := why ++ lastWhy
      if hitCap then capped := capped ++ ns
    done := done ++ grp
  return (out, bad, capped, why)

/-- プログラム全体の証明書（群の列）。作れなかった述語の名前も返す。 -/
def genProg (env : Env) (P : Prolog.Program) (K : KParam := {}) : List GroupCert × List String :=
  let (gs, bad, _, _) := genProgInfo env P K
  (gs, bad)

end UDep.Sem
