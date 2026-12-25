import PrologMercury.Sem

/-!
# 印を使った速い実行のモデル

`Run.lean` の `runD` / `runN` と、C の版（`EmitC.lean`）がしている実行の、手順だけを写したもの。
答えが `Sem.solve` と同じことを証明した（`MercuryProofs/Fast.lean` の `fast_sound`）。入れた工夫は次のとおり。

- `amo` の手続きは、最初に成功した節の答えで戻る。後の節は試さない
- `excl` の手続きは、頭の合った節の本体が失敗したら、後の節を試さずに失敗する
- 最初の呼び出しが前の節と同じ節は、その結果を使い回す（`share`）
- 索引で、頭の合わない節を飛ばす
- すぐ `!` で決める呼び出しは、1 つ目の答えだけを受け取る
- `uniq` の手続きは、2 つ目の成功があれば打ち切る

答えが複数ありうる手続きは、答えの列を作る（実際の実行は、同じ順に継続へ渡す）。
-/
namespace PrologMercury.Fast
open Sem

/-- 答えを 1 つだけ求める実行の結果（`Run.lean` の `DR`）。 -/
inductive D (α : Type) where
  | ok (a : α)
  | no
  /-- `!` の後で失敗した（後の節も試さない）。 -/
  | cutNo
  | stop

/-- 1 つ目の答え。 -/
def firstOf (r : Res α) : D α :=
  match r.ans, r.st with
  | a :: _, _ => .ok a
  | [], .stop => .stop
  | [], _ => .no

def D.toRes : D α → Res α
  | .ok a => ⟨[a], .done⟩
  | .no | .cutNo => ⟨[], .done⟩
  | .stop => ⟨[], .stop⟩

/-- `!` の後の失敗。 -/
def D.committed : D α → D α
  | .no => .cutNo
  | d => d

/-- 呼び出しの結果を受けて、続きを実行する。 -/
def resume (k : Env → D Env) (σ : Env) (outs : Array Pat) : D (List V) → D Env
  | .ok os => match matchPs σ os outs.toList with
    | some τ => k τ
    | none => .no
  | .stop => .stop
  | _ => .no

def bodyD (callee : Callee) : List Instr → Env → D Env
  | [], σ => .ok σ
  | i :: is, σ => match i with
    | .call q ins outs => resume (bodyD callee is) σ outs (firstOf (callee q (ins.toList.map (evalE σ))))
    | .cut => (bodyD callee is σ).committed
    | i => match step σ i with
      | .ok τ => bodyD callee is τ
      | .no => .no
      | .stop => .stop

/-- 直前に最初の呼び出しまで進んだ節と、その呼び出しの結果。 -/
abbrev Last := Option (Nat × D (List V))

/-- 印 `share` の節の結果が残っていれば、それを使う。なければ `call` を実行する。 -/
def reuse (share : Option Nat) (last : Last) (call : D (List V)) : D (List V) :=
  match share, last with
  | some i, some (i', res) => if i = i' then res else call
  | _, _ => call

/-- 節 `k` の本体。最初の呼び出しの結果を、使い回せれば使い、次の節のために残す。 -/
def clauseD (callee : Callee) (last : Last) (k : Nat) (c : Code) (σ : Env) : D Env × Last :=
  match c.body.toList with
  | .call q ins outs :: rest =>
    let res := reuse c.share last (firstOf (callee q (ins.toList.map (evalE σ))))
    (resume (bodyD callee rest) σ outs res, some (k, res))
  | is => (bodyD callee is σ, last)

/-- `amo` の手続き: 節の番号の並びを順に試す。 -/
def loopD (callee : Callee) (p : Proc) (args : List V) : List Nat → Last → D (List V)
  | [], _ => .no
  | k :: ks, last => match p.clauses[k]? with
    | none => loopD callee p args ks last
    | some c => match headMatch args c.head.toList (fun _ => default) with
      | none => loopD callee p args ks last
      | some σ =>
        let r := clauseD callee last k c σ
        match r.1 with
        | .ok τ => .ok (c.outs.toList.map (evalE τ))
        | .stop => .stop
        | .cutNo => .no
        | .no => if p.excl then .no else loopD callee p args ks r.2

/-- `uniq` の手続き: 成功しても残りの節を試し、2 つ目があれば打ち切る。 -/
def loopU (callee : Callee) (p : Proc) (args : List V) : List Nat → Last → Option (List V) → D (List V)
  | [], _, some a => .ok a
  | [], _, none => .no
  | k :: ks, last, got => match p.clauses[k]? with
    | none => loopU callee p args ks last got
    | some c => match headMatch args c.head.toList (fun _ => default) with
      | none => loopU callee p args ks last got
      | some σ =>
        let r := clauseD callee last k c σ
        match r.1 with
        | .ok τ => if got.isSome then .stop else loopU callee p args ks r.2 (some (c.outs.toList.map (evalE τ)))
        | .stop => .stop
        | _ => loopU callee p args ks r.2 got

/-- 索引で絞った、試す節の番号。 -/
def cands (p : Proc) (args : List V) : List Nat :=
  match p.idxArg with
  | none => p.all.toList
  | some j => match args.getD j default with
    | .mk f _ => (p.index.getD f p.dflt).toList
    | .int _ => p.dflt.toList

/-- 番号 `k` の節（なければ失敗）。 -/
def clauseAt (callee : Callee) (args : List V) (cs : List Code) (k : Nat) : Res (List V) :=
  match cs[k]? with
  | some c => clause callee args c
  | none => ⟨[], .done⟩

def proc (callee : Callee) (p : Proc) (args : List V) : Res (List V) :=
  if p.amo then
    (if p.uniq then loopU callee p args (cands p args) none none else loopD callee p args (cands p args) none).toRes
  else
    let r := chain (clauseAt callee args p.clauses.toList) (cands p args) .done
    ⟨r.ans, if r.st = .cut then .done else r.st⟩

def solve (ps : Array Proc) : Nat → Callee
  | 0, _, _ => ⟨[], .stop⟩
  | n + 1, p, args => match ps[p]? with
    | none => ⟨[], .stop⟩
    | some p => if p.bad.isSome then ⟨[], .stop⟩ else proc (solve ps n) p args

def query (ps : Array Proc) (n : Nat) (q : Code) : Res (List V) :=
  let r := body (solve ps n) q.body.toList (fun _ => default)
  ⟨r.ans.map fun τ => q.outs.toList.map (evalE τ), r.st⟩

/-! ## 検査器: 使い回しと索引 -/

/-- 節 `cj` の最初の呼び出しは、頭が両方合えば、`ci` の最初の呼び出しと同じ。 -/
def shareOK (ci cj : Code) : Bool :=
  match ci.body.toList, cj.body.toList with
  | .call a is os :: _, .call b js os' :: _ =>
    match unifyAll {} (headEqs ci cj (diag ci)) with
    | some s => sameCall s (a, is, os) (b, js, os')
    | none => true
  | _, _ => false

/-- 索引の入力 `j` の形の、構成子。 -/
def fnAt (c : Code) (j : Nat) : Option Nat :=
  match c.head.toList.find? (·.1 == j) with
  | some (_, .fn f _) => some f
  | _ => none

/-- `keep` の節の番号を、順に並べたもの。 -/
def keepIdx (p : Proc) (keep : Code → Bool) : List Nat :=
  (List.range p.clauses.toList.length).filter fun k => match p.clauses.toList[k]? with
    | some c => keep c
    | none => false

/-- `all` は、索引を使わない時と、WebAssembly の版で使う。 -/
def idxOK (p : Proc) : Bool :=
  decide (p.all.toList = keepIdx p fun _ => true) &&
  match p.idxArg with
  | none => true
  | some j =>
    decide (p.dflt.toList = keepIdx p fun c => (fnAt c j).isNone) &&
    p.index.toList.all (fun (f, ks) => decide (ks.toList = keepIdx p fun c => (fnAt c j).all (· == f))) &&
    p.clauses.toList.all fun c => match fnAt c j with
      | some f => p.index.contains f
      | none => true

def fastOK (ps : Array Proc) (p : Proc) : Bool :=
  idxOK p &&
  (if p.amo then
    p.clauses.toList.all (fun c => detBody (oneOf ps) c.body.toList && wellFormed c &&
      match c.share with
      | none => true
      | some i => match p.clauses.toList[i]? with
        | some ci => shareOK ci c
        | none => false) &&
    (!p.uniq || !p.clauses.toList.any hasCut)
  else !p.uniq && !p.first)

/-- 速い実行が使う印（`amo`、`excl`、`share`、索引）がどれも正しい。使えない手続きは実行しないので見ない。 -/
def fastB (ps : Array Proc) (live : List Meet) : Bool :=
  certB ps live && ps.toList.all fun p => p.bad.isSome || fastOK ps p

end PrologMercury.Fast
