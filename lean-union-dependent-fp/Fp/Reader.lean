import Fp.Translate
import Fp.Validate

/-! # ソースの等式を、意味の式（`Fp/Meaning.lean`）に読む

翻訳（`Fp/Compile.lean`）とは別に、読んだ木からそのまま作る。翻訳の正しさの定理は、ここで作った式について言うので、
この読み方は信じる必要がある（短く、木の形をなぞるだけにしてある）。

範囲は 1 階の関数: `fun`、関数を受け取る・返す・渡す式、判断（証明）のある式、パターンの注釈は読まない（`none`）。 -/
namespace Fp
open Mixfix
open Prolog (isVarName)

namespace Core

/-- パターン。組は `#tup` の形。 -/
partial def readPat (ns : Names) : Tree → Option Pat
  | .node _ (.sym n) cs => do
    if n == "_" && cs.isEmpty then return .wild
    if isVarName n then return ← if cs.isEmpty then some (.var n) else none
    unless ns.ctors.contains (n, cs.length) do none
    return .con n (← cs.mapM (readPat ns))
  | t@(.node _ (.mix "_,_") _) => do return .con "#tup" (← (UDep.commas t).mapM (readPat ns))
  | _ => none

def exps : List CExp → Exps
  | [] => .nil
  | e :: es => .cons e (exps es)

def arms : List (Pat × CExp) → Arms
  | [] => .nil
  | (p, e) :: as => .cons p e (arms as)

/-- 式。`pred` は、関数の述語としての名前。 -/
partial def readExp (ns : Names) (pred : String → Nat → String) (t : Tree) : Option CExp := do
  match t with
  | .node _ (.sym n) cs =>
    if ns.isKeyword n cs.length then
      match n, cs with
      | "let_in_", [b, body] =>
        let (p, e) ← binding? b
        return .case (← readExp ns pred e) (.cons (← readPat ns p) (← readExp ns pred body) .nil)
      | "if_then_else_", [c, a, b] =>
        return .case (← readExp ns pred c) (arms [(.con "true" [], ← readExp ns pred a), (.con "false" [], ← readExp ns pred b)])
      | "case_of_", [e, as] =>
        let as ← (UDep.bars as).mapM fun
          | .node _ (.sym "_=>_") [p, e] => do return (← readPat ns p, ← readExp ns pred e)
          | _ => none
        return .case (← readExp ns pred e) (arms as)
      | _, _ => none
    if isVarName n then return ← if cs.isEmpty then some (.var n) else none
    let es := exps (← cs.mapM (readExp ns pred))
    if (ns.fn? n cs.length).isSome then return .call (pred n cs.length) es
    unless ns.ctors.contains (n, cs.length) do none
    return .con n es
  | .node _ (.mix "_,_") _ => return .con "#tup" (exps (← (UDep.commas t).mapM (readExp ns pred)))
  | _ => none

/-- 関数 1 つ分の等式。 -/
def readFn (ns : Names) (pred : String → Nat → String) (f : Fn) (eqs : List Eqn) : Option FnDef := do
  unless f.given == f.arity && !eqs.isEmpty do none
  let as ← eqs.mapM fun e => match e.lhs with
    | .node _ _ ps => do return (Pat.con "#in" (← ps.mapM (readPat ns)), ← readExp ns pred e.rhs)
  return { name := pred f.name f.arity, arity := f.arity, outs := f.outs, eqs := arms as }

mutual
/-- 式の中で呼ぶ関数。 -/
def CExp.calls : CExp → List String
  | .var _ | .val _ => []
  | .con _ es => es.calls
  | .call f es => f :: es.calls
  | .case e as => e.calls ++ as.calls
def Exps.calls : Exps → List String
  | .nil => []
  | .cons e es => e.calls ++ es.calls
def Arms.calls : Arms → List String
  | .nil => []
  | .cons _ e as => e.calls ++ as.calls
end

/-- 1 階の関数の型: 入力に関数を取らず、暗黙の引数もない。 -/
def firstOrder (p : UDep.Sig) : Bool := p.impl.isEmpty && p.ins.all fun a => (UDep.predTy? a.ty).isNone

/-- 関数 `d` の型が、1 階で、入力と出力の数が合う。 -/
def sigB (env : UDep.Env) (d : FnDef) : Bool :=
  env.sigs.any fun p => decide (p.name = d.name) && decide (p.ins.length = d.arity) &&
    decide (p.outs.length = d.outs) && firstOrder p

/-- 呼ぶ関数もすべて残っている関数だけにする。 -/
def closeEqs (E : Eqs) : Eqs :=
  E.foldl (fun E _ => E.filter fun d => d.eqs.calls.all fun f => (E.fn? f).isSome) E

/-- 検証の結果。 -/
structure Checked where
  /-- 意味を読めた関数のうち、検証できたもの。 -/
  E : Eqs := []
  A : List Aux := []
  /-- 範囲に入っているのに、検証できなかった関数。 -/
  failed : List String := []

/-- 検証した結果 `r` について、定理の前提になる検査。 -/
def Checked.ok (env : UDep.Env) (P : Prolog.Program) (r : Checked) : Bool := checkB P r.E r.A && r.E.all (sigB env)

/-- 翻訳した節を検証する。通らない関数があれば、それと、それを呼ぶ関数を外す。 -/
def validate (ns : Names) (eqns : List Eqn) (env : UDep.Env) (P : Prolog.Program) (aux : List String) : Checked := Id.run do
  let pred (n : String) (k : Nat) : String :=
    ((env.sigs.find? fun s => UDep.plainName s.name == n && s.ins.length == k).map (·.name)).getD n
  let all := ns.fns.filterMap fun f => readFn ns pred f (eqns.filter fun e => e.fn.name == f.name && e.fn.arity == f.arity)
  let scope := closeEqs (all.filter (sigB env))
  let names := env.sigs.filterMap fun p => if aux.contains p.name then some (p.name, p.outs.length) else none
  -- 節の数だけ項を写さないように、関わる節だけで補助の関数の意味を探す
  let mut E := scope
  for _ in List.range (scope.length + 1) do
    let A := findAux P E names
    let r : Checked := { E, A, failed := (scope.filter fun d => (E.fn? d.name).isNone).map (·.name) }
    if r.ok env P then return r
    let bad := P.filterMap fun c => if clauseB E A c then none else UDep.symName c.head
    -- 補助の関数の節が通らなければ、それを呼ぶ関数まで戻る
    let up (bad : List String) := bad ++ P.filterMap fun c =>
      if c.body.any fun g => (names.lookup ((UDep.symName g).getD "")).isSome && bad.contains ((UDep.symName g).getD "") then UDep.symName c.head else none
    let bad := names.foldl (fun b _ => (up b).eraseDups) bad
    let E' := closeEqs (E.filter fun d => !bad.contains d.name)
    if E'.length == E.length then return { failed := scope.map (·.name) }
    E := E'
  return { failed := scope.map (·.name) }

end Core
end Fp
