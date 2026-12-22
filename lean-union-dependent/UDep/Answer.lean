import UDep.Sem

/-!
# 問い合わせの答えの再検査

答えは、証明していない実行系（Mercury 方式、C の版など）が出す。そこで、出た答えを物差しの近似 `memB` で確かめ直す。
実行系を信じなくても、確かめた答えは正しい（`UDepProofs/Answer.lean`）。

- 判断のゴール `J` の導出 `d`: `d` は `J` の導出の木で、`J` は規則だけから導ける
- 述語のゴールの出力 `y`: `y` は出力の型に入る（型の引数は `top` とみる）
-/
namespace UDep.Sem
open Prolog (Term)

/-- 確かめること: `term` が `type` に入る。`judg` なら、`type` は判断で `term` はその導出。 -/
structure Claim where
  term : Term
  type : Term
  judg : Bool

/-- 判断 `J` の最後に導出 `d` を足したゴール（`ruleClause` の頭と同じ形）。 -/
def addArg (J d : Term) : Term :=
  match J with
  | .node sp l as => .node sp l (as ++ [d])
  | t => t

def isFam (env : Env) (T : Term) : Bool :=
  match shape env T with
  | .fam _ _ => true
  | _ => false

/-- 規則の前提は、どれも判断である。 -/
def rulesB (env : Env) : Bool := env.ktors.all fun k => k.args.all (isFam env)

partial def goalsOf : Term → List Term
  | .node _ (.mix "_,_") [a, b] => goalsOf a ++ goalsOf b
  | t => [t]

/-- 答えの値を入れたゴールから、確かめることを取り出す。 -/
def claimsOf (env : Env) : Term → List Claim
  | .node sp l@(.sym n) as =>
    if env.fams.any (·.name == n) then
      match as.getLast? with
      | some d => [⟨d, .node sp l as.dropLast, true⟩]
      | none => []
    else
      match env.sigs.find? fun p => p.name == n && p.impl.length + p.ins.length + p.outs.length == as.length with
      | none => []
      | some p =>
        let xs := as.drop p.impl.length
        let named := p.impl.zip as ++
          ((p.ins ++ p.outs).zip xs).filterMap fun (a, x) => a.binder.map (·, x)
        let σ (v : Nat) : Term := (named.lookup v).getD top
        (p.outs.zip (xs.drop p.ins.length)).map fun (a, y) => ⟨y, a.ty.sub σ, false⟩
  | _ => []

def Claim.ok (env : Env) (fuel : Nat) (c : Claim) : Bool :=
  memB env fuel c.term c.type && (!c.judg || isFam env c.type)

inductive Verdict where
  | ok
  /-- 型に入らない（実行系の誤り）。 -/
  | bad
  /-- 答えに変数が残るか、`_` で値を捨てたので、確かめていない。 -/
  | hole
  /-- 共有を展開すると大きいので、確かめていない。 -/
  | big
  deriving BEq, Repr

/-- 項の大きさ（共有は展開して数える）。`lim` を超えたらやめる。 -/
partial def sizeUpTo (lim : Nat) (t : Term) (n : Nat := 0) : Nat :=
  if n > lim then n else
  match t with
  | .var _ => n + 1
  | .node _ _ [a] => sizeUpTo lim a (n + 1)
  | .node _ _ as => as.foldl (fun n a => sizeUpTo lim a n) (n + 1)

def Claim.verdict (env : Env) (c : Claim) (lim : Nat := 1000000) : Verdict :=
  let n := sizeUpTo lim c.type (sizeUpTo lim c.term)
  if n > lim then .big
  else if !(c.term.ground && c.type.ground) then .hole
  else
    -- 構成子を 1 つ読むまでに、型を開く手数は型の定義の大きさ以下
    let k := env.datas.foldl (fun k d => k + d.alts.length + 2) 4
    if c.ok env (k * (n + 1)) then .ok else .bad

/-- 1 つの答え（変数の値 `vals`）を確かめる。名前が `_` の変数は値を作っていないので、変数のままにする。 -/
def checkAnswer (env : Env) (q : Prolog.Query) (vals : List Term) : List (Claim × Verdict) :=
  let vs := vals.toArray
  let ns := q.names.toArray
  let θ (v : Nat) : Term := if ns[v]? == some "_" then .var v else vs.getD v (.var v)
  ((goalsOf q.goal).flatMap fun g => claimsOf env (g.sub θ)).map fun c => (c, c.verdict env)

end UDep.Sem
