import PrologMercury.Disjoint

/-!
# 手続きの意味

手続きの表を、いちばん素直に実行した時の答えの列。`MercuryProofs/` の定理はこれについて述べる。
使い回し、索引、まとめた計算などの工夫は何も入れない。

答えの列は、出る順に、重複も含めて並べる。燃料（呼び出しの深さ）が尽きたら `stop` で止まるが、それまでに出た答えは残す。
だから、すべての答えを探すと止まらない述語についても「出た答え」について述べられる。
-/
namespace PrologMercury.Sem

/-- レジスタの値。 -/
abbrev Env := Nat → V

/-- 答えを出し終えた後の様子。 -/
inductive St where
  /-- 尽きた。 -/
  | done
  /-- `!` を通った（前の選択肢に戻らない）。 -/
  | cut
  /-- 打ち切った（燃料が尽きた、計算できない）。 -/
  | stop
  deriving DecidableEq, Inhabited

structure Res (α : Type) where
  ans : List α
  st : St

/-- 答えごとに続きを実行し、出た答えを並べる。続きが `!` を通るか打ち切れば、そこで終わり。
`st` は、並びを出した側の様子。 -/
def chain (f : α → Res β) : List α → St → Res β
  | [], st => ⟨[], st⟩
  | a :: as, st =>
    let r := f a
    match r.st with
    | .done => let r' := chain f as st; ⟨r.ans ++ r'.ans, r'.st⟩
    | s => ⟨r.ans, s⟩

def evalE (σ : Env) : Exp → V
  | .reg r => σ r
  | .const v => v
  | .fn f es => .mk f (es.map (evalE σ))

def evalA (σ : Env) : AExp → Option Int
  | .num n => some n
  | .reg r => match σ r with | .int n => some n | _ => none
  | .neg a => (evalA σ a).map (- ·)
  | .bin op a b => (evalA σ a).bind fun x => (evalA σ b).bind fun y => op.run x y

def Env.set (σ : Env) (r : Nat) (v : V) : Env := fun x => if x = r then v else σ x

mutual
/-- 値を形と照らし合わせる。値の並びが足りなければ、実行系の `vs[i]!` と同じく既定の値とみる（起きない）。 -/
def matchP (σ : Env) (v : V) : Pat → Option Env
  | .bind r => some (σ.set r v)
  | .test r => if σ r = v then some σ else none
  | .int n => if v = .int n then some σ else none
  | .fn f ⟨ps⟩ => match v with
    | .mk g as => if f = g ∧ as.size = ps.length then matchPs σ as.toList ps else none
    | .int _ => none
def matchPs (σ : Env) (vs : List V) : List Pat → Option Env
  | [] => some σ
  | p :: ps => (matchP σ (vs.headD default) p).bind (matchPs · vs.tail ps)
end

inductive Step where
  | ok (σ : Env)
  | no
  | stop

def Step.ofOption : Option Env → Step
  | some σ => .ok σ
  | none => .no

/-- 呼び出しと `!` のほかの命令。 -/
def step (σ : Env) : Instr → Step
  | .eq e p => .ofOption (matchP σ (evalE σ e) p)
  | .neq a b => if evalE σ a = evalE σ b then .no else .ok σ
  | .arith a p => match evalA σ a with
    | some n => .ofOption (matchP σ (.int n) p)
    | none => .stop
  | .cmp op a b => match evalA σ a, evalA σ b with
    | some x, some y => if op.run x y then .ok σ else .no
    | _, _ => .stop
  | .isInt e => match evalE σ e with | .int _ => .ok σ | _ => .no
  | .isAtom e => match evalE σ e with | .mk _ ⟨[]⟩ => .ok σ | _ => .no
  | .fail | .call .. | .cut => .no

/-- 手続きの呼び出し方（番号と入力から、答えの列）。 -/
abbrev Callee := Nat → List V → Res (List V)

/-- 節の本体。答えは、終わった時のレジスタ。 -/
def body (callee : Callee) : List Instr → Env → Res Env
  | [], σ => ⟨[σ], .done⟩
  | i :: is, σ => match i with
    | .call p ins outs =>
      let r := callee p (ins.toList.map (evalE σ))
      chain (fun os => match matchPs σ os outs.toList with
        | some τ => body callee is τ
        | none => ⟨[], .done⟩) r.ans r.st
    | .cut =>
      let r := body callee is σ
      ⟨r.ans, if r.st = .done then .cut else r.st⟩
    | i => match step σ i with
      | .ok τ => body callee is τ
      | .no => ⟨[], .done⟩
      | .stop => ⟨[], .stop⟩

/-- 頭の照合。`args` は入力の値。 -/
def headMatch (args : List V) : List (Nat × Pat) → Env → Option Env
  | [], σ => some σ
  | (j, p) :: ps, σ => match args[j]? with
    | some v => (matchP σ v p).bind (headMatch args ps)
    | none => none

def clause (callee : Callee) (args : List V) (c : Code) : Res (List V) :=
  match headMatch args c.head.toList (fun _ => default) with
  | none => ⟨[], .done⟩
  | some σ =>
    let r := body callee c.body.toList σ
    ⟨r.ans.map fun τ => c.outs.toList.map (evalE τ), r.st⟩

/-- 節を順に試した結果を、手続きの結果にする。`!` の効き目は手続きの中だけ。 -/
def finish (p : Proc) (r : Res (List V)) : Res (List V) :=
  let st := if r.st = .cut then .done else r.st
  if p.uniq then
    -- 2 つ目の成功がないと確かめてから戻る（`Spec.lean`）
    if st = .stop ∨ 2 ≤ r.ans.length then ⟨[], .stop⟩ else ⟨r.ans, st⟩
  else if p.first then
    match r.ans with
    | a :: _ => ⟨[a], .done⟩
    | [] => ⟨[], st⟩
  else ⟨r.ans, st⟩

/-- 手続き `p` を入力 `args` で呼んだ答えの列。`n` は燃料。 -/
def solve (ps : Array Proc) : Nat → Callee
  | 0, _, _ => ⟨[], .stop⟩
  | n + 1, p, args => match ps[p]? with
    | none => ⟨[], .stop⟩
    -- 使えない手続きは節がそろっていないので、打ち切りとみる（実際には呼ばれない）
    | some p => if p.bad.isSome then ⟨[], .stop⟩ else finish p (chain (clause (solve ps n) args) p.clauses.toList .done)

/-- 問い合わせの答えの列。 -/
def query (ps : Array Proc) (n : Nat) (q : Code) : Res (List V) :=
  let r := body (solve ps n) q.body.toList (fun _ => default)
  ⟨r.ans.map fun τ => q.outs.toList.map (evalE τ), r.st⟩

end PrologMercury.Sem
