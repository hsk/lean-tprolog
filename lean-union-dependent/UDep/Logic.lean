import UDep.Sem

/-!
# 述語の型を論理式として読む（Curry–Howard の対応）

述語の型 `leTotal :: M : nat, N : nat -> le[M, N] | le[N, M]` を、論理式
`∀ M N. M ∈ nat ∧ N ∈ nat → le[M, N] ∨ le[N, M]` に写す（`formOf`）。論理式の真偽 `Holds` は、
普通の論理（Lean の `∀`、`∃`、`∧`、`∨`、`→`）で定義する。値の型に入ること（`t ∈ nat`）と、
判断が導けること（`le[M, N]`、導出があること）だけが原子の命題で、どちらも `Mem` で読む。

`UDepProofs/Logic.lean` で、核が通した述語の型は、論理式として真であることを示す（`holds_of_progB`）。
-/
namespace UDep.Sem
open Prolog (Term)

/-- 論理式。変数は述語の型の変数の番号。 -/
inductive Form where
  | tt
  | ff
  /-- 値 `t` が型 `T` に入る（`T` が判断なら、`t` は `T` の導出）。 -/
  | mem (t T : Term)
  /-- 型 `T` に入る値がある（`T` が判断なら、`T` が導ける）。 -/
  | inh (T : Term)
  | and (a b : Form)
  | or (a b : Form)
  | imp (a b : Form)
  | all (v : Nat) (a : Form)
  | ex (v : Nat) (a : Form)
  deriving Inhabited

/-- 変数 `v` の値を `x` にした写し。 -/
def update (σ : Nat → Term) (v : Nat) (x : Term) : Nat → Term := fun u => if u = v then x else σ u

/-- 論理式の真偽。量化子は閉じた項の上を動く。 -/
def Holds (env : Env) : Form → (Nat → Term) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .mem t T, σ => Mem env (t.sub σ) (T.sub σ)
  | .inh T, σ => ∃ d, Mem env d (T.sub σ)
  | .and a b, σ => Holds env a σ ∧ Holds env b σ
  | .or a b, σ => Holds env a σ ∨ Holds env b σ
  | .imp a b, σ => Holds env a σ → Holds env b σ
  | .all v a, σ => ∀ x, closed x → Holds env a (update σ v x)
  | .ex v a, σ => ∃ x, closed x ∧ Holds env a (update σ v x)

/-- `t ∈ T` を、型の `|`、`&`、`top`、`bot` について論理の結合子に開く。 -/
def memF : Nat → Term → Term → Form
  | 0, t, T => .mem t T
  | n + 1, t, T => match T with
    | .node _ (.mix "_|_") [a, b] => .or (memF n t a) (memF n t b)
    | .node _ (.mix "_&_") [a, b] => .and (memF n t a) (memF n t b)
    | .node _ (.sym "top") [] => .tt
    | .node _ (.sym "bot") [] => .ff
    | T => .mem t T

/-- 「`T` に入る値がある」を、`|` と `bot` について開く（`le[M, N] | le[N, M]` は
`le[M, N] ∨ le[N, M]`）。`&` は 1 つの値が両方に入ることなので、開かない。 -/
def inhF : Nat → Term → Form
  | 0, T => .inh T
  | n + 1, T => match T with
    | .node _ (.mix "_|_") [a, b] => .or (inhF n a) (inhF n b)
    | .node _ (.sym "bot") [] => .ff
    | T => .inh T

def allN (vs : List Nat) (a : Form) : Form := vs.foldr .all a
def exN (vs : List Nat) (a : Form) : Form := vs.foldr .ex a

def conj : List Form → Form
  | [] => .tt
  | [a] => a
  | a :: as => .and a (conj as)

/-- 述語の型に出てくる変数（名前、暗黙の引数、型の中の変数）。 -/
def sigTyVars (p : Sig) : List Nat :=
  p.implTypes.flatMap Term.vars ++ (p.ins ++ p.outs).flatMap (fun a => a.ty.vars)

/-- 名前 `b` は、ほかのどこにも出てこない（`∀ b. b ∈ A → ..` を `A → ..` と読める）。 -/
def unusedB (p : Sig) (b : Nat) : Bool := !(sigTyVars p).contains b && !p.impl.contains b

/-- 開く深さ。 -/
def formFuel : Nat := 64

/-- 入力の仮定: 名前が型に出てくれば `b ∈ A`、出てこなければ `A`（`A` に入る値がある）。 -/
def inHyp (p : Sig) (a : Arg) : Form :=
  match a.binder with
  | some b => if unusedB p b then inhF formFuel a.ty else memF formFuel (.var b) a.ty
  | none => inhF formFuel a.ty

/-- 出力の結論: 名前が型に出てくれば `y ∈ B`（`y` は「ある」で束縛する）、出てこなければ `B`。 -/
def outConc (p : Sig) (a : Arg) : Form :=
  match a.binder with
  | some y => if unusedB p y then inhF formFuel a.ty else memF formFuel (.var y) a.ty
  | none => inhF formFuel a.ty

/-- 「ある」で束縛する出力の名前。 -/
def outEx (p : Sig) : List Nat :=
  p.outs.filterMap fun a => a.binder.bind fun y => if unusedB p y then none else some y

/-- 「どの」で束縛する変数: 型の中の変数と、暗黙の引数と、型に出てくる入力の名前（出力の名前を除く）。 -/
def allVars (p : Sig) : List Nat :=
  let outB := p.outs.filterMap (·.binder)
  let inB := p.ins.filterMap fun a => a.binder.bind fun b => if unusedB p b then none else some b
  (p.impl ++ inB ++ sigTyVars p).eraseDups.filter (!outB.contains ·)

/-- 述語の型を論理式に写す: `∀ 変数. 暗黙の引数と入力の仮定 → ∃ 出力の名前. 出力の結論`。 -/
def formOf (p : Sig) : Form :=
  allN (allVars p)
    (.imp (conj ((p.impl.zip p.implTypes).map (fun (v, A) => memF formFuel (.var v) A) ++ p.ins.map (inHyp p)))
      (exN (outEx p) (conj (p.outs.map (outConc p)))))

/-- 一階の述語（述語の型の入力がない）で、入力の名前が重ならない。論理式として読める述語。 -/
def foSigB (p : Sig) : Bool :=
  p.ins.all (fun a => (predTy? a.ty).isNone) &&
    decide ((p.ins.map (·.binder)).filterMap id).Nodup

/-! ## 表示 -/

partial def Form.show (ops : Ops) (names : List String) (showT : Term → String) : Form → String
  | .tt => "⊤"
  | .ff => "⊥"
  | .mem t T => s!"{showT t} ∈ {showT T}"
  | .inh T => showT T
  | .and a b => s!"{paren a} ∧ {match b with | .and .. => Form.show ops names showT b | _ => paren b}"
  | .or a b => s!"{paren a} ∨ {match b with | .or .. => Form.show ops names showT b | _ => paren b}"
  | .imp .tt b => Form.show ops names showT b
  | .imp a b => s!"{paren a} → {Form.show ops names showT b}"
  | .all v a => quant "∀" [v] a
  | .ex v a => quant "∃" [v] a
where
  nm (v : Nat) : String := names.getD v s!"_{v}"
  paren (f : Form) : String := match f with
    | .mem .. | .inh _ | .tt | .ff => Form.show ops names showT f
    | _ => s!"({Form.show ops names showT f})"
  quant (q : String) (vs : List Nat) : Form → String
    | .all v a => if q == "∀" then quant q (vs ++ [v]) a else s!"{q} {" ".intercalate (vs.map nm)}. {Form.show ops names showT (.all v a)}"
    | .ex v a => if q == "∃" then quant q (vs ++ [v]) a else s!"{q} {" ".intercalate (vs.map nm)}. {Form.show ops names showT (.ex v a)}"
    | a => s!"{q} {" ".intercalate (vs.map nm)}. {Form.show ops names showT a}"

end UDep.Sem
