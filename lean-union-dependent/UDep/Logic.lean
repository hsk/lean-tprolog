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
  /-- 値 `t` は述語の型 `pt` の証明である（`t ⊩ φ`。`φ` は `pt` を写した論理式）。`b` は `pt` の中で
  `t` を指す名前。述語の型の入力の仮定に使う（実現可能性の読み）。 -/
  | real (t : Term) (b : Nat) (pt : PredTy)
  deriving Inhabited

/-- 変数 `v` の値を `x` にした写し。 -/
def update (σ : Nat → Term) (v : Nat) (x : Term) : Nat → Term := fun u => if u = v then x else σ u

/-- 論理式の真偽。量化子は閉じた項の上を動く。`t ⊩ φ` だけがプログラム `P` を見る
（`t` は `P` の中で証明になっている述語）。 -/
def Holds (env : Env) (P : Prolog.Program) : Form → (Nat → Term) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .mem t T, σ => Mem env (t.sub σ) (T.sub σ)
  | .inh T, σ => ∃ d, Mem env d (T.sub σ)
  | .and a b, σ => Holds env P a σ ∧ Holds env P b σ
  | .or a b, σ => Holds env P a σ ∨ Holds env P b σ
  | .imp a b, σ => Holds env P a σ → Holds env P b σ
  | .all v a, σ => ∀ x, closed x → Holds env P a (update σ v x)
  | .ex v a, σ => ∃ x, closed x ∧ Holds env P a (update σ v x)
  | .real t b pt, σ => PredOK env P (t.sub σ) b pt σ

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
  p.implTypes.flatMap Term.vars ++ (p.ins ++ p.outs).flatMap argVars
where
  /-- 引数の型の変数。述語の型なら、外の変数だけ（局所の変数と中の名前は `⊩` の中で束縛する）。 -/
  argVars (a : Arg) : List Nat := match predTy? a.ty with
    | some pt => predOuter pt
    | none => a.ty.vars

/-- 名前 `b` は、ほかのどこにも出てこない（`∀ b. b ∈ A → ..` を `A → ..` と読める）。 -/
def unusedB (p : Sig) (b : Nat) : Bool := !(sigTyVars p).contains b && !p.impl.contains b

/-- 開く深さ。 -/
def formFuel : Nat := 64

/-- 入力の名前 `b` を「どの」で束縛する: 型に出てくるか、述語の型の入力の名前。 -/
def boundB (p : Sig) (a : Arg) (b : Nat) : Bool := !unusedB p b || (predTy? a.ty).isSome

/-- 入力の仮定: 名前が型に出てくれば `b ∈ A`、出てこなければ `A`（`A` に入る値がある）。
述語の型の入力 `F : (A -> B)` は `F ⊩ (A → B)`（`F` は `A → B` の証明）。 -/
def inHyp (p : Sig) (a : Arg) : Form :=
  match predTy? a.ty with
  | some pt => match a.binder with
    | some b => .real (.var b) b pt
    | none => .tt
  | none => match a.binder with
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
  let inB := p.ins.filterMap fun a => a.binder.bind fun b => if boundB p a b then some b else none
  (p.impl ++ inB ++ sigTyVars p).eraseDups.filter (!outB.contains ·)

/-- 述語の型を論理式に写す: `∀ 変数. 暗黙の引数と入力の仮定 → ∃ 出力の名前. 出力の結論`。
`ex` の変数は外で束縛されているので、「どの」で束縛しない。 -/
def formOfEx (ex : List Nat) (p : Sig) : Form :=
  allN ((allVars p).filter (!ex.contains ·))
    (.imp (conj ((p.impl.zip p.implTypes).map (fun (v, A) => memF formFuel (.var v) A) ++ p.ins.map (inHyp p)))
      (exN (outEx p) (conj (p.outs.map (outConc p)))))

def formOf (p : Sig) : Form := formOfEx [] p

/-- 述語の型 `pt` を、名前のない述語の型として読む（`call[F, ..]` の `F` を除いたもの）。 -/
def ptSig (pt : PredTy) : Sig := { predSig 0 pt with impl := [], implTypes := [] }

/-- 述語の型 `pt`（`F ⊩ φ` の `φ`）を論理式に写す。外の変数は束縛しない。 -/
def ptForm (pt : PredTy) : Form := formOfEx (predOuter pt) (ptSig pt)

/-- 入力の名前が重ならず、出力に述語の型がない。論理式として読める述語。 -/
def logSigB (p : Sig) : Bool :=
  p.outs.all (fun a => (predTy? a.ty).isNone) &&
    decide ((p.ins.map (·.binder)).filterMap id).Nodup

/-- `F ⊩ φ` から `φ` を読める述語の型: 名前 `b` が型に出てこず、入力の名前は局所の変数で、
論理式として読める。読み込んだプログラムでは成り立つ（テストで確かめる）。 -/
def realReadyB (b : Nat) (pt : PredTy) : Bool :=
  !(ptVars pt).contains b &&
    (ptSig pt).ins.all (fun a => a.binder.all (!(predOuter pt).contains ·)) &&
    logSigB (ptSig pt)

/-- 論理式に出てくる `F ⊩ φ`（`φ` の中の入れ子も）。テストで `realReadyB` を確かめる。 -/
partial def Form.reals : Form → List (Nat × PredTy)
  | .and a b | .or a b | .imp a b => a.reals ++ b.reals
  | .all _ a | .ex _ a => a.reals
  | .real _ b pt => (b, pt) :: (ptForm pt).reals
  | _ => []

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
  | .real t _ pt => s!"{match t with | .var v => nm v | _ => showT t} ⊩ ({Form.show ops names showT (ptForm pt)})"
where
  nm (v : Nat) : String := match names[v]? with
    | some n => if n == "" || n == "_" then s!"_{v}" else n
    | none => s!"_{v}"
  paren (f : Form) : String := match f with
    | .mem .. | .inh _ | .tt | .ff | .real .. => Form.show ops names showT f
    | _ => s!"({Form.show ops names showT f})"
  quant (q : String) (vs : List Nat) : Form → String
    | .all v a => if q == "∀" then quant q (vs ++ [v]) a else s!"{q} {" ".intercalate (vs.map nm)}. {Form.show ops names showT (.all v a)}"
    | .ex v a => if q == "∃" then quant q (vs ++ [v]) a else s!"{q} {" ".intercalate (vs.map nm)}. {Form.show ops names showT (.ex v a)}"
    | a => s!"{q} {" ".intercalate (vs.map nm)}. {Form.show ops names showT a}"

end UDep.Sem
