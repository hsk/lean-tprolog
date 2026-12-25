import PrologMercury.Desugar
import Std.Data.HashMap

/-!
# 手続きの形

値、照らし合わせる形、式、命令、節、手続き。作るのは `Compile.lean`、2 つの節が両立しないことの判定は `Disjoint.lean`。
-/
namespace PrologMercury

/-! ## 値 -/

/-- 変数を含まない項。`f` は名前と引数の数の組の番号。 -/
inductive V where
  | mk (f : Nat) (args : Array V)
  | int (n : Int)
  deriving Inhabited

partial def V.beq : V → V → Bool
  | .mk f as, .mk g bs => f == g && as.size == bs.size && Id.run do
    for i in [0:as.size] do
      if !(as[i]!.beq bs[i]!) then return false
    return true
  | .int m, .int n => m == n
  | _, _ => false

/-! ## 手続きの中身 -/

/-- 入力の値を照らし合わせる形。 -/
inductive Pat where
  /-- 初めて出てきた変数: 値を置く。 -/
  | bind (r : Nat)
  /-- 決まっている変数: 等しいかを調べる。 -/
  | test (r : Nat)
  | fn (f : Nat) (ps : Array Pat)
  | int (n : Int)
  deriving Inhabited

/-- 値を作る式。 -/
inductive Exp where
  | reg (r : Nat)
  | const (v : V)
  | fn (f : Nat) (es : Array Exp)
  deriving Inhabited

/-! ### 等しさの判定（`Disjoint.lean` の検査器が使う。配列の入れ子は `deriving` できない） -/

mutual
def V.dec : (a b : V) → Decidable (a = b)
  | .mk f ⟨as⟩, .mk g ⟨bs⟩ =>
    match decEq f g, V.decs as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .int a, .int b => match decEq a b with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .mk .., .int _ => .isFalse nofun
  | .int _, .mk .. => .isFalse nofun
def V.decs : (a b : List V) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | a :: as, b :: bs =>
    match V.dec a b, V.decs as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq V := V.dec

mutual
def Pat.dec : (a b : Pat) → Decidable (a = b)
  | .fn f ⟨as⟩, .fn g ⟨bs⟩ =>
    match decEq f g, Pat.decs as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .bind a, .bind b => match decEq a b with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .test a, .test b => match decEq a b with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .int a, .int b => match decEq a b with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .fn .., .bind _ => .isFalse nofun
  | .fn .., .test _ => .isFalse nofun
  | .fn .., .int _ => .isFalse nofun
  | .bind _, .fn .. => .isFalse nofun
  | .bind _, .test _ => .isFalse nofun
  | .bind _, .int _ => .isFalse nofun
  | .test _, .fn .. => .isFalse nofun
  | .test _, .bind _ => .isFalse nofun
  | .test _, .int _ => .isFalse nofun
  | .int _, .fn .. => .isFalse nofun
  | .int _, .bind _ => .isFalse nofun
  | .int _, .test _ => .isFalse nofun
def Pat.decs : (a b : List Pat) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | a :: as, b :: bs =>
    match Pat.dec a b, Pat.decs as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq Pat := Pat.dec

mutual
def Exp.dec : (a b : Exp) → Decidable (a = b)
  | .fn f ⟨as⟩, .fn g ⟨bs⟩ =>
    match decEq f g, Exp.decs as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .reg a, .reg b => match decEq a b with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .const a, .const b => match decEq a b with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .fn .., .reg _ => .isFalse nofun
  | .fn .., .const _ => .isFalse nofun
  | .reg _, .fn .. => .isFalse nofun
  | .reg _, .const _ => .isFalse nofun
  | .const _, .fn .. => .isFalse nofun
  | .const _, .reg _ => .isFalse nofun
def Exp.decs : (a b : List Exp) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | a :: as, b :: bs =>
    match Exp.dec a b, Exp.decs as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq Exp := Exp.dec

/-- 整数の式（`is` と比較）。レジスタの値が整数でなければ、実行を打ち切って別の実行系でやり直す
（エラーの出し方と、`X = 1 + 2, Y is X` のような式の入った値は、速い版に任せる）。 -/
inductive AExp where
  | num (n : Int)
  | reg (r : Nat)
  | neg (a : AExp)
  | bin (op : AOp) (a b : AExp)
  deriving DecidableEq, Inhabited

inductive Instr where
  /-- 手続き `p` を入力 `ins` で呼び、出力を `outs` と照らし合わせる。 -/
  | call (p : Nat) (ins : Array Exp) (outs : Array Pat)
  /-- `e` の値を `p` と照らし合わせる（`=`）。 -/
  | eq (e : Exp) (p : Pat)
  | neq (a b : Exp)
  | fail
  /-- `is`: 式の値を形と照らし合わせる。 -/
  | arith (e : AExp) (p : Pat)
  | cmp (op : COp) (a b : AExp)
  /-- 値が整数か（`integer`）、数でない名前か（`atom`）。 -/
  | isInt (e : Exp)
  | isAtom (e : Exp)
  /-- `!`: この節に決める。 -/
  | cut
  deriving DecidableEq, Inhabited

/-- 節を 1 つのモードに翻訳したもの。 -/
structure Code where
  nregs : Nat
  /-- 入力の番号（入力だけを数える）と形。 -/
  head : Array (Nat × Pat)
  body : Array Instr
  outs : Array Exp
  /-- 前の節 `i` と、頭と最初の呼び出しが同じ（変数の名前を除いて）。その結果を使い回せる。 -/
  share : Option Nat := none
  deriving Inhabited

structure Proc where
  key : String
  /-- 捨てない位置ごとの、入力か。 -/
  mode : Array Bool
  /-- 引数の位置ごとの、捨てる出力か（使わない出力は作らない。Mercury の unused output elimination）。
  捨てる位置は `mode` にも入れない（手続きの引数から除く）。空なら捨てる位置はない。 -/
  dead : Array Bool := #[]
  clauses : Array Code := #[]
  /-- 索引に使う入力の番号。 -/
  idxArg : Option Nat := none
  index : Std.HashMap Nat (Array Nat) := {}
  /-- 索引の入力が、どの名前でも試す節。 -/
  dflt : Array Nat := #[]
  all : Array Nat := #[]
  /-- 答えが高々 1 つ。 -/
  amo : Bool := false
  /-- 節の入力の頭の形が互いに重ならない（頭が合った節だけを試せばよい）。 -/
  excl : Bool := false
  /-- どの 2 つの節も、両方が成功することはない（呼ぶ手続きの答えが高々 1 つなら）。 -/
  pairsOK : Bool := false
  /-- 出力のない手続きで、答えは高々 1 つと見込む。成功しても残りの節を試し、2 つ目の成功があれば打ち切る
  （`Spec.lean`。C の版だけ）。 -/
  uniq : Bool := false
  /-- 1 つ目の答えだけを返す版（`firstOnly`）。 -/
  first : Bool := false
  /-- 使えない理由。 -/
  bad : Option String := none
  callees : Array Nat := #[]
  deriving Inhabited

end PrologMercury
