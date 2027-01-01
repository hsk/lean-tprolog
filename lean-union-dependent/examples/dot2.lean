/-
DOT を、規則で書いて動かす 2: 見えなくなる名前を、型から消す（`dot2.mf` の Lean 版）

`dot.lean` と違う所は、「名前を消す」（`avoid` とその定理）、`synth` の `bind`、最後の例だけ。
- `dot.lean` は、`val n = ..; n.zero` の型が `n.Rep` になると、`n` が外から見えないので断っていた。
  ここでは、`n.Rep` を上限に置き換えてから外に出す（Scala 3 の `TypeOps.avoid` と同じ考え方）。
- 消した型が元の型の上にあること（`avoid_sound`）と、名前が残っていないこと（`avoid_lacks`）を証明した。
- まだ完全ではない。論文の規則で導けるのに、どんな手数でも断る部分型の例が `gap`（Scala 3 も断る）。

もと: Amin, Grütter, Odersky, Rompf, Stucki, The Essence of Dependent Object Types（WadlerFest 2016）
要点: オブジェクトは、値だけでなく型もメンバーに持つ。`x.A` は「x の中の型 A」で、型が値の名前に依存する。

`dot.mf` との対応:
- 型と式は、マクロ `ty%( .. )` と `scala%( .. )` で、ほぼ Scala 3 のまま書ける。
  DOT では途中の値にすべて名前を付けるが、それは `Src.toTm` が自動でする。
- 論文の規則は、帰納的な命題 `Sub`、`HasType`、`DefsHave`。
- 検査する規則の代わりに、手数を渡す関数 `sub`、`synth`、`check`、`checkDefs` を書いた。
  通れば論文の規則でも型が付く（`check_sound`）。付く型のすべてを見つけるわけではない。
- 計算は、環境を使う大ステップ `Eval` と、同じことをする関数 `eval`。一致することを証明した
  （`eval_sound`、`eval_complete`）。答えが 1 つに決まること（`Eval.unique`）も出る。
- DOT そのものの型の安全性は、ここでは証明していない（論文に Coq の証明がある）。
- 論文と変えた所は `dot.mf` の冒頭と同じ（数を足した、大ステップにした、名前の付け替え）。

確かめ方: `lake env lean examples/dot2.lean`（何も出なければ、すべて通っている）
-/
namespace DOT2

/-! ## 構文 -/

inductive Ty
  | any | nothing | int
  /-- `x.A` -/
  | sel (x A : String)
  /-- `{ val a: T }` -/
  | fld (a : String) (T : Ty)
  /-- `{ type A >: S <: U }` -/
  | mem (A : String) (S U : Ty)
  | and (S T : Ty)
  /-- `{ z => T }`。`T` の中で、自分を `z` と呼べる -/
  | self (z : String) (T : Ty)
  /-- `(z: S) => T`。`T` に `z` が出てよい（依存型） -/
  | all (z : String) (S T : Ty)
  deriving DecidableEq, Repr

mutual
/-- 項。途中の値には、すべて名前が付いている -/
inductive Tm
  | var (x : String) | lit (n : Nat) | suc (x : String)
  | sel (x a : String) | app (x y : String)
  | lam (x : String) (S : Ty) (t : Tm)
  | obj (x : String) (T : Ty) (ds : Defs)
  | bind (x : String) (t u : Tm)

inductive Defs
  | fld (a : String) (t : Tm)
  | typ (A : String) (T : Ty)
  | and (d₁ d₂ : Defs)
end

/-! ### Scala の記法 -/

mutual
/-- 名前を付ける前の項 -/
inductive Src
  | var (x : String) | lit (n : Nat) | suc (e : Src)
  | sel (e : Src) (a : String) | app (e₁ e₂ : Src)
  | lam (x : String) (S : Ty) (e : Src)
  | obj (x : String) (T : Ty) (ds : SrcDefs)
  | bind (x : String) (e₁ e₂ : Src)

inductive SrcDefs
  | fld (a : String) (e : Src)
  | typ (A : String) (T : Ty)
  | and (d₁ d₂ : SrcDefs)
end

def binds (bs : List (String × Tm)) (t : Tm) : Tm := bs.foldr (fun (x, e) t => .bind x e t) t

/-- 変数ならそのまま、ほかなら新しい名前 `$n` を付ける -/
def atom (r : List (String × Tm) × Tm × Nat) : List (String × Tm) × String × Nat :=
  match r with
  | (bs, .var x, n) => (bs, x, n)
  | (bs, t, n) => let x := "$" ++ toString n; (bs ++ [(x, t)], x, n + 1)

mutual
/-- 途中の値に名前を付ける。`n` は次の新しい名前の番号 -/
def Src.norm : Src → Nat → List (String × Tm) × Tm × Nat
  | .var x, n => ([], .var x, n)
  | .lit k, n => ([], .lit k, n)
  | .suc e, n => let (bs, x, n) := atom (e.norm n); (bs, .suc x, n)
  | .sel e a, n => let (bs, x, n) := atom (e.norm n); (bs, .sel x a, n)
  | .app e₁ e₂, n =>
    let (bs₁, x, n) := atom (e₁.norm n)
    let (bs₂, y, n) := atom (e₂.norm n)
    (bs₁ ++ bs₂, .app x y, n)
  | .lam x S e, n => let (bs, t, n) := e.norm n; ([], .lam x S (binds bs t), n)
  -- オブジェクトには、いつも名前を付ける（自分を指す型 `{ z => T }` を開けるのは、名前がある時だけなので）
  | .obj x T ds, n =>
    let (ds, n) := ds.norm n
    let y := "$" ++ toString n
    ([(y, .obj x T ds)], .var y, n + 1)
  | .bind x e₁ e₂, n =>
    let (bs₁, t₁, n) := e₁.norm n
    let (bs₂, t₂, n) := e₂.norm n
    (bs₁ ++ (x, t₁) :: bs₂, t₂, n)

def SrcDefs.norm : SrcDefs → Nat → Defs × Nat
  | .fld a e, n => let (bs, t, n) := e.norm n; (.fld a (binds bs t), n)
  | .typ A T, n => (.typ A T, n)
  | .and d₁ d₂, n =>
    let (d₁, n) := d₁.norm n
    let (d₂, n) := d₂.norm n
    (.and d₁ d₂, n)
end

def Src.toTm (e : Src) : Tm := let (bs, t, _) := e.norm 0; binds bs t

declare_syntax_cat dty
declare_syntax_cat dmem
declare_syntax_cat dtm
declare_syntax_cat ddef
syntax:max ident : dty                                              -- Any、Nothing、Int、x.A
syntax:max "(" dty ")" : dty
syntax:35 dty:36 " & " dty:35 : dty
syntax:20 "(" ident ":" dty ")" " => " dty:20 : dty
syntax:max "{" dmem* "}" : dty
syntax:max "{" ident " => " dmem* "}" : dty
syntax "type " ident (" >: " dty:36)? (" <: " dty:36)? : dmem
syntax "type " ident " = " dty:36 : dmem
syntax "val " ident ": " dty : dmem
syntax "def " ident "(" ident ": " dty ")" ": " dty : dmem
syntax:max num : dtm
syntax:max ident : dtm
syntax:max "(" dtm ")" : dtm
syntax:max dtm:max "." ident : dtm
syntax:max dtm:max "(" dtm ")" : dtm
syntax:65 dtm:65 " + " num : dtm
syntax:20 "(" ident ": " dty ")" " => " dtm:20 : dtm
syntax:max "new " "{" ident " => " ddef* "}" : dtm
syntax:10 "val " ident " = " dtm:20 "; " dtm:10 : dtm
syntax "type " ident " = " dty:36 : ddef
syntax "val " ident ": " dty " = " dtm:20 : ddef
syntax "def " ident "(" ident ": " dty ")" ": " dty " = " dtm:20 : ddef
/-- Scala の記法で書いた型 -/
syntax "ty%(" dty ")" : term
/-- Scala の記法で書いた項 -/
syntax "scala%(" dtm ")" : term
syntax "src%(" dtm ")" : term

/-- 名前を `.` で分ける -/
def parts : Lean.Name → List String
  | .str p s => parts p ++ [s]
  | _ => []

open Lean in
def strOf (x : Ident) : Term := quote (x.getId.toString)

open Lean in
/-- `f` でつなぐ -/
def joinWith (f : Name) (ts : Array Term) : MacroM Term := do
  let some t := ts.back? | Macro.throwError "メンバーがありません"
  ts.pop.foldrM (fun a b => `($(mkIdent f) $a $b)) t

open Lean in
def memTy : TSyntax `dmem → MacroM Term
  | `(dmem| type $A:ident = $T:dty) => `(Ty.mem $(strOf A) ty%($T) ty%($T))
  | `(dmem| type $A:ident $[>: $S:dty]? $[<: $U:dty]?) => do
    let S ← match S with | some S => `(ty%($S)) | none => `(Ty.nothing)
    let U ← match U with | some U => `(ty%($U)) | none => `(Ty.any)
    `(Ty.mem $(strOf A) $S $U)
  | `(dmem| val $a:ident : $T:dty) => `(Ty.fld $(strOf a) ty%($T))
  | `(dmem| def $f:ident($x:ident : $S:dty) : $T:dty) => `(Ty.fld $(strOf f) (Ty.all $(strOf x) ty%($S) ty%($T)))
  | _ => Macro.throwUnsupported

open Lean in
macro_rules
  | `(ty%($x:ident)) => match parts x.getId with
    | ["Any"] => `(Ty.any)
    | ["Nothing"] => `(Ty.nothing)
    | ["Int"] => `(Ty.int)
    | [x, A] => `(Ty.sel $(quote x) $(quote A))
    | [T] => `(($(mkIdent (.mkSimple T)) : Ty))          -- Lean で名前を付けた型
    | _ => Macro.throwError "型の道は x.A だけです"
  | `(ty%(($T:dty))) => `(ty%($T))
  | `(ty%($S:dty & $T:dty)) => `(Ty.and ty%($S) ty%($T))
  | `(ty%(($x:ident : $S:dty) => $T:dty)) => `(Ty.all $(strOf x) ty%($S) ty%($T))
  | `(ty%({ $ms:dmem* })) => do joinWith ``Ty.and (← ms.mapM memTy)
  | `(ty%({ $z:ident => $ms:dmem* })) => do `(Ty.self $(strOf z) $(← joinWith ``Ty.and (← ms.mapM memTy)))

open Lean in
/-- 定義から、型と、項の定義を作る -/
def defOf : TSyntax `ddef → MacroM (Term × Term)
  | `(ddef| type $A:ident = $T:dty) => do
    return (← `(Ty.mem $(strOf A) ty%($T) ty%($T)), ← `(SrcDefs.typ $(strOf A) ty%($T)))
  | `(ddef| val $a:ident : $T:dty = $e:dtm) => do
    return (← `(Ty.fld $(strOf a) ty%($T)), ← `(SrcDefs.fld $(strOf a) src%($e)))
  | `(ddef| def $f:ident($x:ident : $S:dty) : $T:dty = $e:dtm) => do
    return (← `(Ty.fld $(strOf f) (Ty.all $(strOf x) ty%($S) ty%($T))),
      ← `(SrcDefs.fld $(strOf f) (Src.lam $(strOf x) ty%($S) src%($e))))
  | _ => Macro.throwUnsupported

open Lean in
/-- 続けてメンバーを読む -/
def selAll (e : Term) (fs : List String) : MacroM Term :=
  fs.foldlM (fun e f => `(Src.sel $e $(quote f))) e

open Lean in
/-- `e + n` は、suc のくり返し -/
def sucAll (e : Term) : Nat → MacroM Term
  | 0 => pure e
  | n + 1 => do `(Src.suc $(← sucAll e n))

open Lean in
macro_rules
  | `(scala%($e:dtm)) => `(Src.toTm src%($e))
  | `(src%($n:num)) => `(Src.lit $n)
  | `(src%($x:ident)) => match parts x.getId with
    | [] => Macro.throwUnsupported
    | a :: fs => do selAll (← `(Src.var $(quote a))) fs
  | `(src%(($e:dtm))) => `(src%($e))
  | `(src%($e:dtm.$a:ident)) => do
    selAll (← `(src%($e))) (parts a.getId)
  | `(src%($e₁:dtm($e₂:dtm))) => `(Src.app src%($e₁) src%($e₂))
  | `(src%($e:dtm + $n:num)) => do
    sucAll (← `(src%($e))) n.getNat
  | `(src%(($x:ident : $S:dty) => $e:dtm)) => `(Src.lam $(strOf x) ty%($S) src%($e))
  | `(src%(new { $z:ident => $ds:ddef* })) => do
    let ds ← ds.mapM defOf
    `(Src.obj $(strOf z) $(← joinWith ``Ty.and (ds.map (·.1))) $(← joinWith ``SrcDefs.and (ds.map (·.2))))
  | `(src%(val $x:ident = $e₁:dtm; $e₂:dtm)) => `(Src.bind $(strOf x) src%($e₁) src%($e₂))

/-! ## 名前 -/

/-- 型環境。新しい変数が先頭 -/
abbrev Ctx := List (String × Ty)

def fresh (Γ : Ctx) (x : String) : Bool := Γ.all (·.1 ≠ x)

/-- `T` に `x` が出てこない -/
def Ty.lacks (x : String) : Ty → Bool
  | .any | .nothing | .int => true
  | .sel y _ => x ≠ y
  | .fld _ T => T.lacks x
  | .mem _ S U => S.lacks x && U.lacks x
  | .and S T => S.lacks x && T.lacks x
  | .self z T => x ≠ z && T.lacks x
  | .all z S T => x ≠ z && S.lacks x && T.lacks x

/-- `T` の中の `x` を `y` に替える。束縛の名前とぶつかる時は `none`（型が付かないだけで、間違いにはならない） -/
def Ty.rename (x y : String) : Ty → Option Ty
  | .any => some .any
  | .nothing => some .nothing
  | .int => some .int
  | .sel z A => some (.sel (if z = x then y else z) A)
  | .fld a T => return .fld a (← T.rename x y)
  | .mem A S U => return .mem A (← S.rename x y) (← U.rename x y)
  | .and S T => return .and (← S.rename x y) (← T.rename x y)
  | .self z T => if z = x then some (.self z T) else if z = y then none else return .self z (← T.rename x y)
  | .all z S T =>
    if z = x then return .all z (← S.rename x y) T
    else if z = y then none else return .all z (← S.rename x y) (← T.rename x y)

def Defs.names : Defs → List (Bool × String)
  | .fld a _ => [(true, a)]
  | .typ A _ => [(false, A)]
  | .and d₁ d₂ => d₁.names ++ d₂.names

/-- 定義の名前が重ならない -/
def disjoint (d₁ d₂ : Defs) : Bool := d₁.names.all fun x => !d₂.names.contains x

/-! ## 論文の規則 -/

section
set_option hygiene false
notation:36 Γ:37 " ⊢ " S:51 " <: " T:51 => Sub Γ S T
notation:36 Γ:37 " ⊢ " t:51 " ∈ " T:51 => HasType Γ t T
notation:36 Γ:37 " ⊢ " d:51 " ∈ᵈ " T:51 => DefsHave Γ d T
notation:36 H:37 " ⊢ " t:51 " ⇓ " v:51 => Eval H t v
end

mutual
/-- `Γ ⊢ S <: T`: `S` は `T` の部分型 -/
inductive Sub : Ctx → Ty → Ty → Prop
  | top :
      ----------------------------------
      Γ ⊢ T <: .any
  | bot :
      ----------------------------------
      Γ ⊢ .nothing <: T
  | refl :
      ----------------------------------
      Γ ⊢ T <: T
  | trans :
      Γ ⊢ S <: T → Γ ⊢ T <: U →
      ----------------------------------
      Γ ⊢ S <: U
  | and₁ :
      ----------------------------------
      Γ ⊢ .and S T <: S
  | and₂ :
      ----------------------------------
      Γ ⊢ .and S T <: T
  | and :
      Γ ⊢ S <: T → Γ ⊢ S <: U →
      ----------------------------------
      Γ ⊢ S <: .and T U
  | fld :
      Γ ⊢ S <: T →
      ----------------------------------
      Γ ⊢ .fld a S <: .fld a T
  | mem :
      Γ ⊢ S₂ <: S₁ → Γ ⊢ U₁ <: U₂ →
      ----------------------------------
      Γ ⊢ .mem A S₁ U₁ <: .mem A S₂ U₂
  /-- 型のメンバーは、下限と上限の間にある -/
  | low :
      Γ ⊢ .var x ∈ .mem A S U →
      ----------------------------------
      Γ ⊢ S <: .sel x A
  | high :
      Γ ⊢ .var x ∈ .mem A S U →
      ----------------------------------
      Γ ⊢ .sel x A <: U
  | all :
      fresh Γ x → T₂.rename y x = some T₃ → Γ ⊢ S₂ <: S₁ → (x, S₂) :: Γ ⊢ T₁ <: T₃ →
      ----------------------------------
      Γ ⊢ .all x S₁ T₁ <: .all y S₂ T₂

/-- `Γ ⊢ t ∈ T`: 項 `t` は型 `T` を持つ -/
inductive HasType : Ctx → Tm → Ty → Prop
  | var :
      Γ.lookup x = some T →
      ----------------------------------
      Γ ⊢ .var x ∈ T
  | lam :
      fresh Γ x → (x, S) :: Γ ⊢ t ∈ T →
      ----------------------------------
      Γ ⊢ .lam x S t ∈ .all x S T
  /-- 結果の型には、引数の名前が入る（依存型） -/
  | app :
      Γ ⊢ .var x ∈ .all z S T → Γ ⊢ .var y ∈ S → T.rename z y = some T' →
      ----------------------------------
      Γ ⊢ .app x y ∈ T'
  | obj :
      fresh Γ x → (x, T) :: Γ ⊢ ds ∈ᵈ T →
      ----------------------------------
      Γ ⊢ .obj x T ds ∈ .self x T
  | sel :
      Γ ⊢ .var x ∈ .fld a T →
      ----------------------------------
      Γ ⊢ .sel x a ∈ T
  | bind :
      fresh Γ x → Γ ⊢ t ∈ T → (x, T) :: Γ ⊢ u ∈ U → U.lacks x →
      ----------------------------------
      Γ ⊢ .bind x t u ∈ U
  /-- `x` に付いた型なので、自分の名前 `z` を `x` と読み替えてよい -/
  | recI :
      T.rename z x = some T' → Γ ⊢ .var x ∈ T' →
      ----------------------------------
      Γ ⊢ .var x ∈ .self z T
  | recE :
      Γ ⊢ .var x ∈ .self z T → T.rename z x = some T' →
      ----------------------------------
      Γ ⊢ .var x ∈ T'
  | and :
      Γ ⊢ .var x ∈ S → Γ ⊢ .var x ∈ T →
      ----------------------------------
      Γ ⊢ .var x ∈ .and S T
  | sub :
      Γ ⊢ t ∈ S → Γ ⊢ S <: T →
      ----------------------------------
      Γ ⊢ t ∈ T
  | lit :
      ----------------------------------
      Γ ⊢ .lit n ∈ .int
  | suc :
      Γ ⊢ .var x ∈ .int →
      ----------------------------------
      Γ ⊢ .suc x ∈ .int

/-- `Γ ⊢ ds ∈ᵈ T`: 定義の並び `ds` は、型 `T` のとおり -/
inductive DefsHave : Ctx → Defs → Ty → Prop
  | fld :
      Γ ⊢ t ∈ T →
      ----------------------------------
      Γ ⊢ .fld a t ∈ᵈ .fld a T
  | typ :
      ----------------------------------
      Γ ⊢ .typ A T ∈ᵈ .mem A T T
  | and :
      Γ ⊢ d₁ ∈ᵈ T₁ → Γ ⊢ d₂ ∈ᵈ T₂ → disjoint d₁ d₂ →
      ----------------------------------
      Γ ⊢ .and d₁ d₂ ∈ᵈ .and T₁ T₂
end

/-! ## 検査する関数（`n` は手数） -/

/-- `x` が `S` を持つ時に、`x` が持つと分かる型の一覧（∧ をほどき、自分を指す型を開き、`y.A` を上限に替える） -/
def views (Γ : Ctx) : Nat → String → Ty → List Ty
  | 0, _, S => [S]
  | n + 1, x, S => S :: match S with
    | .and S T => views Γ n x S ++ views Γ n x T
    | .self z T => match T.rename z x with
      | some T' => views Γ n x T'
      | none => []
    | .sel y A => match Γ.lookup y with
      | some T => (views Γ n y T).flatMap fun
        | .mem B _ U => if B = A then views Γ n x U else []
        | _ => []
      | none => []
    | _ => []

/-- 変数の型から分かる型の一覧 -/
def typesOf (Γ : Ctx) (n : Nat) (x : String) : List Ty :=
  match Γ.lookup x with
  | some T => views Γ n x T
  | none => []

/-- `x.A` の下限と上限 -/
def bounds (Γ : Ctx) (n : Nat) (x A : String) : List (Ty × Ty) :=
  (typesOf Γ n x).filterMap fun
    | .mem B S U => if B = A then some (S, U) else none
    | _ => none

def sub : Nat → Ctx → Ty → Ty → Bool
  | 0, _, S, T => S = T
  | n + 1, Γ, S, T => S = T || T = .any || S = .nothing ||
    (match S, T with
      | .fld a S, .fld b T => a = b && sub n Γ S T
      | .mem A S₁ U₁, .mem B S₂ U₂ => A = B && sub n Γ S₂ S₁ && sub n Γ U₁ U₂
      | .all x S₁ T₁, .all y S₂ T₂ => fresh Γ x && match T₂.rename y x with
        | some T₃ => sub n Γ S₂ S₁ && sub n ((x, S₂) :: Γ) T₁ T₃
        | none => false
      | _, _ => false) ||
    (match T with
      | .and T U => sub n Γ S T && sub n Γ S U
      | .sel x A => (bounds Γ n x A).any fun b => sub n Γ S b.1
      | _ => false) ||
    (match S with
      | .and S₁ S₂ => sub n Γ S₁ T || sub n Γ S₂ T
      | .sel x A => (bounds Γ n x A).any fun b => sub n Γ b.2 T
      | _ => false)

/-- 変数が型に合うか -/
def checkVar : Nat → Ctx → String → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, x, T => (typesOf Γ n x).any (fun S => sub n Γ S T) || match T with
    | .and S T => checkVar n Γ x S && checkVar n Γ x T
    | .self z T => match T.rename z x with
      | some T' => checkVar n Γ x T'
      | none => false
    | _ => false

/-- `x` の出てこない型に直す。`up` なら上に広げ、そうでなければ下に狭める。
`Γ` には `x` の型も入っている。関数の引数と型のメンバーの下限では、向きが逆になる -/
def avoid : Bool → Nat → Ctx → String → Ty → Option Ty
  | _, 0, _, x, T => if T.lacks x then some T else none
  | up, n + 1, Γ, x, T => if T.lacks x then some T else match T with
    | .sel y A => (bounds Γ n y A).findSome? fun b => avoid up n Γ x (if up then b.2 else b.1)
    | .fld a T => (avoid up n Γ x T).map (.fld a)
    | .mem A S U => match avoid (!up) n Γ x S, avoid up n Γ x U with
      | some S', some U' => some (.mem A S' U')
      | _, _ => none
    | .and S T => match avoid up n Γ x S, avoid up n Γ x T with
      | some S', some T' => some (.and S' T')
      | _, _ => none
    | .self _ _ => some (if up then .any else .nothing)
    | .all z S T => if x ≠ z && fresh Γ z then match avoid (!up) n Γ x S with
        | some S' => match avoid up n ((z, if up then S' else S) :: Γ) x T with
          | some T' => if (if up then T' else T).rename z z = some (if up then T' else T) then some (.all z S' T') else none
          | none => none
        | none => none
      else none
    | _ => none

mutual
/-- 型を求める -/
def synth : Nat → Ctx → Tm → Option Ty
  | 0, _, _ => none
  | n + 1, Γ, t => match t with
    | .var x => Γ.lookup x
    | .lit _ => some .int
    | .suc x => if checkVar n Γ x .int then some .int else none
    | .sel x a => (typesOf Γ n x).findSome? fun
      | .fld b T => if b = a then some T else none
      | _ => none
    | .app x y => (typesOf Γ n x).findSome? fun
      | .all z S T => if checkVar n Γ y S then T.rename z y else none
      | _ => none
    | .lam x S t => if fresh Γ x then match synth n ((x, S) :: Γ) t with
        | some T => some (.all x S T)
        | none => none
      else none
    | .obj x T ds => if fresh Γ x && checkDefs n ((x, T) :: Γ) ds T then some (.self x T) else none
    | .bind x t u => if fresh Γ x then match synth n Γ t with
        | some T => match synth n ((x, T) :: Γ) u with
          | some U => avoid true n ((x, T) :: Γ) x U  -- `dot.lean` では、`x` が残っていたら断っていた
          | none => none
        | none => none
      else none

/-- 型に合うかを調べる -/
def check : Nat → Ctx → Tm → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, t, T => (match synth n Γ t with
      | some S => sub n Γ S T
      | none => false) || match t, T with
    | .var x, T => checkVar n Γ x T
    | .lam x S t, .all y S' T => x = y && S = S' && fresh Γ x && check n ((x, S) :: Γ) t T
    | .bind x t u, U => fresh Γ x && U.lacks x && match synth n Γ t with
      | some T => check n ((x, T) :: Γ) u U
      | none => false
    | _, _ => false

def checkDefs : Nat → Ctx → Defs → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, ds, T => match ds, T with
    | .fld a t, .fld b T => a = b && check n Γ t T
    | .typ A S, .mem B T U => A = B && S = T && S = U
    | .and d₁ d₂, .and T₁ T₂ => checkDefs n Γ d₁ T₁ && checkDefs n Γ d₂ T₂ && disjoint d₁ d₂
    | _, _ => false
end

/-! ### 検査を通れば、論文の規則でも型が付く -/

theorem views_sound : ∀ {n x S T}, T ∈ views Γ n x S → Γ ⊢ .var x ∈ S → Γ ⊢ .var x ∈ T
  | 0, _, _, _, h, hs => by simp only [views, List.mem_singleton] at h; exact h ▸ hs
  | n + 1, x, S, T, h, hs => by
    simp only [views, List.mem_cons] at h
    rcases h with rfl | h
    · exact hs
    · cases S <;> simp only [List.not_mem_nil] at h
      case and =>
        rcases List.mem_append.mp h with h | h
        · exact views_sound h (.sub hs .and₁)
        · exact views_sound h (.sub hs .and₂)
      case self =>
        split at h
        · exact views_sound h (.recE hs ‹_›)
        · cases h
      case sel =>
        split at h
        · obtain ⟨M, hM, h'⟩ := List.mem_flatMap.mp h
          split at h'
          · split at h'
            · subst_vars; exact views_sound h' (.sub hs (.high (views_sound hM (.var ‹_›))))
            · cases h'
          · cases h'
        · cases h

theorem typesOf_sound (h : T ∈ typesOf Γ n x) : Γ ⊢ .var x ∈ T := by
  unfold typesOf at h
  split at h
  · exact views_sound h (.var ‹_›)
  · cases h

theorem bounds_sound (h : (S, U) ∈ bounds Γ n x A) : Γ ⊢ .var x ∈ .mem A S U := by
  obtain ⟨M, hM, h⟩ := List.mem_filterMap.mp h
  split at h
  · split at h
    · cases h; subst_vars; exact typesOf_sound hM
    · cases h
  · cases h

theorem sub_sound : ∀ {n Γ S T}, sub n Γ S T → Γ ⊢ S <: T
  | 0, _, _, _, h => by simp only [sub, decide_eq_true_eq] at h; exact h ▸ .refl
  | n + 1, Γ, S, T, h => by
    simp only [sub, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((((rfl | rfl) | rfl) | h) | h) | h
    · exact .refl
    · exact .top
    · exact .bot
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1 ▸ .fld (sub_sound h.2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1 ▸ .mem (sub_sound h.1.2) (sub_sound h.2)
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hx, h⟩ := h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .all hx ‹_› (sub_sound h.1) (sub_sound h.2)
        · cases h
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .and (sub_sound h.1) (sub_sound h.2)
      · obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
        exact .trans (sub_sound h) (.low (bounds_sound hb))
      · cases h
    · split at h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .trans .and₁ (sub_sound h)
        · exact .trans .and₂ (sub_sound h)
      · obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
        exact .trans (.high (bounds_sound hb)) (sub_sound h)
      · cases h

theorem checkVar_sound : ∀ {n T}, checkVar n Γ x T → Γ ⊢ .var x ∈ T
  | 0, _, h => by simp [checkVar] at h
  | n + 1, T, h => by
    simp only [checkVar, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨S, hS, h⟩ := List.any_eq_true.mp h
      exact .sub (typesOf_sound hS) (sub_sound h)
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .and (checkVar_sound h.1) (checkVar_sound h.2)
      · split at h
        · exact .recI ‹_› (checkVar_sound h)
        · cases h
      · cases h

/-- 消した型に、名前は残っていない -/
theorem avoid_lacks : ∀ {n up Γ T T'}, avoid up n Γ x T = some T' → T'.lacks x
  | 0, _, _, _, _, h => by
    simp only [avoid] at h; split at h <;> cases h; assumption
  | n + 1, up, Γ, T, T', h => by
    simp only [avoid] at h
    split at h
    · cases h; assumption
    · split at h
      · obtain ⟨b, _, h⟩ := List.exists_of_findSome?_eq_some h; exact avoid_lacks h
      · obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; have h' := avoid_lacks h'; simpa [Ty.lacks] using h'
      · split at h <;> cases h
        simp [Ty.lacks, avoid_lacks ‹avoid (!up) n Γ x _ = _›, avoid_lacks ‹avoid up n Γ x _ = _›]
      · split at h <;> cases h
        rename_i h₁ h₂; simp [Ty.lacks, avoid_lacks h₁, avoid_lacks h₂]
      · cases h; cases up <;> rfl
      · split at h
        · rename_i hz; split at h
          · rename_i h₁; split at h
            · rename_i h₂; obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.mp h; cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
              simp [Ty.lacks, avoid_lacks h₁, avoid_lacks h₂, hz.1]
            · cases h
          · cases h
        · cases h
      · cases h

/-- 消した型は、元の型の上（下）にある -/
theorem avoid_sound : ∀ {n up Γ T T'}, avoid up n Γ x T = some T' → if up then Γ ⊢ T <: T' else Γ ⊢ T' <: T
  | 0, up, _, _, _, h => by
    simp only [avoid] at h; split at h <;> cases h; cases up <;> exact .refl
  | n + 1, up, Γ, T, T', h => by
    simp only [avoid] at h
    split at h
    · cases h; cases up <;> exact .refl
    · split at h
      · obtain ⟨b, hb, h⟩ := List.exists_of_findSome?_eq_some h
        have hb := bounds_sound hb; have h := avoid_sound h
        cases up
        · exact .trans h (.low hb)
        · exact .trans (.high hb) h
      · obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h
        have h' := avoid_sound h'
        cases up <;> exact .fld h'
      · split at h <;> cases h
        rename_i h₁ h₂; have h₁ := avoid_sound h₁; have h₂ := avoid_sound h₂
        cases up <;> exact .mem h₁ h₂
      · split at h <;> cases h
        rename_i h₁ h₂; have h₁ := avoid_sound h₁; have h₂ := avoid_sound h₂
        cases up <;> exact .and (.trans .and₁ h₁) (.trans .and₂ h₂)
      · cases h; cases up
        · exact .bot
        · exact .top
      · split at h
        · rename_i hz; split at h
          · rename_i h₁; split at h
            · rename_i h₂; obtain ⟨hr, h⟩ := Option.ite_none_right_eq_some.mp h; cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
              have h₁ := avoid_sound h₁; have h₂ := avoid_sound h₂
              cases up <;> exact .all hz.2 hr h₁ h₂
            · cases h
          · cases h
        · cases h
      · cases h

mutual
theorem synth_sound : ∀ {n Γ t T}, synth n Γ t = some T → Γ ⊢ t ∈ T
  | 0, _, _, _, h => by simp [synth] at h
  | n + 1, Γ, t, T, h => by
    cases t <;> simp only [synth] at h
    case var => exact .var h
    case lit => cases h; exact .lit
    case suc => split at h <;> cases h; exact .suc (checkVar_sound ‹_›)
    case sel =>
      obtain ⟨S, hS, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · split at h <;> cases h; subst_vars; exact .sel (typesOf_sound hS)
      · cases h
    case app =>
      obtain ⟨S, hS, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · split at h
        · exact .app (typesOf_sound hS) (checkVar_sound ‹_›) h
        · cases h
      · cases h
    case lam =>
      split at h
      · split at h <;> cases h; exact .lam ‹_› (synth_sound ‹_›)
      · cases h
    case obj =>
      split at h <;> cases h
      rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact .obj hc.1 (checkDefs_sound hc.2)
    case bind =>
      split at h
      · split at h
        · split at h
          · exact .bind ‹_› (synth_sound ‹_›) (.sub (synth_sound ‹_›) (avoid_sound h)) (avoid_lacks h)
          · cases h
        · cases h
      · cases h

theorem check_sound : ∀ {n Γ t T}, check n Γ t T → Γ ⊢ t ∈ T
  | 0, _, _, _, h => by simp [check] at h
  | n + 1, Γ, t, T, h => by
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · exact .sub (synth_sound ‹_›) (sub_sound h)
      · cases h
    · split at h
      · exact checkVar_sound h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hx⟩, h⟩ := h
        exact .lam hx (check_sound h)
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hx, hl⟩, h⟩ := h
        split at h
        · exact .bind hx (synth_sound ‹_›) (check_sound h) hl
        · cases h
      · cases h

theorem checkDefs_sound : ∀ {n Γ ds T}, checkDefs n Γ ds T → Γ ⊢ ds ∈ᵈ T
  | 0, _, _, _, h => by simp [checkDefs] at h
  | n + 1, Γ, ds, T, h => by
    simp only [checkDefs] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1 ▸ .fld (check_sound h.2)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact .typ
    · simp only [Bool.and_eq_true] at h
      exact .and (checkDefs_sound h.1.1) (checkDefs_sound h.1.2) h.2
    · cases h
end

/-! ## 計算（環境を使う大ステップ。型は見ない） -/

/-- 値は、数か、環境ごと閉じた関数か、環境ごと閉じたオブジェクト -/
inductive Val
  | num (n : Nat)
  | clos (H : List (String × Val)) (x : String) (t : Tm)
  | obj (H : List (String × Val)) (x : String) (ds : Defs)

abbrev Env := List (String × Val)

def Defs.find (a : String) : Defs → Option Tm
  | .fld b t => if b = a then some t else none
  | .typ _ _ => none
  | .and d₁ d₂ => (d₁.find a).or (d₂.find a)

/-- `H ⊢ t ⇓ v`: 環境 `H` で、項 `t` の値は `v` -/
inductive Eval : Env → Tm → Val → Prop
  | var :
      H.lookup x = some v →
      ----------------------------------
      H ⊢ .var x ⇓ v
  | lit :
      ----------------------------------
      H ⊢ .lit n ⇓ .num n
  | suc :
      H.lookup x = some (.num n) →
      ----------------------------------
      H ⊢ .suc x ⇓ .num (n + 1)
  | lam :
      ----------------------------------
      H ⊢ .lam x S t ⇓ .clos H x t
  | obj :
      ----------------------------------
      H ⊢ .obj x T ds ⇓ .obj H x ds
  | app :
      H.lookup x = some (.clos H' z t) → H.lookup y = some w → (z, w) :: H' ⊢ t ⇓ v →
      ----------------------------------
      H ⊢ .app x y ⇓ v
  /-- メンバーは、読まれた時に、自分自身を環境に入れて計算する -/
  | sel :
      H.lookup x = some (.obj H' z ds) → ds.find a = some t → (z, .obj H' z ds) :: H' ⊢ t ⇓ v →
      ----------------------------------
      H ⊢ .sel x a ⇓ v
  | bind :
      H ⊢ t ⇓ w → (x, w) :: H ⊢ u ⇓ v →
      ----------------------------------
      H ⊢ .bind x t u ⇓ v

/-- 規則のとおりに動かす。止まらないプログラムもあるので、手数を渡す -/
def eval : Nat → Env → Tm → Option Val
  | 0, _, _ => none
  | n + 1, H, t => match t with
    | .var x => H.lookup x
    | .lit k => some (.num k)
    | .suc x => match H.lookup x with
      | some (.num k) => some (.num (k + 1))
      | _ => none
    | .lam x _ t => some (.clos H x t)
    | .obj x _ ds => some (.obj H x ds)
    | .app x y => match H.lookup x, H.lookup y with
      | some (.clos H' z t), some w => eval n ((z, w) :: H') t
      | _, _ => none
    | .sel x a => match H.lookup x with
      | some (.obj H' z ds) => match ds.find a with
        | some t => eval n ((z, .obj H' z ds) :: H') t
        | none => none
      | _ => none
    | .bind x t u => match eval n H t with
      | some w => eval n ((x, w) :: H) u
      | none => none

theorem eval_sound : ∀ {n H t v}, eval n H t = some v → H ⊢ t ⇓ v
  | 0, _, _, _, h => by simp [eval] at h
  | n + 1, H, t, v, h => by
    cases t <;> simp only [eval] at h
    case var => exact .var h
    case lit => cases h; exact .lit
    case suc => split at h <;> cases h; exact .suc ‹_›
    case lam => cases h; exact .lam
    case obj => cases h; exact .obj
    case app =>
      split at h
      · exact .app ‹_› ‹_› (eval_sound h)
      · cases h
    case sel =>
      split at h
      · split at h
        · exact .sel ‹_› ‹_› (eval_sound h)
        · cases h
      · cases h
    case bind =>
      split at h
      · exact .bind (eval_sound ‹_›) (eval_sound h)
      · cases h

/-- 規則から導ける値は、手数が足りれば、関数が必ず出す -/
theorem eval_complete (h : H ⊢ t ⇓ v) : ∃ n, ∀ k, n ≤ k → eval k H t = some v := by
  induction h with
  | var | lit | suc | lam | obj =>
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp_all [eval]
  | app _ _ _ ih | sel _ _ _ ih =>
    obtain ⟨n, ih⟩ := ih
    refine ⟨n + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp_all [eval, ih k (by omega)]
  | bind _ _ ih₁ ih₂ =>
    obtain ⟨n₁, ih₁⟩ := ih₁
    obtain ⟨n₂, ih₂⟩ := ih₂
    refine ⟨n₁ + n₂ + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [eval, ih₁ k (by omega), ih₂ k (by omega)]

/-- 値は 1 つに決まる -/
theorem Eval.unique (h₁ : H ⊢ t ⇓ v₁) (h₂ : H ⊢ t ⇓ v₂) : v₁ = v₂ := by
  obtain ⟨n₁, h₁⟩ := eval_complete h₁
  obtain ⟨n₂, h₂⟩ := eval_complete h₂
  have := (h₁ (n₁ + n₂) (by omega)).symm.trans (h₂ (n₁ + n₂) (by omega))
  simpa using this

/-! ## 動かす -/

/-- 項 `t` は、論文の規則で型 `T` を持ち、値は数 `k` になる -/
def Runs (t : Tm) (T : Ty) (k : Nat) : Prop := ([] ⊢ t ∈ T) ∧ [] ⊢ t ⇓ .num k

def isNum (k : Nat) : Option Val → Bool
  | some (.num n) => n = k
  | _ => false

/-- 関数の答えを、規則の言葉に直す -/
theorem runs (h : check 40 [] t T ∧ isNum k (eval 100 [] t)) : Runs t T k := by
  refine ⟨check_sound h.1, eval_sound (n := 100) ?_⟩
  have h := h.2
  unfold isNum at h
  split at h
  · simp_all
  · cases h

-- 型のメンバーを引数に取る関数 = 多相の関数。結果の型 k.Elem は、引数の値で決まる
example : Runs scala%(
    val f = (k: { type Elem }) => (d: k.Elem) => d;
    val g = new { i => type Elem = Int };
    f(g)(3))
  ty%(Int) 3 := runs (by decide +kernel)

/-- 中身の型 `Rep` を隠したカウンター -/
def Counter : Ty := ty%({ c =>
  type Rep
  val zero: c.Rep
  def inc(p: c.Rep): c.Rep
  def get(q: c.Rep): Int })

-- 使う側（関数 client）は、Rep が何かを知らないまま、2 回 inc して読む
-- 実装 1: Rep は Int
example : Runs scala%(
    val client = (m: Counter) => m.get(m.inc(m.inc(m.zero)));
    val impl = new { i =>
      type Rep = Int
      val zero: i.Rep = 0
      def inc(p: i.Rep): i.Rep = p + 1
      def get(q: i.Rep): Int = q };
    client(impl))
  ty%(Int) 2 := runs (by decide +kernel)

-- 実装 2: Rep は、数の入ったオブジェクト。使う側は同じ
example : Runs scala%(
    val client = (m: Counter) => m.get(m.inc(m.inc(m.zero)));
    val impl = new { i =>
      type Rep = { val n: Int }
      val zero: i.Rep = new { r => val n: Int = 0 }
      def inc(p: i.Rep): i.Rep = new { r => val n: Int = p.n + 1 }
      def get(q: i.Rep): Int = q.n };
    client(impl))
  ty%(Int) 2 := runs (by decide +kernel)

-- 隠した型は守られる: 3 を m.Rep として渡すと、検査を通らない
example : check 40 [] scala%((m: Counter) => m.get(3)) ty%((m: Counter) => Int) = false := by decide +kernel

/-- 型を隠していないカウンター -/
def Open : Ty := ty%({ c =>
  type Rep = Int
  def get(q: c.Rep): Int })

-- Rep が Int と分かっていれば、同じ式に型が付く
example : [] ⊢ scala%((m: Open) => m.get(3)) ∈ ty%((m: Open) => Int) := check_sound (n := 40) (by decide +kernel)

-- ないメンバーは読めない
example : synth 40 [] scala%(val n = new { i => val zero: Int = 0 }; n.inc) = none := by decide +kernel

/-! ## `dot.lean` では断っていた例 -/

-- f の本体の型は n.Rep。n は外から見えないので、上限の Int に置き換える
example : Runs scala%(
    val f = (z: Int) => (val n = new { i => type Rep = Int val zero: i.Rep = 0 }; n.zero);
    f(1) + 1)
  ty%(Int) 1 := runs (by decide +kernel)

-- 中身を隠したまま外に出すと、上限の Any になる
example : synth 40 [("a", Counter)] (.bind "n" (.var "a") (.sel "n" "zero")) = some .any := by decide +kernel

-- 関数の引数の位置にある名前は下限に、結果の位置にある名前は上限に置き換える
example : synth 40 [("a", ty%({ type Rep >: Nothing <: Int }))] (.bind "n" (.var "a") scala%((p: n.Rep) => p)) =
    some ty%((p: Nothing) => Int) := by decide +kernel

/-! ## まだ完全ではない -/

def GapCtx : Ctx := [("x", ty%({ type A >: p.S <: p.T })), ("p", ty%({ type S type T }))]

/-- 論文の規則では、x.A を間にはさんで導ける。検査は x.A を思いつけず、どんな手数でも断る（Scala 3 も断る） -/
theorem gap : (GapCtx ⊢ ty%(p.S) <: ty%(p.T)) ∧ ∀ n, sub n GapCtx ty%(p.S) ty%(p.T) = false := by
  refine ⟨.trans (T := ty%(x.A)) (.low (U := ty%(p.T)) (.var rfl)) (.high (S := ty%(p.S)) (.var rfl)), fun n => ?_⟩
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n + 4 => simp [sub, bounds, typesOf, views, GapCtx, List.lookup]

/-! ## DOT の型の安全性が難しい理由 -/

/-- 上限と下限が逆さまの型のメンバーを持つ変数が文脈にあると、どの型もどの型の部分型になる
（そういうオブジェクトは作れないので、閉じたプログラムは困らない） -/
theorem badBounds (h : Γ.lookup x = some ty%({ type A >: Any <: Nothing })) (S T : Ty) : Γ ⊢ S <: T :=
  .trans .top (.trans (.low (.var h)) (.trans (.high (.var h)) .bot))

end DOT2
