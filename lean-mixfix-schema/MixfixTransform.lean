import MixfixSchema

/-!
# 木の変換（子の結果を組み直すだけの変換器）

```
e : ir ::= x:int => lit[x] | a:e + b:e => add[a, b]
```

変換 `e` の出力は、スキーマの `ir` に当てはまる。
`a:e` は「この場所の子を `e` で変換して、結果を `a` と呼ぶ」。`x:int` と `x:ident` はそのまま受け取る。
条件や計算は書けないので、必ず停止し、出力の形を実行前に調べられる。
-/
namespace Mixfix.Schema

structure Rule where
  pat : Pat
  out : Pat

/-- 変換の名前、出力の型（スキーマの名前）、規則。 -/
abbrev Trans := List (String × String × List Rule)
abbrev Env := List (String × Pat)
/-- 変数と、その値が当てはまるスキーマの名前。 -/
abbrev Ctx := List (String × String)

def leaf (n : String) : Pat := .node () (.sym n) []

/-- `x:T` の形なら `(x, T)`。 -/
def asVar : Pat → Option (String × String)
  | .node _ (.mix "_:_") [.node _ (.sym x) [], .node _ (.sym t) []] => some (x, t)
  | _ => none

def builtin (t : String) : Bool := t == "int" || t == "ident"

/-- 変換 `T` の出力の型。 -/
def outOf (tr : Trans) (T : String) : Option String :=
  match tr.lookup T with
  | some (n, _) => some n
  | none => if builtin T then some T else none

/-- 出力の型紙の変数を、値で置き換える。 -/
def subst (env : Env) : Pat → Pat
  | .node a (.sym x) [] => (env.lookup x).getD (.node a (.sym x) [])
  | .node a l cs => .node a l (cs.attach.map fun ⟨c, _⟩ => subst env c)

/-! ## 仕様 -/

mutual
/-- 変換 `T` で、`t` は `u` になれる。 -/
inductive Run (tr : Trans) : String → Pat → Pat → Prop where
  | rule {T N rs r t env} :
      tr.lookup T = some (N, rs) → r ∈ rs → MatchPat tr r.pat t env →
      Run tr T t (subst env r.out)
  | int {s} : tr.lookup "int" = none → isInt s = true → Run tr "int" (leaf s) (leaf s)
  | ident {s} : tr.lookup "ident" = none → isIdent s = true → Run tr "ident" (leaf s) (leaf s)

inductive MatchPat (tr : Trans) : Pat → Pat → Env → Prop where
  | var {p x T t u} : asVar p = some (x, T) → Run tr T t u → MatchPat tr p t [(x, u)]
  | node {l ps ts env} : asVar (.node () l ps) = none → MatchList tr ps ts env →
      MatchPat tr (.node () l ps) (.node () l ts) env

inductive MatchList (tr : Trans) : List Pat → List Pat → Env → Prop where
  | nil : MatchList tr [] [] []
  | cons {p ps t ts e es} : MatchPat tr p t e → MatchList tr ps ts es →
      MatchList tr (p :: ps) (t :: ts) (e ++ es)
end

/-! ## 実行（先に書いた規則を優先する） -/

mutual
def run (tr : Trans) : Nat → String → Pat → Option Pat
  | 0, _, _ => none
  | fuel + 1, T, .node _ l cs =>
    match tr.lookup T with
    | some (_, rs) => rs.findSome? fun r =>
        (matchPat tr fuel r.pat (.node () l cs)).map fun env => subst env r.out
    | none =>
      match l, cs with
      | .sym s, [] =>
        if (T = "int" && isInt s) || (T = "ident" && isIdent s) then some (leaf s) else none
      | _, _ => none

def matchPat (tr : Trans) : Nat → Pat → Pat → Option Env
  | 0, _, _ => none
  | fuel + 1, p, .node _ l' ts =>
    match asVar p with
    | some (x, T) => (run tr fuel T (.node () l' ts)).map fun u => [(x, u)]
    | none =>
      match p with
      | .node _ l ps => if l = l' then matchList tr fuel ps ts else none

def matchList (tr : Trans) : Nat → List Pat → List Pat → Option Env
  | 0, _, _ => none
  | _ + 1, [], [] => some []
  | fuel + 1, p :: ps, t :: ts => do
    let e ← matchPat tr fuel p t
    let es ← matchList tr fuel ps ts
    return e ++ es
  | _ + 1, _, _ => none
end

def transform (tr : Trans) (T : String) (t : Pat) : Option Pat :=
  run tr ((depth t + 1) * (width t + 4)) T t

/-! ## 実行前の型の検査 -/

/-- 型 `M` の値は、形 `p` の場所に置けるか。名前を展開して `M` が出てくればよい（安全側の判定）。 -/
def sub (g : Grammar) (M : String) : Nat → Pat → Bool
  | 0, _ => false
  | fuel + 1, .node _ (.sym n) [] =>
    n == M || (match g.lookup n with | some as => as.any (sub g M fuel) | none => false)
  | _ + 1, _ => false

mutual
/-- 型紙 `tm` は、変数の型が `Γ` のとき、形 `p` に当てはまるか。 -/
def typed (g : Grammar) (Γ : Ctx) : Nat → Pat → Pat → Bool
  | 0, _, _ => false
  | fuel + 1, p, .node _ l' ts =>
    match (match l', ts with | .sym x, [] => Γ.lookup x | _, _ => none) with
    | some M => sub g M fuel p
    | none =>
      match p with
      | .node _ l ps =>
        match l, ps with
        | .sym n, [] =>
          match g.lookup n with
          | some as => as.any fun a => typed g Γ fuel a (.node () l' ts)
          | none =>
            match l', ts with
            | .sym s, [] =>
              if n = "int" then isInt s else if n = "ident" then isIdent s else decide (n = s)
            | _, _ => false
        | _, _ => decide (l = l') && typedList g Γ fuel ps ts

def typedList (g : Grammar) (Γ : Ctx) : Nat → List Pat → List Pat → Bool
  | 0, _, _ => false
  | _ + 1, [], ts => ts.isEmpty
  | fuel + 1, p :: ps, ts =>
    match ps, asMany p with
    -- 最後の `many[q]` は、残りの型紙を全部受ける（`checkList` と同じ）
    | [], some q => ts.all fun t => typed g Γ fuel q t
    | _, _ =>
      match ts with
      | t :: ts => typed g Γ fuel p t && typedList g Γ fuel ps ts
      | [] => false
end

/-- パターンの変数を左から集める。知らない変換の名前があれば `none`。 -/
def ctxOf (tr : Trans) : Nat → Pat → Option Ctx
  | 0, _ => none
  | fuel + 1, p =>
    match asVar p with
    | some (x, T) => (outOf tr T).map fun M => [(x, M)]
    | none =>
      match p with
      | .node _ _ ps => ps.foldr (init := some []) fun c acc => do
          let a ← ctxOf tr fuel c
          let b ← acc
          return a ++ b

def ruleFuel (g : Grammar) (r : Rule) : Nat :=
  (depth r.out + depth r.pat + 2) * (2 * g.length + width r.out + 4)

def ruleOk (g : Grammar) (tr : Trans) (N : String) (r : Rule) : Bool :=
  match ctxOf tr (ruleFuel g r) r.pat with
  | some Γ => typed g Γ (ruleFuel g r) (leaf N) r.out
  | none => false

/-- すべての規則の出力が、宣言した型に当てはまる。組み込みの型は上書きしていないこと。 -/
def wellTyped (g : Grammar) (tr : Trans) : Bool :=
  (g.lookup "int").isNone && (g.lookup "ident").isNone &&
  tr.all fun (T, _) =>
    match tr.lookup T with
    | some (N, rs) => rs.all (ruleOk g tr N)
    | none => false

/-! ## 読み込み -/

/-- `名前 : 型 ::= パターン => 出力 | …` を集める。 -/
def transOfItems : List Tree → Except Error Trans
  | [] => return []
  | t :: rest => do
    let tr ← transOfItems rest
    match t with
    | .node sp (.mix "_::=_") [.node _ (.mix "_:_") [.node _ (.sym n) [], .node _ (.sym out) []], body] =>
      if (tr.lookup n).isSome then throw ⟨sp.start, s!"'{n}' の定義が 2 つあります"⟩
      let rs ← (alts body.erase).mapM fun
        | .node _ (.mix "_=>_") [p, o] => .ok ({ pat := p, out := o } : Rule)
        | a => .error ⟨sp.start, s!"'パターン => 出力' の形ではありません: {a.dump}"⟩
      return (n, out, rs) :: tr
    | _ => return tr

end Mixfix.Schema
