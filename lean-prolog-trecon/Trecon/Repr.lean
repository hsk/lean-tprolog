import Trecon.Check

/-!
# 推論した型から、自然数の表現を選ぶ

`z`、`s` を機械の整数にする時、`s[X]` の `X` がいつも自然数なら `X + 1` でよい。そうでなければ、作る時に確かめる。

- 「自然数の仲間」: 選択肢が `z` と `s[仲間]` だけの型（最大不動点。lean-union-dependent の `findPeano` と同じ条件）。
  数のリテラルが `s` 1 段ごとに別の型になっていても、どれも仲間に入る
- `s` を持つ型の引数がすべて仲間なら、確かめは要らない（`plain`）。`t ::= s[t] | z | tru` のような型があれば要る（`mixed`）

表現はどちらもプログラムの意味を変えない。`mixed` は型を前提にしない。`plain` は、推論した型が正しいことが前提
（`Typing.check` が通り、調べなかったゴールがない時だけ使う）。
-/
namespace Trecon

inductive NatRepr where
  | plain (z s : String)
  | mixed (z s : String)
  deriving BEq, Inhabited

def NatRepr.names : NatRepr → String × String
  | .plain z s | .mixed z s => (z, s)

def NatRepr.isMixed : NatRepr → Bool
  | .mixed .. => true
  | _ => false

def zCon (z : String) : Con := .fn (.sym z) 0
def sCon (s : String) : Con := .fn (.sym s) 1

/-- 自然数の仲間の型（最大不動点）。 -/
def Typing.natFamily (T : Typing) (z s : String) : Array Bool := Id.run do
  let mut fam := T.defs.map (!·.isEmpty)
  let mut changed := true
  while changed do
    changed := false
    for (cs, c) in T.defs.toList.zipIdx do
      if fam[c]! && !cs.all fun (k, xs) => k = zCon z || (k = sCon s && xs.all (fam[·]!)) then
        fam := fam.set! c false
        changed := true
  return fam

/-- `f[名前]` の形で `s` の中に来る名前。 -/
def bases (s : String) : Prolog.Term → List String
  | .node _ (.sym f) [.node _ (.sym z) []] => if f == s then [z] else []
  | .node _ _ as => as.attach.flatMap fun ⟨a, _⟩ => bases s a
  | .var _ => []

/-- `s` のいちばん内側に来る名前を、プログラムの中の項から探す（いちばん多いもの）。 -/
def Typing.baseOf (T : Typing) (s : String) (zs : List String) : Option String :=
  let terms := T.clauses.flatMap (fun (c, _) => c.head :: c.body) ++ T.queries.map (·.1.goal)
  let ns := terms.flatMap (bases s)
  ((zs.filter (ns.contains ·)).mergeSort fun a b => ns.count a ≥ ns.count b).head?

/-- 自分を引数に取る `s` と、名前だけの `z` を持つ型を探す。 -/
def Typing.natRepr (T : Typing) : Option NatRepr := do
  -- 引数 1 つで自分に戻る構成子がいくつもある型（`e ::= x | exp[e] | log[e]`）は、自然数とみなさない
  let cands := T.defs.toList.zipIdx.filterMap fun (cs, c) =>
    let ss := cs.filterMap fun | (.fn (.sym s) 1, [t]) => if t == c then some s else none | _ => none
    let zs := cs.filterMap fun | (.fn (.sym z) 0, _) => some z | _ => none
    match ss with
    | [s] => some (s, zs, cs.length == 2)
    | _ => none
  -- `z | s[自分]` だけの型があればそれ。なければ、混ざった型の中で `z` を決める
  let (z, s) ← (cands.findSome? fun (s, zs, two) => match two, zs with | true, [z] => some (z, s) | _, _ => none) <|>
    (cands.findSome? fun (s, zs, _) => (T.baseOf s zs).map (·, s))
  let fam := T.natFamily z s
  let ok := T.defs.all fun cs => cs.all fun (k, xs) => k ≠ sCon s || xs.all (fam[·]!)
  return if ok && T.skipped.isEmpty && T.check.isEmpty then .plain z s else .mixed z s

end Trecon
