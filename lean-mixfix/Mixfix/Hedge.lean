/-! 生垣: ラベルの下に、子が列で並ぶ木。 -/
namespace Mixfix

structure Pos where
  line : Nat
  col : Nat
  deriving Repr, BEq, Inhabited

/-- ソース上の範囲。`stop` は範囲の次の位置。 -/
structure Span where
  start : Pos
  stop : Pos
  deriving Repr, BEq, Inhabited

instance : ToString Pos := ⟨fun p => s!"{p.line}:{p.col}"⟩

/-- `sym` は `f` や `f[..]` の名前、`mix` は演算子の形（`_+_`）。
    分けてあるので、名前と演算子が取り違えられることはない。
    `rule` は横線の規則で、子は前提の列と、最後に結論。
    名前がなければ `name` は空。 -/
inductive Label where
  | sym (name : String)
  | mix (pattern : String)
  | rule (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `α` は節ごとの注釈。読んだ直後は `Span`、意味を考えるときは `Unit`。 -/
inductive Hedge (α : Type) where
  | node (ann : α) (label : Label) (children : List (Hedge α))
  deriving Repr, Inhabited

namespace Hedge

def ann : Hedge α → α
  | node a _ _ => a

/-- 一番上の注釈だけを取り替える。 -/
def setAnn (a : α) : Hedge α → Hedge α
  | node _ l cs => node a l cs

/-- 注釈を捨てる。比較や往復はこの結果について述べる。 -/
def erase : Hedge α → Hedge Unit
  | node _ l cs => node () l (cs.map erase)

@[simp] theorem erase_setAnn (a : α) (e : Hedge α) : (e.setAnn a).erase = e.erase := by
  cases e; simp [setAnn, erase]

def beq : Hedge Unit → Hedge Unit → Bool
  | node _ l cs, node _ l' cs' => l == l' && beqList cs cs'
where
  beqList : List (Hedge Unit) → List (Hedge Unit) → Bool
    | [], [] => true
    | a :: as, b :: bs => beq a b && beqList as bs
    | _, _ => false

instance : BEq (Hedge Unit) := ⟨beq⟩

/-- 構造をそのまま表示する（確認用）。 -/
partial def dump : Hedge α → String
  | node _ l cs =>
    let name := match l with
      | .sym s => s
      | .mix p => s!"'{p}'"
      | .rule n => s!"---{n}"
    if cs.isEmpty then name
    else s!"{name}({", ".intercalate (cs.map dump)})"

end Hedge
end Mixfix
