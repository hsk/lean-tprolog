import Mixfix.Hedge

/-! 字句解析。名前、数、記号の並び、1 文字の区切り、項目の区切り `;;` に分ける。
コメントは Lean 風で、`--` から行末と、入れ子にできる `/- -/`。
ただし `-` が 3 本以上並んだら、コメントではなく横線で、長さによらず `---` という 1 語。 -/
namespace Mixfix

structure Token where
  text : String
  span : Span
  /-- 直前に空白やコメントがないか（`_::=_` を 1 かたまりで読むのに使う）。 -/
  glued : Bool
  /-- 直前のトークンと離れていて、並べても適用にならない（横線より上で使う）。 -/
  detached : Bool := false
  /-- 直前に空行があるか。項目を切り出す前に 1 回だけ付ける。 -/
  para : Bool := false
  /-- ここから塊の終わりまでに、行の先頭の横線があるか。同じく 1 回だけ付ける。 -/
  ruled : Bool := false
  deriving Repr, Inhabited

structure Error where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

instance : ToString Error := ⟨fun e => s!"{e.pos}: {e.msg}"⟩

/-- 単独で 1 トークンになる文字。 -/
def isSolo (c : Char) : Bool := "()[]{},._#;".contains c
def isSymbolChar (c : Char) : Bool := "+-*/<>=:|\\^~?@#&!$;%".contains c
def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '\'' || (c.toNat > 127 && !c.isWhitespace)

def classify (c : Char) : Nat :=
  if isWordChar c then 1 else if isSymbolChar c then 2 else 0

structure LexState where
  toks : Array Token := #[]
  cur : String := ""
  curStart : Pos := ⟨1, 1⟩
  curGlued : Bool := false
  pos : Pos := ⟨1, 1⟩
  comment : Bool := false
  glued : Bool := false
  /-- 開いているブロックコメントの始まりの位置。内側が先頭。 -/
  blocks : List Pos := []
  /-- ブロックコメントの中で、直前の文字（`/-` と `-/` を見つけるため）。 -/
  prev : Char := ' '
  /-- `-` が 2 本以上続いている最中なら、始まりの位置、本数、直前に空白がないか。 -/
  dashes : Option (Pos × Nat × Bool) := none

def LexState.flush (s : LexState) : LexState :=
  if s.cur.isEmpty then s
  else { s with toks := s.toks.push ⟨s.cur, ⟨s.curStart, s.pos⟩, s.curGlued, false, false, false⟩, cur := "" }

def LexState.advance (s : LexState) (c : Char) : LexState :=
  if c == '\n' then { s with pos := ⟨s.pos.line + 1, 1⟩ }
  else { s with pos := ⟨s.pos.line, s.pos.col + 1⟩ }

/-- コメントの始まり（`-` の 2 つ並びと、`/` の次の `-`）を含まない。 -/
def noComment : List Char → Bool
  | a :: b :: cs => !(b == '-' && (a == '-' || a == '/')) && noComment (b :: cs)
  | _ => true

/-- 読むと、ちょうどその 1 語になる文字列か。特別な 2 語 `;;` と `---` は含めない。
こう書けば `lex w` が `w` 1 語になる（証明は `Proofs/Lex.lean` の `lex_render`）。 -/
def oneWord (w : String) : Bool :=
  match w.toList with
  | [] => false
  | [c] => isSolo c || classify c != 0
  | cs => cs.all (classify · == 1) || (cs.all (fun c => classify c == 2 && !isSolo c) && noComment cs)

/-- `-` の並びが終わった。2 本なら行コメント、3 本以上ならトークン。 -/
def LexState.endDashes (s : LexState) : LexState :=
  match s.dashes with
  | none => s
  | some (start, n, glued) =>
    if n == 2 then { s with dashes := none, comment := true }
    else
      let tok : Token := ⟨"---", ⟨start, s.pos⟩, glued, false, false, false⟩
      { s with dashes := none, toks := s.toks.push tok, glued := true }

def LexState.step (s : LexState) (c : Char) : Except Error LexState := do
  if let some (start, n, glued) := s.dashes then
    if c == '-' then return { s.advance c with dashes := some (start, n + 1, glued) }
  let s := s.endDashes
  if let opened :: outer := s.blocks then
    let s' := { s.advance c with glued := false }
    if s.prev == '/' && c == '-' then
      return { s' with blocks := ⟨s.pos.line, s.pos.col - 1⟩ :: s.blocks, prev := ' ' }
    if s.prev == '-' && c == '/' then return { s' with blocks := outer, prev := ' ' }
    return { s' with blocks := opened :: outer, prev := c }
  if s.comment then
    return { s.advance c with comment := c != '\n', glued := false }
  if c.isWhitespace then
    return { s.flush.advance c with glued := false }
  if isSolo c then
    let s := s.flush
    let s' := s.advance c
    if c == ';' then
      if let some t := s.toks.back? then
        if t.text == ";" && t.span.stop == s.pos then
          return { s' with toks := s.toks.pop.push ⟨";;", ⟨t.span.start, s'.pos⟩, t.glued, false, false, false⟩, glued := true }
    return { s' with toks := s'.toks.push ⟨c.toString, ⟨s.pos, s'.pos⟩, s.glued, false, false, false⟩, glued := true }
  -- `--` と `/-` も、前に記号があってもコメントの始まり
  if c == '-' && !s.cur.isEmpty && (s.cur.back == '-' || s.cur.back == '/') then
    let start : Pos := ⟨s.pos.line, s.pos.col - 1⟩
    let before := { s with cur := String.ofList s.cur.toList.dropLast, pos := start }.flush
    let s' := { before with cur := "", pos := s.pos }.advance c
    if s.cur.back == '-' then
      let glued := if s.cur.length == 1 then s.curGlued else true
      return { s' with dashes := some (start, 2, glued) }
    else return { s' with glued := false, blocks := [start], prev := ' ' }
  let k := classify c
  if k == 0 then throw ⟨s.pos, s!"使えない文字です: {c}"⟩
  let same := !s.cur.isEmpty && classify s.cur.front == k
  let s := if same then s else s.flush
  let s := if s.cur.isEmpty then { s with curStart := s.pos, curGlued := s.glued } else s
  return { s.advance c with cur := s.cur.push c, glued := true }

/-- 入力が終わったときの語の列。 -/
def lexEnd (s : LexState) : Except Error (List Token) :=
  match s.blocks with
  | opened :: _ => throw ⟨opened, "コメントが閉じていません"⟩
  | [] => return s.endDashes.flush.toks.toList

def lex (src : String) : Except Error (List Token) := do
  lexEnd (← src.toList.foldlM LexState.step {})

end Mixfix
