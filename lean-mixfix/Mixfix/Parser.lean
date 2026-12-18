import Mixfix.Ops

/-!
優先順位を見ながら、後戻りせずに読む。
次の 1 語で演算子が決まることは、`Ops.add` の検査が保証する。
再帰は燃料 `fuel` で止める（後で証明できるように、`partial` を使わない）。
-/
namespace Mixfix

abbrev Tree := Hedge Span

structure State where
  toks : List Token
  /-- 入力の終わりの位置（エラー表示用）。 -/
  eof : Pos

def State.fail (s : State) (msg : String) : Except Error α :=
  match s.toks with
  | t :: _ => throw ⟨t.span.start, s!"{msg}（'{t.text}' があります）"⟩
  | [] => throw ⟨s.eof, s!"{msg}（入力が終わっています）"⟩

def State.expect (s : State) (text : String) (ctx : String) : Except Error (Span × State) :=
  match s.toks with
  | t :: rest =>
    if t.text == text then return (t.span, { s with toks := rest })
    else s.fail s!"{ctx}: '{text}' が必要です"
  | [] => s.fail s!"{ctx}: '{text}' が必要です"

def isName (t : String) : Bool :=
  !t.isEmpty && !["(", ")", "[", "]", "{", "}", ",", "|", ".", "_", "#", ";;", "---"].contains t

/-- 並置の右側を、`t` から読み始められるか。
どれかの演算子の途中や終わりに出る語（`|_|` の閉じる `|` など）からは始めない。 -/
def startsArg (ops : Lookup) (app : Op) (t : String) : Bool :=
  t != "|" &&      -- リストの `[h | t]` の区切り
  match ops.prefixOf t with
  | some o => o.level ≥ app.rightMin && !ops.inner t
  | none => t == "(" || t == "_" || (isName t && !ops.reserved t)

mutual
/-- 優先順位が `minPrec` 以上の式を読む。 -/
def expr (ops : Lookup) : Nat → Nat → State → Except Error (Tree × State)
  | 0, _, s => s.fail "入力が深すぎます"
  | fuel + 1, minPrec, s =>
    match s.toks with
    | [] => s.fail "式が必要です"
    | t :: rest =>
      let s' := { s with toks := rest }
      match ops.prefixOf t.text with
      | some o => do
        if o.level < minPrec then s.fail s!"'{o.pattern}' はここでは括弧が必要です"
        let (args, stop, s') ← holes ops fuel o o.names.tail t.span.stop s'
        loop ops fuel minPrec (.node ⟨t.span.start, stop⟩ (.mix o.pattern) args) o.level s'
      | none =>
        if t.text == "(" then do
          let (e, s') ← expr ops fuel 0 s'
          let (sp, s') ← s'.expect ")" "括弧"
          -- 括弧も範囲に含める
          let e := e.setAnn ⟨t.span.start, sp.stop⟩
          loop ops fuel minPrec e atomLevel s'
        else if t.text == "_" then
          -- 無名の穴。名前の一部には書けない（`_x` は 2 語に切れてしまうので断る）
          if rest.head?.any fun n => n.glued && n.text.toList.head?.any isWordChar then
            s.fail "名前に '_' は使えません"
          else loop ops fuel minPrec (.node t.span (.sym "_") []) atomLevel s'
        else if t.text == "[" then do
          let (e, s') ← listTail ops fuel t.span.start s'
          loop ops fuel minPrec e atomLevel s'
        else if !isName t.text || ops.reserved t.text then
          s.fail "式が必要です"
        else
          match rest with
          | b :: rest' =>
            -- 横線の上で離れた `[` は、次の前提のリスト
            if b.text == "[" && !b.detached then do
              let (cs, stop, s') ← children ops fuel { s with toks := rest' }
              loop ops fuel minPrec (.node ⟨t.span.start, stop⟩ (.sym t.text) cs) atomLevel s'
            else loop ops fuel minPrec (.node t.span (.sym t.text) []) atomLevel s'
          | [] => loop ops fuel minPrec (.node t.span (.sym t.text) []) atomLevel s'

/-- `left` の後ろに中置・後置の演算子が続く限り読む。`leftPrec` は `left` の優先順位。 -/
def loop (ops : Lookup) : Nat → Nat → Tree → Nat → State → Except Error (Tree × State)
  | 0, _, _, _, s => s.fail "入力が深すぎます"
  | fuel + 1, minPrec, left, leftPrec, s =>
    match s.toks with
    | [] => return (left, s)
    | t :: rest =>
      match ops.infixOf t.text with
      | none =>
        match ops.juxta with
        | none => return (left, s)
        | some app =>
          if t.detached || (t.text == "_" && t.glued) || !startsArg ops app t.text || app.prec < minPrec || leftPrec < app.leftMin then
            return (left, s)
          else do
            let (arg, s) ← expr ops fuel app.rightMin s
            let node := .node ⟨left.ann.start, arg.ann.stop⟩ (.mix app.pattern) [left, arg]
            loop ops fuel minPrec node app.prec s
      | some o =>
        if o.prec < minPrec || leftPrec < o.leftMin then return (left, s)
        else do
          let (args, stop, s') ← holes ops fuel o o.names.tail t.span.stop { s with toks := rest }
          let node := .node ⟨left.ann.start, stop⟩ (.mix o.pattern) (left :: args)
          loop ops fuel minPrec node o.prec s'

/-- 最初の名前より後ろ（内側の穴と名前、右端の穴）を読む。 -/
def holes (ops : Lookup) : Nat → Op → List String → Pos → State →
    Except Error (List Tree × Pos × State)
  | 0, _, _, _, s => s.fail "入力が深すぎます"
  | fuel + 1, o, [], stop, s =>
    if o.rightOpen then do
      let (e, s') ← expr ops fuel o.rightMin s
      return ([e], e.ann.stop, s')
    else return ([], stop, s)
  | fuel + 1, o, name :: names, _, s => do
    let (e, s) ← expr ops fuel 0 s
    let (sp, s) ← s.expect name s!"'{o.pattern}'"
    let (es, stop, s) ← holes ops fuel o names sp.stop s
    return (e :: es, stop, s)

/-- `[` の後ろの、`,` で区切った子の列。 -/
def children (ops : Lookup) : Nat → State → Except Error (List Tree × Pos × State)
  | 0, s => s.fail "入力が深すぎます"
  | fuel + 1, s =>
    match s.toks with
    | t :: rest =>
      if t.text == "]" then return ([], t.span.stop, { s with toks := rest })
      else items ops fuel s
    | [] => s.fail "']' が必要です"

/-- `[` の後ろの、リストの残り。`[a, b | t]` は `[_|_]` の入れ子にする。 -/
def listTail (ops : Lookup) : Nat → Pos → State → Except Error (Tree × State)
  | 0, _, s => s.fail "入力が深すぎます"
  | fuel + 1, start, s =>
    match s.toks with
    | [] => s.fail "']' が必要です"
    | t :: rest =>
      if t.text == "]" then
        return (.node ⟨start, t.span.stop⟩ (.sym "[]") [], { s with toks := rest })
      else do
        let (h, s) ← expr ops fuel argLevel s
        let cons (tail : Tree) : Tree := .node ⟨start, tail.ann.stop⟩ (.mix "[_|_]") [h, tail]
        match s.toks with
        | c :: more =>
          if c.text == "," then
            if more.head?.any (·.text == "]") then s.fail "',' の後ろに要素が必要です"
            else do
              let (tail, s) ← listTail ops fuel c.span.stop { s with toks := more }
              return (cons tail, s)
          else if c.text == "|" then do
            let (tail, s) ← expr ops fuel argLevel { s with toks := more }
            let (sp, s) ← s.expect "]" "リスト"
            return (.node ⟨start, sp.stop⟩ (.mix "[_|_]") [h, tail], s)
          else if c.text == "]" then
            return (cons (.node c.span (.sym "[]") []), { s with toks := more })
          else s.fail "','、'|'、']' のどれかが必要です"
        | [] => s.fail "']' が必要です"

def items (ops : Lookup) : Nat → State → Except Error (List Tree × Pos × State)
  | 0, s => s.fail "入力が深すぎます"
  | fuel + 1, s => do
    let (e, s) ← expr ops fuel argLevel s
    match s.toks with
    | t :: rest =>
      if t.text == "," then
        let (es, stop, s) ← items ops fuel { s with toks := rest }
        return (e :: es, stop, s)
      else if t.text == "]" then return ([e], t.span.stop, { s with toks := rest })
      else s.fail "',' か ']' が必要です"
    | [] => s.fail "']' が必要です"
end

def fuelFor (toks : List Token) : Nat := 4 * toks.length + 8

/-- 式 1 つを読み、入力を使い切ることを確かめる。表は `tbl` で引く。 -/
def parseWith (tbl : Lookup) (src : String) : Except Error Tree := do
  let toks ← lex src
  let eof := (toks.getLast?.map (·.span.stop)).getD ⟨1, 1⟩
  let (e, s) ← expr tbl (fuelFor toks) 0 ⟨toks, eof⟩
  if s.toks.isEmpty then return e else s.fail "式の後ろに余分な入力があります"

/-- 表を連想配列で引く。`List` で探す `parseWith ops.lookup` と同じ（`parse_eq`）。 -/
def parse (ops : Ops) (src : String) : Except Error Tree := parseWith ops.index src

/-! ## ファイル全体

項目は、`;;` か、1 列目から始まる次の行で終わる（最後の項目は省略できる）。
括弧の中では、行の先頭かどうかを問わない。
行の先頭に横線 `---` がある塊（空行で区切られた範囲）は、1 列目で始まる行も含めて 1 つの項目。
この塊は `;;` と、1 列目の `#` でも切れる。
横線より前は前提の列（改行や空白で並べる）、後ろは結論 1 つで、規則のノードになる。
横線の後ろには規則の名前を書ける。`#rule _where_ _;_` を宣言すると、`C where P1; P2` も同じ規則のノード。語と区切りは宣言で決める。
`#name (E-_)` を宣言すると、項目の先頭か末尾の `(E-…)` は規則の名前。`where` がなければ前提のない規則。

`#op 100 left __` を宣言すると、並べて書いたものは適用。ただし横線より上では、
改行か 3 つ以上の空白で離れていれば別の前提。
`#` で始まる項目は指示。`#op` の宣言は、後ろの項目から効く。 -/

/-! 以下は `parseProgram` の部品。証明で使うので公開しているが、名前は `File` の中に置く。 -/
namespace File

def depthAfter (d : Nat) (t : String) : Nat :=
  if ["(", "[", "{"].contains t then d + 1
  else if [")", "]", "}"].contains t then d - 1
  else d

/-- 直前に空行があるトークンに印を付ける。`blank` は空行の行番号（小さい順）。 -/
def markPara : List Nat → List Token → List Token → List Token
  | _, acc, [] => acc.reverse
  | blank, acc, t :: rest =>
    let line := t.span.start.line
    let passed := blank.takeWhile (· < line)
    let para := acc.head?.any fun prev => passed.any (prev.span.stop.line < ·)
    markPara (blank.drop passed.length) ({ t with para } :: acc) rest

/-- 後ろから 1 回たどって、塊の残りに行の先頭の横線があるトークンに印を付ける。
塊は、空行、`;;`、1 列目の `#` で切れる。 -/
def markRuled (toks : List Token) : List Token :=
  (toks.reverse.foldl (init := []) fun (acc : List Token) t =>
    let startsLine (next : Token) := t.span.stop.line < next.span.start.line
    let ruled := match acc with
      | next :: _ =>
        !(next.text == ";;" || (next.text == "#" && next.span.start.col == 1) || next.para) &&
          ((next.text == "---" && startsLine next) || next.ruled)
      | [] => false
    { t with ruled } :: acc)

/-- 今の項目に属するトークンと、残りに分ける。区切りの `;;` は捨てる。
`rule` は、この項目が横線のある塊かどうか。 -/
def splitItem (rule : Bool) (depth : Nat) (acc : List Token) :
    List Token → List Token × List Token
  | [] => (acc.reverse, [])
  | t :: rest =>
    if t.text == ";;" then (acc.reverse, rest)
    else if depth == 0 && t.span.start.col == 1 &&
        (!acc.isEmpty && (!rule || t.text == "#" || t.para)) then
      (acc.reverse, t :: rest)
    else splitItem rule (depthAfter depth t.text) (t :: acc) rest

/-- 項目を 1 つ切り出す。指示（`#`）は、横線の規則を使わない。 -/
def nextItem : List Token → List Token × List Token
  | [] => ([], [])
  | t :: rest =>
    let rule := t.text != "#" && (t.text == "---" || t.ruled)
    splitItem rule 0 [] (t :: rest)

/-- くっついて並ぶトークンをつないで、演算子の形にする。 -/
def takePattern : List Token → String → String × List Token
  | t :: rest, acc =>
    if acc.isEmpty || t.glued then takePattern rest (acc ++ t.text)
    else (acc, t :: rest)
  | [], acc => (acc, [])

def parseAssoc : String → Option Assoc
  | "left" => some .left
  | "right" => some .right
  | "none" => some .none
  | _ => Option.none

/-- 穴の `:数` を抜き出して、形の文字列と、穴ごとの下限にする。
穴と語の間は空けてもよい。語と語は空白で離せない。`skip` は読み飛ばす残りの数。 -/
def readPattern : List Token → Nat → String → Bool → List (Option Nat) →
    Option (String × List (Option Nat))
  | [], _, acc, _, bounds => some (acc, bounds.reverse)
  | _ :: rest, skip + 1, acc, afterWord, bounds => readPattern rest skip acc afterWord bounds
  | t :: rest, 0, acc, afterWord, bounds =>
    if t.text == "_" then
      let bound := match rest with
        | c :: n :: _ => if c.text == ":" && c.glued && n.glued then n.text.toNat? else none
        | _ => none
      readPattern rest (if bound.isSome then 2 else 0) (acc ++ "_") false (bound :: bounds)
    else if afterWord && !t.glued then none
    else readPattern rest 0 (acc ++ t.text) true bounds

/-- `#op` の後ろを読む。`left` `right` `none` は省略でき、省略すると `none`。 -/
def declaration (ops : Ops) (start : Pos) (s : State) : Except Error Ops := do
  let usage := "#op の後ろには、'65 left _+_' や '25 _:26 -> _:25' のように書きます"
  let p :: rest := s.toks | s.fail usage
  let some prec := p.text.toNat? | s.fail "優先順位の数が必要です"
  let (assoc, rest) := match rest with
    | a :: more => match parseAssoc a.text with
      | some x => (x, more)
      | none => (Assoc.none, rest)
    | [] => (Assoc.none, rest)
  if rest.isEmpty then s.fail usage
  let some (pattern, bounds) := readPattern rest 0 "" false []
    | State.fail { s with toks := rest } "演算子の形が読めません"
  let result : Except String Ops := do
    let o ← Op.ofPattern prec assoc pattern
    let ends := (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)
    let holes := o.names.length - 1 + ends
    if bounds.length != holes then throw "穴の数が合いません"
    let inner := (bounds.drop (if o.leftOpen then 1 else 0)).take (o.names.length - 1)
    if inner.any Option.isSome then throw "':数' は両端の穴にだけ書けます"
    ops.add { o with
      leftBound := if o.leftOpen then bounds.head?.join else none
      rightBound := if o.rightOpen then bounds.getLast?.join else none }
  match result with
  | .ok ops => return ops
  | .error m => throw ⟨start, s!"'{pattern}': {m}"⟩

/-- 前提を、トークンがなくなるまで並べて読む。 -/
def premises (ops : Lookup) (eof : Pos) : Nat → List Token → Except Error (List Tree)
  | _, [] => return []
  | 0, toks => State.fail ⟨toks, eof⟩ "前提が多すぎます"
  | fuel + 1, toks => do
    let (e, s) ← expr ops (fuelFor toks) 0 ⟨toks, eof⟩
    return e :: (← premises ops eof fuel s.toks)

/-- 前提の並びでは、改行か 3 つ以上の空白で離れたものは適用にしない。括弧の中は問わない。 -/
def detach (depth : Nat) (prev : Option Token) : List Token → List Token
  | [] => []
  | t :: rest =>
    let far := prev.any fun p =>
      p.span.stop.line < t.span.start.line || t.span.start.col ≥ p.span.stop.col + 3
    { t with detached := depth == 0 && far } :: detach (depthAfter depth t.text) (some t) rest

/-- 括弧の外の `sep` で区切る。 -/
def splitAll (sep : String) (depth : Nat) (acc : List Token) :
    List Token → List (List Token × Option Token)
  | [] => [(acc.reverse, none)]
  | t :: rest =>
    if depth == 0 && t.text == sep then (acc.reverse, some t) :: splitAll sep 0 [] rest
    else splitAll sep (depthAfter depth t.text) (t :: acc) rest

/-- 括弧の外にある最初の横線で、前後に分ける。 -/
def splitRule (depth : Nat) (acc : List Token) :
    List Token → Option (List Token × Token × List Token)
  | [] => none
  | t :: rest =>
    if depth == 0 && t.text == "---" &&
        (acc.head?.all fun prev => prev.span.stop.line < t.span.start.line) then
      some (acc.reverse, t, rest)
    else splitRule (depthAfter depth t.text) (t :: acc) rest

/-- 横線の後ろの、同じ行にあるのが規則の名前。`E-App` でも `(E-App)` でもよい。 -/
def ruleName (eof : Pos) (bar : Token) (after : List Token) :
    Except Error (String × List Token) := do
  let (line, rest) := after.span (·.span.start.line == bar.span.start.line)
  match line with
  | [] => return ("", rest)
  | first :: more =>
    let more' := if first.text == "(" && (more.getLast?.any (·.text == ")")) then more.dropLast else first :: more
    let (name, extra) := takePattern more' ""
    if name.isEmpty || !extra.isEmpty then State.fail ⟨line, eof⟩ "規則の名前は、空白なしの 1 語にします"
    if name.toList.any "()[]{},".toList.contains then State.fail ⟨line, eof⟩ "規則の名前に括弧や ',' は使えません"
    return (name, rest)

/-- 項目の末尾が `#name` で宣言した形の `(名前)` なら、切り離す。 -/
def trailingName (ops : Lookup) (item : List Token) : String × List Token :=
  match item.reverse with
  | close :: rev =>
    if close.text != ")" then ("", item) else
    let (inner, more) := rev.span (·.text != "(")
    match more with
    | _ :: prev :: before =>
      let (name, extra) := takePattern inner.reverse ""
      if extra.isEmpty && ops.isRuleName name then (name, (prev :: before).reverse) else ("", item)
    | _ => ("", item)
  | [] => ("", item)

/-- 項目の先頭が `#name` で宣言した形の `(名前)` なら、名前と残りに分ける。 -/
def leadingName (ops : Lookup) (item : List Token) : Option (String × List Token) :=
  match item with
  | openParen :: rest =>
    if openParen.text != "(" then none else
    let (inner, more) := rest.span (·.text != ")")
    match more with
    | _ :: next :: after =>
      let (name, extra) := takePattern inner ""
      if extra.isEmpty && ops.isRuleName name then some (name, next :: after) else none
    | _ => none
  | [] => none

/-- 先頭の名前を除いた項目を読む。 -/
def body (ops : Lookup) (eof : Pos) (item : List Token) : Except Error Tree := do
  let whole (toks : List Token) : Except Error Tree := do
    let (e, s) ← expr ops (fuelFor toks) 0 ⟨toks, eof⟩
    if !s.toks.isEmpty then s.fail "項目の終わり（';;' か改行）が必要です"
    return e
  let start := (item.head?.map (·.span.start)).getD eof
  match splitRule 0 [] item with
  | some (before, bar, after) =>
    let ps ← premises ops bar.span.start before.length (detach 0 none before)
    let (name, after) ← ruleName eof bar after
    let c ← whole after
    return .node ⟨start, c.ann.stop⟩ (.rule name) (ps ++ [c])
  | none =>
    let (name, item) := trailingName ops item
    -- 名前があれば、`where` がなくても前提のない規則
    let single : Except Error Tree := do
      let c ← whole item
      return if name.isEmpty then c else .node ⟨start, c.ann.stop⟩ (.rule name) [c]
    -- `#rule` で宣言した語があれば、`C where P1; P2` は前提 P1, P2 と結論 C の規則
    let some decl := (item.find? fun t => (ops.ruleOf t.text).isSome).bind (ops.ruleOf ·.text)
      | single
    let sep := decl.names.tail.headD ""
    match splitAll decl.lead 0 [] item with
    | [_] => single
    | (concl, some w) :: rest =>
      let body := item.drop (concl.length + 1)
      if rest.length > 1 then State.fail ⟨[w], eof⟩ s!"{decl.lead} が 2 つあります"
      if concl.isEmpty then State.fail ⟨item, eof⟩ s!"{decl.lead} の前に結論が必要です"
      let c ← whole concl
      let ps ← (splitAll sep 0 [] body).mapM fun (chunk, sep) => do
        match chunk with
        | [] => State.fail ⟨sep.toList, eof⟩ "前提が必要です"
        | _ => whole chunk
      let stop := (ps.getLast?.map (·.ann.stop)).getD eof
      return .node ⟨start, stop⟩ (.rule name) (ps ++ [c])
    | _ => single

/-- `_w_` の形から、間の語を取り出す。 -/
def infixWord (pattern : String) : Except String String := do
  match ← parsePattern pattern with
  | (true, true, [w]) => if w.isEmpty then throw "語が必要です" else return w
  | _ => throw s!"'{pattern}' は '_語_' の形にします"

/-- `#rule` の後ろを読む。`_where_ _;_ (_)` のように、規則の語、区切り、名前の有無。 -/
def ruleDeclaration (ops : Ops) (start : Pos) (s : State) : Except Error Ops := do
  let (word, rest) := takePattern s.toks ""
  let (sep, rest) := takePattern rest ""
  if sep.isEmpty || !rest.isEmpty then
    s.fail "#rule の後ろには、'_where_ _;_' のように書きます"
  match (do ops.addRule (← infixWord word) (← infixWord sep)) with
  | .ok ops => return ops
  | .error m => throw ⟨start, m⟩

/-- `#name` の後ろを読む。`(E-_)` は、`E-` で始まる名前。 -/
def nameDeclaration (ops : Ops) (s : State) : Except Error Ops := do
  let (pattern, rest) := takePattern s.toks ""
  let start := String.ofList ((pattern.toList.drop 1).dropLast.dropLast)
  if !rest.isEmpty || start.isEmpty || pattern != s!"({start}_)" then
    s.fail "#name の後ろには、'(E-_)' のように書きます"
  return ops.addName start

/-- 指示でない項目を 1 つ読む。名前は先頭にも末尾にも書けるが、両方は書けない。 -/
def term (ops : Lookup) (eof : Pos) (item : List Token) : Except Error Tree := do
  let (name, rest) := (leadingName ops item).getD ("", item)
  let tree ← body ops eof rest
  if name.isEmpty then return tree
  let start := (item.head?.map (·.span.start)).getD eof
  match tree with
  | .node sp (.rule "") cs => return .node ⟨start, sp.stop⟩ (.rule name) cs
  | .node _ (.rule other) _ => State.fail ⟨item, eof⟩ s!"規則の名前が 2 つあります: {name} と {other}"
  | c => return .node ⟨start, c.ann.stop⟩ (.rule name) [c]

def items' (mk : Ops → Lookup) (use : Ops → Pos → String → Except Error Ops) (fuel : Nat) (ops : Ops) (tbl : Lookup)
    (acc : Array Tree) (toks : List Token) :
    Except Error (Ops × List Tree) := do
  match fuel with
  | 0 => State.fail ⟨toks, ⟨1, 1⟩⟩ "項目が多すぎます"
  | fuel + 1 =>
    match toks with
    | [] => return (ops, acc.toList)
    | first :: _ =>
      let (item, rest) := nextItem toks
      let eof := (item.getLast?.map (·.span.stop)).getD first.span.start
      match item with
      | [] => State.fail ⟨toks, eof⟩ "';;' の前に項目がありません"
      | t :: body =>
        if t.text == "#" then
          match body with
          | d :: args =>
            if d.text == "rule" && d.glued then
              let ops ← ruleDeclaration ops t.span.start ⟨args, eof⟩
              items' mk use fuel ops (mk ops) acc rest
            else if d.text == "name" && d.glued then
              let ops ← nameDeclaration ops ⟨args, eof⟩
              items' mk use fuel ops (mk ops) acc rest
            else if d.text == "use" && d.glued then
              match args with
              | [name] =>
                let ops ← use ops t.span.start name.text
                items' mk use fuel ops (mk ops) acc rest
              | _ => State.fail ⟨args, eof⟩ "#use の後ろには、ファイル名を 1 語で書きます"
            else if d.text == "op" && d.glued then
              let ops ← declaration ops t.span.start ⟨args, eof⟩
              items' mk use fuel ops (mk ops) acc rest
            else State.fail ⟨body, eof⟩ "知らない指示です"
          | [] => State.fail ⟨[], eof⟩ "'#' の後ろに指示の名前が必要です"
        else
          let e ← term tbl eof item
          items' mk use fuel ops tbl (acc.push e) rest

/-- `#use` を `depth` 段まで辿って読む。読み込むファイルに書けるのは指示だけ。 -/
def file (mk : Ops → Lookup) (files : String → Option String) : Nat → Ops → String →
    Except Error (Ops × List Tree)
  | 0, _, _ => throw ⟨⟨1, 1⟩, "#use が深すぎます（循環しているかもしれません）"⟩
  | depth + 1, ops, src => do
    let use (ops : Ops) (pos : Pos) (name : String) : Except Error Ops := do
      let some text := files name | throw ⟨pos, s!"'{name}' が見つかりません"⟩
      match file mk files depth ops text with
      | .error e => throw ⟨pos, s!"{name}:{e}"⟩
      | .ok (ops, []) => return ops
      | .ok (_, t :: _) => throw ⟨pos, s!"{name}:{t.ann.start}: 読み込むファイルに書けるのは指示だけです"⟩
    let toks ← lex src
    let blank := (src.splitOn "\n").zipIdx.filterMap fun (l, i) =>
      if l.toList.all Char.isWhitespace then some (i + 1) else none
    items' mk use (toks.length + 1) ops (mk ops) #[] (markRuled (markPara blank [] toks))

end File

/-- ファイルを読み、できた演算子の表と項の列を返す。`files` は `#use` で読む中身。
表は連想配列で引く。`List` で探す `File.file Ops.lookup` と同じ（`parseProgram_eq`）。 -/
def parseProgram (src : String) (ops : Ops := [])
    (files : String → Option String := fun _ => none) : Except Error (Ops × List Tree) :=
  File.file Ops.index files 16 ops src

/-- `#use` で指定されている名前（読む前にファイルを集めるため）。 -/
def usedNames (src : String) : List String :=
  match lex src with
  | .error _ => []
  | .ok toks => go toks
where go : List Token → List String
  | h :: u :: n :: rest =>
    if h.text == "#" && u.text == "use" && u.glued then n.text :: go rest else go (u :: n :: rest)
  | _ => []

end Mixfix
