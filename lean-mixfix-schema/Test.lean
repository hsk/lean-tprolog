import MixfixSchema
import MixfixSchema.Up
import MixfixTransform

open Mixfix

def main : IO UInt32 := do
  let std ← IO.FS.readFile "../lean-mixfix/lib/std.mf"
  let own ← IO.FS.readFile "lib/schema.mf"
  let files : String → Option String := fun n => [("std", std), ("schema", own)].lookup n
  let .ok (ops, defs) := parseProgram
      "#use std\n#use schema\nm ::= int | m + m | m * m\ns ::= ident | (s | s) | i\nb ::= block[m, many[s]]\nc ::= d\nd ::= c | leaf | - d" [] files
    | IO.println "NG スキーマが読めません"; return 1
  let .ok g := Schema.ofItems defs | IO.println "NG 文法にできません"; return 1
  let cases := [("m", "1*2+(3+4)*5", true), ("m", "a", false), ("m", "1-2", false),
      ("s", "x | y", true), ("s", "i", true), ("s", "x | 1", false),
      ("b", "block[1]", true), ("b", "block[1+2, x, y]", true), ("b", "block[x]", false), ("b", "block[]", false),
      ("c", "leaf", true), ("c", "- - leaf", true), ("c", "other", false),
      -- 定義した名前そのもの、`many[..]` という木は当てはまらない
      ("m", "m", false), ("b", "block[1, many[x]]", false)]
  let mut failures := 0
  for (start, src, want) in cases do
    match parse ops src with
    | .ok t =>
      if Schema.accepts g start t.erase != want then
        failures := failures + 1; IO.println s!"NG {start} {src}（期待 {want}）"
      -- 下から計算する検査器も同じ答え。翻訳は検証を通る
      if !(Schema.valid g start (Schema.compile g start) && Schema.validIndex (Schema.compile g start)) then
        failures := failures + 1; IO.println s!"NG 翻訳が検証を通らない: {start}"
      if Schema.acceptsUp g start t.erase != want then
        failures := failures + 1; IO.println s!"NG 下から {start} {src}（期待 {want}）"
    | .error e => failures := failures + 1; IO.println s!"NG {src}: {e}"
  -- 変換
  let header := "#use std\n#use schema\nir ::= lit[int] | add[ir, ir] | mul[ir, ir]\n"
  let .ok (ops2, d2) := parseProgram (header ++
      "e : ir ::= x:int => lit[x] | a:e + b:e => add[a, b] | a:e * b:e => mul[a, b] | - a:e => mul[lit[0], a]") [] files
    | IO.println "NG 変換が読めません"; return 1
  let .ok g2 := Schema.ofItems d2 | IO.println "NG 文法"; return 1
  let .ok tr := Schema.transOfItems d2 | IO.println "NG 変換"; return 1
  let mut extra := 1
  if !Schema.wellTyped g2 tr then failures := failures + 1; IO.println "NG 型の検査が通らない"
  for (src, want) in [("1 + 2 * 3", some "add[lit[1], mul[lit[2], lit[3]]]"),
      ("- 4", some "mul[lit[0], lit[4]]"), ("a + 1", none), ("1 - 2", none)] do
    extra := extra + 1
    let got := match parse ops2 src with
      | .ok t => (Schema.transform tr "e" t.erase).bind fun u => (print ops2 u).toOption
      | .error _ => none
    if got != want then failures := failures + 1; IO.println s!"NG 変換 {src}: {got}"
  -- 型が合わない定義は断る
  for bad in ["e : ir ::= x:int => x", "e : ir ::= x:int => lit[y]", "e : ir ::= a:e + b:e => add[a]",
      "e : ir ::= x:ident => lit[x]", "e : ir ::= x:nothing => lit[0]"] do
    extra := extra + 1
    let .ok (_, d) := parseProgram (header ++ bad) [] files | failures := failures + 1; continue
    let .ok g := Schema.ofItems d | failures := failures + 1; continue
    let .ok tr := Schema.transOfItems d | failures := failures + 1; continue
    if Schema.wellTyped g tr then failures := failures + 1; IO.println s!"NG 通ってしまった: {bad}"
  -- 最後の `many[q]` は、残りの型紙がそれぞれ `q` に当てはまる
  let header2 := "#use std\n#use schema\nir ::= lit[int] | seq[many[ir]]\n"
  for (rule, want) in [("e : ir ::= x:int => seq[lit[x], lit[x]]", true), ("e : ir ::= x:int => seq[]", true),
      ("e : ir ::= x:int => seq[many[lit[x]]]", false)] do
    extra := extra + 1
    let .ok (_, d) := parseProgram (header2 ++ rule) [] files | failures := failures + 1; continue
    let .ok g := Schema.ofItems d | failures := failures + 1; continue
    let .ok tr := Schema.transOfItems d | failures := failures + 1; continue
    if Schema.wellTyped g tr != want then failures := failures + 1; IO.println s!"NG 型の検査 {rule}（期待 {want}）"
  IO.println s!"変換 {extra} 件"
  IO.println s!"{cases.length} 件中 {failures} 件が失敗"
  return if failures == 0 then 0 else 1
