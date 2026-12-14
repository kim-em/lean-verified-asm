/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import Kraken.X64.Parser
import Lean.Data.Json

/-!
# `inline-asm-kraken-diff CORPUS`

A differential test of `X86Asm.Att.parseInstr` against Kraken's own AT&T parser
(`Kraken.X64.Parser.parse`, which elaborates in the interpreter at run time; it is used only
here, outside the library). Every statement of every template of the inline-asm corpus (split by
`InlineAsm.lex`) and its printing, when ours accepts it, are given to both parsers; where both
accept a statement, they must give the same instruction, except for the disagreements `known`
lists, each a gap of Kraken's parser (`docs/KRAKEN.md`, IA2 and IA3). Kraken's parser knows lower
case only, so a statement it refuses is retried with its case-insensitive parts (prefixes,
mnemonic, register names) in lower case, symbols keeping theirs (an accepted result must still
agree). Prints the counts; exit 1 on any other disagreement.
-/

open Lean X86Asm

def kraken (text : String) : IO (Option Instr) := do
  try
    match ← Kraken.X64.Parser.parse text with
    | [.instr i] => return some i
    | _ => return none
  catch _ => return none

/-- `text` with its prefixes, mnemonic and register names lowercased. -/
def lowerInsensitive (text : String) : String :=
  match Att.lex text >>= fun ts => Att.split ts.toList text.length with
  | .error _ => text
  | .ok sp =>
    let headEnd := sp.mnemonicAt + sp.mnemonic.length
    let (cs, _) := text.toList.zipIdx.foldl (fun (acc, inReg) (c, k) =>
      let inReg := c == '%' || (inReg && (c.isAlphanum || c == ' '))
      (acc.push (if k < headEnd || inReg then c.toLower else c), inReg)) (#[], false)
    String.ofList cs.toList

/-- A disagreement explained by a gap of Kraken's parser: `--` starts a Lean comment there
(IA2), it drops pseudo-prefixes (IA3), and it reads the printer's `jmp .+N` / `call .+N` for a
`.rel (.int64 k)` as a target relative to the end of the instruction (IA3). -/
def known (text : String) (ours theirs : Instr) : Option String :=
  let isInt : Instr → Bool
    | .regular _ _ (.jmp (.rel (.int64 _)) _) _ | .regular _ _ (.call (.rel (.int64 _)) _) _ => true
    | _ => false
  let isRel : Instr → Bool
    | .regular _ _ (.jmp (.rel (.sub _ .after_current_instruction)) _) _
    | .regular _ _ (.call (.rel (.sub _ .after_current_instruction)) _) _ => true
    | _ => false
  if (text.splitOn "--").length > 1 then some "IA2: `--` is a Lean comment to Kraken's parser"
  else if text.contains '{' then some "IA3: Kraken's parser drops pseudo-prefixes"
  else if isInt ours && isRel theirs then some "IA3: Kraken's parser reads `.+N` as an expression"
  else none

def main (args : List String) : IO UInt32 := do
  let [corpus] := args | IO.eprintln "usage: inline-asm-kraken-diff CORPUS"; return 1
  let .ok (.arr entries) := Json.parse (← IO.FS.readFile corpus)
    | IO.eprintln "inline-asm-kraken-diff: the corpus is not a JSON array"; return 1
  let mut texts : Array String := #[]
  for e in entries do
    let .ok t := e.getObjValAs? String "template" | continue
    let .ok stmts := InlineAsm.lex t | continue
    for s in stmts do
      let text := s.text
      texts := texts.push text
      if let .ok i := Att.parseInstr text then texts := texts.push (Att.print i)
  let all := texts.toList.eraseDups
  let mut both := 0
  let mut oursOnly := 0
  let mut krakenOnly := 0
  let mut neither := 0
  let mut bad := 0
  let mut explained := 0
  for text in all do
    let ours := Att.parseInstr text
    let theirs ← match ← kraken text with
      | some i => pure (some i)
      | none => kraken (lowerInsensitive text)
    match ours, theirs with
    | .ok i, some j =>
      both := both + 1
      unless i == j do
        match known text i j with
        | some why =>
          explained := explained + 1
          IO.println s!"known: `{text}`: ours `{Att.print i}`, Kraken's `{Att.print j}` ({why})"
        | none =>
          bad := bad + 1
          IO.eprintln s!"FAIL: `{text}`: ours `{Att.print i}` {repr i}, Kraken's `{Att.print j}` {repr j}"
    | .ok _, none => oursOnly := oursOnly + 1; IO.println s!"ours only: `{text}`"
    | .error e, some j =>
      krakenOnly := krakenOnly + 1
      IO.println s!"Kraken's only: `{text}` (ours: {e}; Kraken's: `{Att.print j}`)"
    | .error _, none => neither := neither + 1
  IO.println s!"inline-asm-kraken-diff: {all.length} statements: {both} accepted by both ({explained} disagreeing by a known gap of Kraken's parser, {bad} otherwise), {oursOnly} by ours only, {krakenOnly} by Kraken's only, {neither} by neither"
  return if bad == 0 && both > 0 then 0 else 1
