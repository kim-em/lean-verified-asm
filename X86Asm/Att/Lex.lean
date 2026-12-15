/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.X86

/-!
# The AT&T lexer

The tokens of one x86-64 instruction statement in GNU `as`'s AT&T syntax (GNU `as` manual,
"Symbol Names", "Integers", and the i386 nodes "AT&T Syntax versus Intel Syntax", "Instruction
Naming" and "Memory References"), for `X86Asm.Att.parseInstr`. It is total and pure.

* **Words** (symbol names and mnemonics): a letter, `_` or `.`, then letters, digits, `_`, `.`
  and `$`. A lone `.` is the location counter.
* **Quoted names**: a symbol name between double quotes, in which `\"` is a double quote and
  `\\` a backslash (the escapes the printer writes, `Names.quote`); a quoted `"."` is the
  symbol `.`, not the location counter. Any other escape, a control character, `@` (in no valid
  name, `Names.validName`), an empty name and a name ending in `\` are refused (in an instruction operand `as` reads the closing `\"` of
  `"a\\"` as an escaped quote, "unbalanced double quotes").
* **Registers**: `%`, optional spaces, then a name of letters and digits, lowercased (`as`
  accepts `%EAX` and `% eax`).
* **Numbers**: `0`, decimal (`[1-9][0-9]*`), octal (`0[0-7]+`), hexadecimal (`0x…`, `0X…`) and
  binary (`0b…`, `0B…`). A decimal followed by `b` or `f` (`1b`, `0f`, `0b`) is a local-label
  reference, refused; anything else that starts with a digit (`1_0`, `0o10`, `1.5`, `1e5`,
  `0x`) is refused too.
* **Modifiers**: `@` and a name (`@GOTPCREL`, `@tpoff`), lowercased (`as` accepts any case).
* **Pseudo-prefixes**: `{` name `}` (`{disp32}`), lowercased.
* **Punctuation**: `$ * , ( ) : + -`. Spaces and tabs separate tokens; every other character
  is refused (`/` is division to `as` on x86-64 GNU/Linux, and none of the other operators is
  in the printer's language).
-/

@[expose] public section

namespace X86Asm.Att

/-- A token. -/
inductive Tok where
  | word (s : String)
  | reg (name : String)
  | num (n : Nat)
  | punct (c : Char)
  | modifier (name : String)
  | pseudo (name : String)
  /-- A quoted symbol name, unescaped. -/
  | quoted (name : String)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Why a statement is refused. -/
inductive ParseError.Kind where
  | unsupportedCharacter (c : Char)
  | unsupportedNumber (token : String)
  | localLabelReference (token : String)
  /-- The tokens do not form an instruction (`expected …`). -/
  | syntax (message : String)
  /-- A mnemonic the printer never writes, under any relaxation. -/
  | unknownMnemonic (mnemonic : String)
  /-- A prefix the printer never writes (`repe`, `fs`, `data32`, `xacquire`). -/
  | unsupportedPrefix (name : String)
  /-- A pseudo-prefix the printer never writes (`{vex}`, `{load}`). -/
  | pseudoPrefix (name : String)
  /-- `movabs`, which Kraken's AST does not record. -/
  | movabs (mnemonic : String)
  /-- A mnemonic with an encoding suffix (`mov.s`, `.d8`, `.d32`). -/
  | mnemonicSuffix (mnemonic : String)
  /-- A known mnemonic, but no instruction prints as the statement. -/
  | noForm (mnemonic : String)
  /-- A mnemonic without its size suffix, and operands that do not determine the size. -/
  | ambiguous (mnemonic : String) (forms : List String)
  deriving DecidableEq, Repr, Inhabited

/-- A refusal, at a character offset in the statement. -/
structure ParseError where
  offset : Nat
  kind : ParseError.Kind
  deriving DecidableEq, Repr, Inhabited

def ParseError.Kind.describe : ParseError.Kind → String
  | .unsupportedCharacter c => s!"character {repr c} is not supported"
  | .unsupportedNumber t => s!"number `{t}` is not supported"
  | .localLabelReference t => s!"local-label reference `{t}` (labels are not supported)"
  | .syntax m => m
  | .unknownMnemonic m => s!"unknown or unsupported instruction `{m}`"
  | .unsupportedPrefix p => s!"prefix `{p}` is not supported"
  | .pseudoPrefix p => s!"pseudo-prefix `\{{p}}` is not supported here"
  | .movabs m => s!"`{m}` is not supported (Kraken's AST does not record `movabs`)"
  | .mnemonicSuffix m => s!"mnemonic `{m}` has an encoding suffix, which is not supported"
  | .noForm m => s!"no supported form of `{m}` has these operands"
  | .ambiguous m fs => s!"`{m}` needs a size suffix here: it could be any of {fs}"

instance : ToString ParseError where
  toString e := s!"column {e.offset + 1}: {e.kind.describe}"

def isWordStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '.'
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'

/-- The value of a token that starts with a digit (see the module documentation). -/
def number (s : String) : Except ParseError.Kind Nat :=
  let cs := s.toList
  let digits (base : Nat) (ds : List Char) : Option Nat :=
    ds.foldl (fun acc d => acc.bind fun v =>
      let k := if d.isDigit then d.toNat - '0'.toNat
        else if 'a' ≤ d.toLower && d.toLower ≤ 'f' then d.toLower.toNat - 'a'.toNat + 10 else 99
      if k < base then some (v * base + k) else none) (some 0)
  let bad : Except ParseError.Kind Nat := .error (.unsupportedNumber s)
  match cs with
  | ['0'] => .ok 0
  | '0' :: x :: ds =>
    if x == 'x' || x == 'X' then
      if ds.isEmpty then bad else (digits 16 ds).elim bad .ok
    else if (x == 'b' || x == 'B') && !ds.isEmpty then (digits 2 ds).elim bad .ok
    else if (x == 'b' || x == 'f') && ds.isEmpty then .error (.localLabelReference s)
    else (digits 8 (x :: ds)).elim bad .ok
  | _ =>
    match cs.getLast? with
    | some l =>
      let init := cs.dropLast
      if (l == 'b' || l == 'f') && !init.isEmpty && init.all Char.isDigit then
        .error (.localLabelReference s)
      else if cs.all Char.isDigit then (digits 10 cs).elim bad .ok
      else bad
    | none => bad

/-- The lexer's state: between tokens, or in a token started at an offset (characters kept
reversed). -/
inductive LexState where
  | start
  | word (at_ : Nat) (acc : List Char)
  | num (at_ : Nat) (acc : List Char)
  /-- After `%`, before the register name. -/
  | pct (at_ : Nat)
  | reg (at_ : Nat) (acc : List Char)
  /-- After `@`, before the modifier name. -/
  | atSign (at_ : Nat)
  | modifier (at_ : Nat) (acc : List Char)
  | brace (at_ : Nat) (acc : List Char)
  /-- In a quoted name; `esc`: after a backslash. -/
  | str (at_ : Nat) (acc : List Char) (esc : Bool)

abbrev Toks := Array (Tok × Nat)

/-- A character between tokens. -/
def startChar (c : Char) (i : Nat) (out : Toks) : Except ParseError (LexState × Toks) :=
  if c == ' ' || c == '\t' then .ok (.start, out)
  else if isWordStart c then .ok (.word i [c], out)
  else if c.isDigit then .ok (.num i [c], out)
  else if c == '%' then .ok (.pct i, out)
  else if c == '@' then .ok (.atSign i, out)
  else if c == '{' then .ok (.brace i [], out)
  else if c == '"' then .ok (.str i [] false, out)
  else if "$*,():+-".contains c then .ok (.start, out.push (.punct c, i))
  else .error ⟨i, .unsupportedCharacter c⟩

/-- The token a state ends with, if any. -/
def finish (st : LexState) (out : Toks) (endAt : Nat) : Except ParseError Toks :=
  match st with
  | .start => .ok out
  | .word i acc => .ok (out.push (.word (String.ofList acc.reverse), i))
  | .num i acc =>
    match number (String.ofList acc.reverse) with
    | .ok n => .ok (out.push (.num n, i))
    | .error k => .error ⟨i, k⟩
  | .pct _ => .error ⟨endAt, .syntax "expected a register name after `%`"⟩
  | .reg i acc => .ok (out.push (.reg (String.ofList acc.reverse).toLower, i))
  | .atSign _ => .error ⟨endAt, .syntax "expected a modifier name after `@`"⟩
  | .modifier i acc => .ok (out.push (.modifier (String.ofList acc.reverse).toLower, i))
  | .brace i _ => .error ⟨i, .syntax "unterminated `{`"⟩
  | .str i _ _ => .error ⟨i, .syntax "unterminated quoted name"⟩

/-- Lex the characters (with their offsets); `n` is the offset of the end. -/
def lexAux (n : Nat) : List (Char × Nat) → LexState → Toks → Except ParseError Toks
  | [], st, out => finish st out n
  | (c, i) :: rest, st, out =>
    match st with
    | .start => do let (st', out') ← startChar c i out; lexAux n rest st' out'
    | .word j acc =>
      if isWordChar c then lexAux n rest (.word j (c :: acc)) out
      else do let out ← finish st out i; let (st', out') ← startChar c i out; lexAux n rest st' out'
    | .num j acc =>
      if isWordChar c then lexAux n rest (.num j (c :: acc)) out
      else do let out ← finish st out i; let (st', out') ← startChar c i out; lexAux n rest st' out'
    | .pct j =>
      if c == ' ' || c == '\t' then lexAux n rest (.pct j) out
      else if c.isAlpha then lexAux n rest (.reg j [c]) out
      else .error ⟨i, .syntax "expected a register name after `%`"⟩
    | .reg j acc =>
      if c.isAlphanum then lexAux n rest (.reg j (c :: acc)) out
      else do let out ← finish st out i; let (st', out') ← startChar c i out; lexAux n rest st' out'
    | .atSign j =>
      if c.isAlpha then lexAux n rest (.modifier j [c]) out
      else .error ⟨i, .syntax "expected a modifier name after `@`"⟩
    | .modifier j acc =>
      if c.isAlphanum then lexAux n rest (.modifier j (c :: acc)) out
      else do let out ← finish st out i; let (st', out') ← startChar c i out; lexAux n rest st' out'
    | .brace j acc =>
      if c == '}' then
        if acc.isEmpty then .error ⟨j, .syntax "empty `{}`"⟩
        else lexAux n rest .start (out.push (.pseudo (String.ofList acc.reverse).toLower, j))
      else if c.isAlphanum then lexAux n rest (.brace j (c :: acc)) out
      else .error ⟨i, .unsupportedCharacter c⟩
    | .str j acc esc =>
      if esc then
        if c == '"' || c == '\\' then lexAux n rest (.str j (c :: acc) false) out
        else .error ⟨i, .syntax "unsupported escape in a quoted name (only `\\\"` and `\\\\`)"⟩
      else if c == '\\' then lexAux n rest (.str j acc true) out
      else if c == '"' then
        if acc.isEmpty then .error ⟨j, .syntax "empty quoted name"⟩
        else if acc.head? == some '\\' then
          .error ⟨j, .syntax "a quoted name may not end in `\\` (`as` misreads it in an operand)"⟩
        else lexAux n rest .start (out.push (.quoted (String.ofList acc.reverse), j))
      -- `@` is in no valid name (`Names.validName`); `as` reads a modifier even inside quotes.
      else if c.toNat < 0x20 || c.toNat == 0x7f || c == '@' then
        .error ⟨i, .unsupportedCharacter c⟩
      else lexAux n rest (.str j (c :: acc) false) out

/-- The tokens of a statement, each with its character offset. -/
def lex (s : String) : Except ParseError Toks :=
  lexAux s.length s.toList.zipIdx .start #[]

end X86Asm.Att
