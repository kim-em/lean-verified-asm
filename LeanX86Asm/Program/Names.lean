/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.Basic

/-!
# Symbol names, quoting and local labels

GNU `as` (manual, *Symbol Names*) accepts unquoted symbol names made of letters, digits, `_`, `.`
and (on most targets) `$`, not starting with a digit. Any other name may be written between
double quotes, in which `\"` stands for a double quote and `\\` for a backslash. `as` 2.41
warns about any other backslash escape in a quoted name ("behavior may change in the future"),
so names are restricted to characters that need no other escape.

* A name is **valid** (`validName`) when it is non-empty and contains no ASCII control character
  (U+0000–U+001F, U+007F) and no `@`. Every other Unicode character is allowed and emitted as
  UTF-8. `@` is excluded because `as` reads relocation suffixes (`@GOTPCREL`, `@PLT`, …) even
  inside quoted names in operands, and symbol versions (`name@VERSION`) in definitions.
* A name is **plain** (`isPlain`) when it can be written unquoted: it starts with an ASCII
  letter or `_`, or with `.L`, and continues with ASCII letters, digits, `_` and `.`. Names
  starting with any other `.` are quoted too, to keep them apart from directives and `.`.
* `quote` writes a name as `as` source: plain names as they are, others quoted.

Local labels start with `.L`: on ELF, `as` keeps such labels out of the symbol table. Symbols
may not start with `.L` (enforced by the checker), so local labels never collide with symbols.
`LabelGen` hands out the labels of one function as `.L<fn>_<n>`, where `fn` is the function's
index in the program and `n` counts up; distinct functions therefore never share a label. Names
`.L<digit>…` are reserved for `LabelGen`; library-generated program-wide labels (constant pools,
jump tables) use `.L<letter>…` prefixes documented with their building blocks.
-/

@[expose] public section

namespace LeanX86Asm.Names

/-- ASCII letters. -/
def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- ASCII decimal digits. -/
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Characters allowed after the first in an unquoted name. -/
def isPlainChar (c : Char) : Bool := isAsciiAlpha c || isAsciiDigit c || c == '_' || c == '.'

/-- ASCII control characters, which no name may contain. -/
def isControl (c : Char) : Bool := c.toNat < 0x20 || c.toNat == 0x7f

/-- A name `as` can represent (unquoted or quoted): non-empty, without control characters or
`@`. -/
def validName (s : String) : Bool := !s.isEmpty && s.toList.all fun c => !isControl c && c != '@'

/-- A local label: starts with `.L`. Not a symbol; kept out of the ELF symbol table. -/
def isLocalLabel (s : String) : Bool := s.startsWith ".L"

/-- A name that can be written without quotes. -/
def isPlain (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    let start := isAsciiAlpha c || c == '_' || (c == '.' && cs.head? == some 'L')
    start && cs.all isPlainChar

/-- `s` as GNU `as` source: unchanged when plain, otherwise in double quotes with `"` and `\`
escaped by a backslash. Only meaningful for valid names. -/
def quote (s : String) : String :=
  if isPlain s then s
  else
    let body := s.toList.foldl (init := "") fun acc c =>
      if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\" else acc.push c
    "\"" ++ body ++ "\""

/-- Characters an unquoted section name may contain (letters, digits, `_`, `.`, `-`). -/
def isSectionChar (c : Char) : Bool := isPlainChar c || c == '-'

/-- A section name, quoted unless it consists of `isSectionChar` characters only. -/
def quoteSection (s : String) : String :=
  if !s.isEmpty && s.toList.all isSectionChar then s
  else
    let body := s.toList.foldl (init := "") fun acc c =>
      if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\" else acc.push c
    "\"" ++ body ++ "\""

/-- The `n`-th local label of the function with index `fn`: `.L<fn>_<n>`. -/
def localLabel (fn n : Nat) : Kraken.Label := s!".L{fn}_{n}"

/-- A generator of fresh local labels for one function. -/
structure LabelGen where
  /-- The function's index in the program; distinct functions must use distinct indices. -/
  fn : Nat
  /-- The number of labels handed out so far. -/
  next : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace LabelGen

/-- The generator for function `fn`. -/
def forFunction (fn : Nat) : LabelGen := { fn }

/-- A fresh label and the advanced generator. -/
def fresh (g : LabelGen) : Kraken.Label × LabelGen := (localLabel g.fn g.next, { g with next := g.next + 1 })

end LabelGen

end LeanX86Asm.Names
