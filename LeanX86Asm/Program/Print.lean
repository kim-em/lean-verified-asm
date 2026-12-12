/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.Names

/-!
# Printing programs as GNU `as` source

`Program.print` writes a `Program x86_64` as AT&T-syntax GNU assembler source. Instructions are
printed by Kraken's printer (`Kraken.X64.ATT.instr`); everything else — sections, symbol
attributes, data, alignment, line information, CFI and the ELF notes — is printed here.

The output has this shape, in this order:

1. `.file n "name"` for each source file (numbered from 1);
2. the symbol declarations, in symbol-table order: `.globl`/`.weak` (or `.local` for a local
   common symbol), `.hidden`/`.protected`/`.internal`, and `.type` for each symbol defined here
   whose type is not `notype`;
3. each section fragment, in order: a `.section` directive with the section's flags, type and
   entry size, then its items;
4. `.size` for each symbol defined at a label, and `.comm` for each common symbol;
5. `.section .note.GNU-stack,"",@progbits` (always);
6. with `cet`, a `.note.gnu.property` note (x86-64 psABI) declaring IBT, and SHSTK when
   `shstk` is also set.

The printer does not check the program; see `LeanX86Asm.Check`. In particular, Kraken's
instruction printer writes labels unquoted, so the checker rejects instructions that refer to
names needing quotes (a gap recorded in `docs/KRAKEN.md`).
-/

@[expose] public section

namespace LeanX86Asm

open Names

/-- Printer options. -/
structure PrintOptions where
  /-- Emit the `.note.gnu.property` note declaring Intel CET IBT (`--cet`). -/
  cet : Bool := false
  /-- Also declare SHSTK (shadow-stack compatibility) in the note. Only set this when every
  function in the object is shadow-stack compatible; the checker that establishes this is later
  work (milestone 11). Ignored without `cet`. -/
  shstk : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Print

/-- Two-digit octal escapes would be ambiguous before a digit, so every escape has three. -/
def octal3 (n : Nat) : String :=
  "\\" ++ String.ofList [Char.ofNat (48 + n / 64 % 8), Char.ofNat (48 + n / 8 % 8),
    Char.ofNat (48 + n % 8)]

/-- One byte inside a GNU `as` string literal: printable ASCII as itself, except `"` and `\`
(backslash-escaped), and every other byte as a three-digit octal escape. -/
def escapeByte (b : UInt8) : String :=
  if b == 0x22 then "\\\""
  else if b == 0x5c then "\\\\"
  else if 0x20 ≤ b && b < 0x7f then String.singleton (Char.ofNat b.toNat)
  else octal3 b.toNat

/-- A GNU `as` string literal holding exactly `bs`. -/
def stringLit (bs : List UInt8) : String :=
  "\"" ++ String.join (bs.map escapeByte) ++ "\""

/-- Splits a list into chunks of `n > 0` elements. -/
def chunks {α} (n : Nat) (l : List α) : List (List α) :=
  if n = 0 then [l] else go n l (l.length + 1)
where
  go (n : Nat) (l : List α) : Nat → List (List α)
    | 0 => []
    | fuel + 1 => if l.isEmpty then [] else l.take n :: go n (l.drop n) fuel

/-- Printable ASCII. -/
def isPrintable (b : UInt8) : Bool := 0x20 ≤ b && b < 0x7f

/-- Hexadecimal byte, `0x..`. -/
def hexByte (b : UInt8) : String :=
  let d (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  "0x" ++ String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- Raw bytes: as `.ascii` lines (64 bytes each) when at least half the bytes are printable,
otherwise as `.byte` lines (16 bytes each). Either form reproduces the bytes exactly. -/
def byteLines (b : ByteArray) : List String :=
  let bs := b.toList
  if bs.isEmpty then []
  else if 2 * (bs.filter isPrintable).length ≥ bs.length then
    (chunks 64 bs).map fun c => "\t.ascii " ++ stringLit c
  else
    (chunks 16 bs).map fun c => "\t.byte " ++ ", ".intercalate (c.map hexByte)

/-- An `Int64` literal. The most negative value is written as an expression, since its
magnitude is not a 64-bit literal. -/
def int64Lit (i : Int64) : String :=
  if i == Int64.minValue then "(-9223372036854775807-1)"
  else if i < 0 then s!"({i})" else toString i

/-- A constant expression in a data word of `size` bytes. Names are quoted when needed,
`before_current_instruction` is `.` (the word's address) and `after_current_instruction` is
`(.+size)`. Right operands of `+`/`-` are parenthesised when compound, so the printed
expression has the AST's structure (`as` evaluates `+` and `-` left to right). -/
def const (size : Nat) (e : ConstExpr) (paren : Bool := false) : String :=
  match e with
  | .label l => quote l
  | .int64 i => int64Lit i
  | .before_current_instruction => "."
  | .after_current_instruction => s!"(.+{size})"
  | .add a b => wrap s!"{const size a}+{const size b true}"
  | .sub a b => wrap s!"{const size a}-{const size b true}"
where
  wrap (s : String) : String := if paren then "(" ++ s ++ ")" else s

/-- The flag string of a `.section` directive. -/
def flagString (f : SectionFlags) : String :=
  (if f.alloc then "a" else "") ++ (if f.write then "w" else "") ++ (if f.exec then "x" else "") ++
  (if f.merge then "M" else "") ++ (if f.strings then "S" else "") ++ (if f.tls then "T" else "")

/-- The `.section` directive for a section. -/
def sectionDirective (s : SectionName) : String :=
  let f := s.flags
  let ty := if f.nobits then "@nobits" else "@progbits"
  let ent := if f.merge then s!",{f.entsize}" else ""
  s!"\t.section {quoteSection s.name},\"{flagString f}\",{ty}{ent}"

/-- A `.cfi_*` directive. -/
def cfi : CfiDirective → String
  | .startproc => "\t.cfi_startproc"
  | .endproc => "\t.cfi_endproc"
  | .defCfa r o => s!"\t.cfi_def_cfa {r}, {o}"
  | .defCfaRegister r => s!"\t.cfi_def_cfa_register {r}"
  | .defCfaOffset o => s!"\t.cfi_def_cfa_offset {o}"
  | .offset r o => s!"\t.cfi_offset {r}, {o}"
  | .restore r => s!"\t.cfi_restore {r}"
  | .rememberState => "\t.cfi_remember_state"
  | .restoreState => "\t.cfi_restore_state"

/-- The lines of one item of a section `s`. -/
def item (s : SectionName) : Item x86_64 → List String
  | .kraken (.instr i) => ["\t" ++ Kraken.X64.ATT.instr i]
  | .kraken (.label l) => [quote l ++ ":"]
  | .kraken (.byteArray b) => byteLines b
  | .kraken (.word n e) => [s!"\t{_root_.dataWordDirective n} {const n e}"]
  | .zero 0 => []
  | .zero n => [s!"\t.zero {n}"]
  -- In code sections `as` pads with no-ops, in `@nobits` sections there is nothing to fill.
  | .align k => [if s.isCode || s.isNobits then s!"\t.p2align {k}" else s!"\t.p2align {k},0"]
  | .loc f l c => [s!"\t.loc {f} {l} {c}"]
  | .cfi c => [cfi c]

/-- The lines of a section fragment. -/
def «section» (s : Section x86_64) : List String :=
  sectionDirective s.name :: s.items.flatMap (item s.name)

/-- Declarations preceding the sections. -/
def symbolDecls (s : Symbol) : List String :=
  let n := quote s.name
  let bind := match s.binding, s.definition with
    | .global, _ => [s!"\t.globl {n}"]
    | .weak, _ => [s!"\t.weak {n}"]
    | .local, some (.common _ _) => [s!"\t.local {n}"]
    | .local, _ => []
  let vis := match s.visibility with
    | .default => []
    | .protected => [s!"\t.protected {n}"]
    | .hidden => [s!"\t.hidden {n}"]
    | .internal => [s!"\t.internal {n}"]
  let ty := match s.definition, s.type with
    | none, _ | _, .notype => []
    | some _, .function => [s!"\t.type {n}, @function"]
    | some _, .object => [s!"\t.type {n}, @object"]
    | some _, .tlsObject => [s!"\t.type {n}, @tls_object"]
  bind ++ vis ++ ty

/-- Definitions following the sections: sizes and common symbols. -/
def symbolDefs (s : Symbol) : List String :=
  let n := quote s.name
  match s.definition with
  | none => []
  | some (.atLabel (.bytes k) _) => [s!"\t.size {n}, {k}"]
  | some (.atLabel (.untilLabel e) _) => [s!"\t.size {n}, {quote e}-{n}"]
  | some (.common size align) => [s!"\t.comm {n}, {size}, {align}"]

/-- The `.note.gnu.property` note (x86-64 psABI, *Program Property*): one
`NT_GNU_PROPERTY_TYPE_0` note owned by `"GNU"` holding `GNU_PROPERTY_X86_FEATURE_1_AND`
(`0xc0000002`) with bit 0 (IBT) and, with `shstk`, bit 1 (SHSTK), padded to 8 bytes. -/
def cetNote (shstk : Bool) : List String :=
  [ "\t.section .note.gnu.property,\"a\",@note",
    "\t.p2align 3",
    "\t.long 4",            -- n_namesz: "GNU\0"
    "\t.long 16",           -- n_descsz: pr_type, pr_datasz, pr_data, padding
    "\t.long 5",            -- n_type: NT_GNU_PROPERTY_TYPE_0
    "\t.ascii \"GNU\\000\"",
    "\t.long 0xc0000002",   -- pr_type: GNU_PROPERTY_X86_FEATURE_1_AND
    "\t.long 4",            -- pr_datasz
    s!"\t.long {if shstk then 3 else 1}", -- IBT (1), SHSTK (2)
    "\t.long 0" ]           -- padding to 8 bytes

end Print

/-- The program as GNU `as` AT&T source (see the module documentation for the layout). -/
def Program.print (p : Program x86_64) (opts : PrintOptions := {}) : String :=
  let files := p.files.zipIdx.map fun (f, i) => s!"\t.file {i + 1} {Print.stringLit f.toUTF8.toList}"
  let lines := files ++ p.symbols.flatMap Print.symbolDecls ++ p.sections.flatMap Print.section ++
    p.symbols.flatMap Print.symbolDefs ++ ["\t.section .note.GNU-stack,\"\",@progbits"] ++
    (if opts.cet then Print.cetNote opts.shstk else [])
  String.join (lines.map (· ++ "\n"))

end LeanX86Asm
