/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Kraken

/-!
# Assembly programs

An assembly program is a list of sections and a symbol table. Each section's body is a list of
items: Kraken directives (instructions, labels, bytes and symbolic data words) plus the few
things Kraken's `Directive` lacks — zero fill, alignment, debug line information and CFI.

The layer is parametrised by an `Arch`, which supplies the instruction and constant types. Only
`x86_64` (over `Kraken.X64`) exists so far. See `docs/ASM.md` for the full description.
-/

@[expose] public section

namespace LeanX86Asm

/-- What a target architecture supplies to the program layer. Later milestones add the printer,
encoder, features, relocation kinds, code models and CFI register numbering. -/
structure Arch where
  /-- Real instructions. -/
  Instr : Type
  /-- Symbolic constants in instructions and data words. -/
  Const : Type
  /-- The symbolic constant naming a label. -/
  label : Kraken.Label → Const
  /-- The labels an instruction refers to (the checker resolves them). -/
  instrLabels : Instr → List Kraken.Label
  /-- The labels a constant refers to. -/
  constLabels : Const → List Kraken.Label

/-- x86-64 over Kraken's AST (whose `Instr` and `ConstExpr` live in the root namespace). -/
def x86_64 : Arch where
  Instr := _root_.Instr
  Const := _root_.ConstExpr
  label := .label
  instrLabels := _root_.Instr.usedLabels
  constLabels := _root_.ConstExpr.usedLabels

/-- Symbol binding (`.globl`, `.weak`, or neither). -/
inductive Binding where
  | «local» | global | weak
  deriving DecidableEq, Repr, Inhabited

/-- ELF symbol visibility. -/
inductive Visibility where
  | default | «protected» | hidden | internal
  deriving DecidableEq, Repr, Inhabited

/-- ELF symbol type, emitted as `.type sym, @function` etc. -/
inductive SymType where
  | function | object | tlsObject | notype
  deriving DecidableEq, Repr, Inhabited

/-- Section flags beyond those implied by a standard section's name. -/
structure SectionFlags where
  alloc : Bool := true
  write : Bool := false
  exec : Bool := false
  merge : Bool := false
  strings : Bool := false
  tls : Bool := false
  /-- Entry size for mergeable sections. -/
  entsize : Nat := 0
  /-- `@nobits` (no file contents, like `.bss`) rather than `@progbits`. -/
  nobits : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The sections a program can place items in. -/
inductive SectionName where
  | text | data | rodata
  /-- `.rodata.str1.1`: mergeable NUL-terminated strings. -/
  | rodataStr
  /-- `.rodata.cst8` / `.rodata.cst16`: mergeable constants of 8 or 16 bytes. -/
  | rodataCst8 | rodataCst16
  | bss | tdata | tbss
  /-- A custom named section. -/
  | custom (name : String) (flags : SectionFlags)
  deriving DecidableEq, Repr, Inhabited

namespace SectionName

/-- The ELF section name. -/
def name : SectionName → String
  | .text => ".text" | .data => ".data" | .rodata => ".rodata"
  | .rodataStr => ".rodata.str1.1" | .rodataCst8 => ".rodata.cst8"
  | .rodataCst16 => ".rodata.cst16" | .bss => ".bss" | .tdata => ".tdata" | .tbss => ".tbss"
  | .custom n _ => n

/-- The section's flags: fixed for the standard sections, given for custom ones. -/
def flags : SectionName → SectionFlags
  | .text => { exec := true }
  | .data => { write := true }
  | .rodata => {}
  | .rodataStr => { merge := true, strings := true, entsize := 1 }
  | .rodataCst8 => { merge := true, entsize := 8 }
  | .rodataCst16 => { merge := true, entsize := 16 }
  | .bss => { write := true, nobits := true }
  | .tdata => { write := true, tls := true }
  | .tbss => { write := true, tls := true, nobits := true }
  | .custom _ f => f

/-- Code sections (executable): the only ones that may contain instructions. -/
def isCode (s : SectionName) : Bool := s.flags.exec

/-- `@nobits` sections (`.bss`, `.tbss`, …): only zero fill, alignment and labels. -/
def isNobits (s : SectionName) : Bool := s.flags.nobits

/-- Thread-local sections (`.tdata`, `.tbss`, …). -/
def isTls (s : SectionName) : Bool := s.flags.tls

/-- The names of the standard sections, which custom sections may not reuse. -/
def standardNames : List String :=
  [".text", ".data", ".rodata", ".rodata.str1.1", ".rodata.cst8", ".rodata.cst16", ".bss",
    ".tdata", ".tbss"]

end SectionName

/-- `.cfi_*` directives. Generated from frame descriptions (milestone 5). -/
inductive CfiDirective where
  | startproc | endproc
  | defCfa (reg : Nat) (offset : Int)
  | defCfaRegister (reg : Nat)
  | defCfaOffset (offset : Int)
  | offset (reg : Nat) (offset : Int)
  | restore (reg : Nat)
  | rememberState | restoreState
  deriving DecidableEq, Repr, Inhabited

/-- An item of a section body. -/
inductive Item (A : Arch) where
  /-- A Kraken directive: an instruction, a label, raw bytes, or a symbolic data word. -/
  | kraken (d : Kraken.Directive A.Instr A.Const)
  /-- `n` zero bytes. The only data allowed in `@nobits` sections. -/
  | zero (n : Nat)
  /-- Pad to a multiple of `2 ^ log2`, with the architecture's no-op in code sections and with
  zero bytes elsewhere. Resolved to explicit padding by the layout. -/
  | align (log2 : Nat)
  /-- `.loc file line column`: the following instructions come from this source line. -/
  | loc (file line column : Nat)
  | cfi (c : CfiDirective)

/-- A section and its items, in order. A program may contain the same section several times;
the printer emits them in order, and they concatenate as in GNU `as`. -/
structure Section (A : Arch) where
  name : SectionName
  items : List (Item A)

/-- The size of a symbol defined at a label (emitted as `.size`). -/
inductive SymSize where
  /-- A known number of bytes (typical for data). -/
  | bytes (n : Nat)
  /-- The distance from the symbol's label to `endLabel`, which must follow it in the same
  section (`.size f, .Lend-f`). Used for functions, whose encoded size is only known to the
  assembler. -/
  | untilLabel (endLabel : Kraken.Label)
  deriving DecidableEq, Repr, Inhabited

/-- How a symbol is defined, if it is defined in this object. -/
inductive Definition where
  /-- At the label of the same name in a section, with its size (emitted as `.size`) and
  alignment (`2 ^ log2Align` bytes; the label must be at an address with that alignment, which
  the checker establishes from the section's `.align` items). -/
  | atLabel (size : SymSize) (log2Align : Nat := 0)
  /-- A common symbol of `size` bytes aligned to `align` bytes (a power of two), emitted as
  `.comm`, preceded by `.local` when the binding is local. -/
  | common (size align : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A symbol table entry. Local labels generated for control flow (`.L…`) are not symbols and
do not appear here. -/
structure Symbol where
  name : Kraken.Label
  binding : Binding := .global
  visibility : Visibility := .default
  type : SymType := .notype
  /-- `none` for symbols this object references but does not define. -/
  definition : Option Definition := none
  deriving DecidableEq, Repr, Inhabited

/-- An assembly program: sections and symbols, plus the source file table for `.loc`. -/
structure Program (A : Arch) where
  sections : List (Section A)
  symbols : List Symbol
  /-- `.file n "name"` entries, numbered from 1. -/
  files : List String := []

namespace Symbol

/-- Defined in this object. -/
def definedHere (s : Symbol) : Bool := s.definition.isSome

end Symbol

/-- The code model: how references to symbols are lowered. All use the small address-size
model (code and data within ±2 GiB). -/
inductive CodeModel where
  | nonPic | pie | pic
  deriving DecidableEq, Repr, Inhabited

namespace Symbol

/-- Whether a reference to `s` may resolve, at link or load time, to a definition outside this
object (ELF symbol preemption). A symbol defined here is preemptible only in a shared library
(`pic`), with default visibility and non-local binding. An undefined symbol with default
visibility may resolve to a shared library's definition under every code model. -/
def preemptible (cm : CodeModel) (s : Symbol) : Bool :=
  s.binding != .local && s.visibility == .default &&
    (!s.definedHere || cm == .pic)

end Symbol

namespace Item

variable {A : Arch}

/-- Little-endian bytes of `v` modulo `2 ^ (8 * n)`. -/
def leBytes (n : Nat) (v : Int) : ByteArray :=
  let u := (v % (2 ^ (8 * n) : Int)).toNat
  ⟨(List.range n).map (fun i => (u / 2 ^ (8 * i) % 256).toUInt8) |>.toArray⟩

end Item

/-- Whether `v` fits in `bytes` bytes as either a signed or an unsigned integer. -/
def intFits (bytes : Nat) (v : Int) : Bool :=
  -(2 ^ (8 * bytes - 1) : Int) ≤ v && v < (2 ^ (8 * bytes) : Int)

/-- The widths of integer data items and data words: 1, 2, 4 or 8 bytes. -/
def validWidth (bytes : Nat) : Bool :=
  bytes == 1 || bytes == 2 || bytes == 4 || bytes == 8

/-- `Item.int bytes v` is allowed: the width is 1, 2, 4 or 8 and `v` fits it. -/
def intOk (bytes : Nat) (v : Int) : Bool := validWidth bytes && intFits bytes v

namespace Item

variable {A : Arch}

/-- An integer of 1, 2, 4 or 8 bytes, stored little-endian. The value must fit the width as a
signed or unsigned integer; this is enforced by construction (the proof argument, discharged by
`decide` for literals), since the item itself only holds the bytes. Use `int?` for values only
known at run time. -/
def int (bytes : Nat) (v : Int) (_h : intOk bytes v = true := by decide) : Item A :=
  .kraken (.byteArray (leBytes bytes v))

/-- `int`, or `none` when the width is invalid or the value does not fit. -/
def int? (bytes : Nat) (v : Int) : Option (Item A) :=
  if h : intOk bytes v = true then some (int bytes v h) else none

/-- A `float` given by its IEEE binary32 bit pattern. -/
def float32Bits (bits : UInt32) : Item A := .kraken (.byteArray (leBytes 4 bits.toNat))

/-- A `double` given by its IEEE binary64 bit pattern. -/
def float64Bits (bits : UInt64) : Item A := .kraken (.byteArray (leBytes 8 bits.toNat))

/-- Raw bytes of a string, exactly as given; add `0` for a C string. The printer escapes them
exactly. -/
def bytes (b : ByteArray) : Item A := .kraken (.byteArray b)

/-- A NUL-terminated string from its UTF-8 bytes. -/
def cstring (s : String) : Item A := bytes (s.toUTF8.push 0)

/-- `.label l`. -/
def label (l : Kraken.Label) : Item A := .kraken (.label l)

/-- An instruction. -/
def instr (i : A.Instr) : Item A := .kraken (.instr i)

end Item

namespace Item

/-- `sym + offset` as an absolute data word of `bytes` (4 or 8) bytes (`.long`/`.quad`). -/
def symAbs (bytes : Nat) (sym : Kraken.Label) (offset : Int64) : Item x86_64 :=
  .kraken (.word bytes (.add (.label sym) (.int64 offset)))

/-- `sym + offset - .` as a 32-bit PC-relative data word (`.long sym+offset-.`), relative to
the word's own address. -/
def symPcRel32 (sym : Kraken.Label) (offset : Int64) : Item x86_64 :=
  .kraken (.word 4 (.sub (.add (.label sym) (.int64 offset)) .before_current_instruction))

end Item

end LeanX86Asm
