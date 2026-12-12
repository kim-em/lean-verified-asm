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

/-- x86-64 over Kraken's AST (whose `Instr` and `ConstExpr` live in the root namespace). -/
def x86_64 : Arch where
  Instr := _root_.Instr
  Const := _root_.ConstExpr
  label := .label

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

/-- How a symbol is defined, if it is defined in this object. -/
inductive Definition where
  /-- At the label of the same name in a section, with its size in bytes (emitted as `.size`)
  and alignment (`2 ^ log2Align` bytes; the label must be at an address with that alignment,
  which the checker establishes from the section's `.align` items). -/
  | atLabel (size : Nat) (log2Align : Nat := 0)
  /-- A common symbol (`.comm` / `.lcomm` when local). -/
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

/-- An integer of 1, 2, 4 or 8 bytes. Values outside the signed or unsigned range of the width
are rejected by the checker, not truncated silently (see `intFits`). -/
def int (bytes : Nat) (v : Int) : Item A := .kraken (.byteArray (leBytes bytes v))

/-- A `float` given by its IEEE binary32 bit pattern. -/
def float32Bits (bits : UInt32) : Item A := int 4 bits.toNat

/-- A `double` given by its IEEE binary64 bit pattern. -/
def float64Bits (bits : UInt64) : Item A := int 8 bits.toNat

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

/-- Whether `v` fits in `bytes` bytes as either a signed or an unsigned integer. -/
def intFits (bytes : Nat) (v : Int) : Bool :=
  -(2 ^ (8 * bytes - 1) : Int) ≤ v && v < (2 ^ (8 * bytes) : Int)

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
