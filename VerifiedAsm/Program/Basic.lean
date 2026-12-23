/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Layout
public import VerifiedAsm.Program.Property
public import Std.Data.HashSet.Basic
public import Std.Data.HashMap.Basic

/-!
# Assembly programs

An assembly program is a list of sections and a symbol table. Each section's body is a list of
items: Kraken directives (instructions, labels, bytes and symbolic data words) plus the few
things Kraken's `Directive` lacks — zero fill, alignment, debug line information and CFI.

The layer is parametrised by an `Arch`, which supplies the instruction and constant types and
their rendering and checks: `x86_64` (over `Kraken.X64`, in `X86Asm.Program.X86`) and
`aarch64` (over `Kraken.AArch64`, in `AArch64Asm.Program.AArch64`). See `docs/ASM.md` for the
full description, and `docs/ASM-x86_64.md` and `docs/ASM-aarch64.md` for each architecture's.
-/

@[expose] public section

namespace VerifiedAsm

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

/-- `.cfi_*` directives. Generated from frame descriptions (milestone 5). Offsets are from the
CFA except where stated. The two relative forms depend on the current CFA offset, which the
assembler tracks and uses to turn them into `defCfaOffset` and `offset` (`VerifiedAsm.Cfi`):
`adjustCfaOffset` adds a delta to the current CFA offset, whatever register defines the CFA
(with CFA `%rsp + 16`, `adjustCfaOffset 8` makes it `%rsp + 24`); `relOffset` gives a save
location relative to the current CFA register rather than to the CFA. -/
inductive CfiDirective where
  | startproc | endproc
  | defCfa (reg : Nat) (offset : Int)
  | defCfaRegister (reg : Nat)
  | defCfaOffset (offset : Int)
  | offset (reg : Nat) (offset : Int)
  | restore (reg : Nat)
  | rememberState | restoreState
  /-- `.cfi_adjust_cfa_offset delta`: the CFA offset becomes the current one plus `delta`. -/
  | adjustCfaOffset (delta : Int)
  /-- `.cfi_rel_offset reg, offset`: `reg` is saved at `offset` from the current CFA register,
  that is at `offset - cfaOffset` from the CFA (`cfaOffset` the current CFA offset). -/
  | relOffset (reg : Nat) (offset : Int)
  /-- `.cfi_negate_ra_state` (AADWARF64's `DW_CFA_AARCH64_negate_ra_state`, `0x2d`): toggles
  whether the return address is signed (the `RA_SIGN_STATE` pseudo-register, 34), which
  `.cfi_remember_state` saves and `.cfi_restore_state` restores with the other rules. It moves
  no CFA. Only on architectures with `Arch.cfiRaStateReg`. -/
  | negateRaState
  deriving DecidableEq, Repr, Inhabited

/-- A reason an architecture's printer cannot render an instruction or data word faithfully
(it would print text that `as` reads differently, or rejects). -/
inductive FormIssue where
  /-- A branch target that is not relative to the end of the instruction. -/
  | unanchoredBranch
  /-- A `(%rip)` displacement that is not `target - end of instruction` for a symbolic target,
  nor a label-free constant. -/
  | unanchoredRipDisp
  /-- An operand expression outside the shapes the instruction printer renders unambiguously. -/
  | operandShape
  /-- A relocation modifier where it does not mean what the AST says: PC-relative modifiers
  outside `(%rip)` displacements and branch targets, others inside them. -/
  | misplacedModifier (m : String)
  /-- A multi-byte no-op of an unsupported length. -/
  | nopLength (n : Nat)
  /-- A data-word expression outside the supported shapes (`WordShape`). -/
  | wordShape
  /-- An address size `as` cannot express for the instruction's operands. -/
  | addressSize
  /-- `leave` with an operand size other than 16 or 64 bits. -/
  | leaveWidth
  /-- An 8-bit `cbw` or `cwd`. -/
  | signExtendWidth
  /-- A `notrack` prefix on a direct branch. -/
  | notrackDirect
  /-- A `notrack` prefix with a segment override. -/
  | notrackSegment
  /-- `lea` with a segment override (which `lea` ignores). -/
  | leaSegment
  /-- A relocation modifier in an operand field whose size or signedness its relocation does not
  fit. -/
  | modifierField (m : String)
  /-- `@gottpoff`, `@tlsgd` or `@tlsld` outside its psABI forms (`movq`/`addq
  sym@gottpoff(%rip), %r64`, `leaq sym@tlsgd(%rip), %rdi`), which `as` rejects. -/
  | modifierInstr (m : String)
  /-- An alignment pseudo-instruction (use `Item.align`). -/
  | nopAlign
  /-- An issue of the architecture's own, described by `what`: an architecture other than
  x86-64 reports its instruction forms with this constructor rather than x86-named ones. -/
  | arch (what : String)
  deriving DecidableEq, Repr, Inhabited

/-- What a data word assembles to, as far as the checker needs to know. -/
inductive WordShape where
  /-- A label-free constant. -/
  | constant (v : Int)
  /-- `sym + addend` (an absolute relocation, unless resolved by the assembler). -/
  | abs (sym : Kraken.Label) (addend : Int)
  /-- `sym + addend - .`, relative to the word's own address. -/
  | pcRel (sym : Kraken.Label) (addend : Int)
  /-- `a - b`, both labels defined in the same section (a constant). -/
  | diff (a b : Kraken.Label)
  /-- A symbol under a relocation modifier (`sym@m + addend`); `sym` must be a symbol-table
  entry, of type `tlsObject` exactly when the modifier is a TLS one (`tls`). -/
  | modified (m : String) (tls : Bool) (sym : Kraken.Label) (addend : Int)
  deriving DecidableEq, Repr, Inhabited

/-- What a target architecture supplies to the program layer. Later milestones add the encoder,
features, relocation kinds, code models and CFI register numbering. -/
structure Arch where
  /-- Real instructions. -/
  Instr : Type
  /-- Symbolic constants in instructions and data words. -/
  Const : Type
  /-- The symbolic constant naming a label. -/
  label : Kraken.Label → Const
  /-- Every name an instruction refers to, plain or under a relocation modifier. -/
  instrRefs : Instr → List Kraken.Label
  /-- The names an instruction refers to under a relocation modifier (`sym@GOTPCREL`, …), each
  with whether the modifier is a TLS one (the symbol must then be a `tlsObject`, and otherwise
  must not be). -/
  instrModRefs : Instr → List (Kraken.Label × Bool)
  /-- The names an instruction refers to through the PLT (`sym@PLT`), each with whether the
  reference is the target of a direct jump. `as` keeps the PLT relocation for a global or weak
  symbol, except for a direct jump to a global (not weak) symbol of non-default visibility
  defined in the jump's own section, which it resolves. -/
  instrPltRefs : Instr → List (Kraken.Label × Bool)
  /-- The names an instruction refers to plainly, one entry per occurrence: not under a
  modifier and not in a label difference (a thread-local name must not appear here). -/
  instrPlainRefs : Instr → List Kraken.Label
  /-- The label differences `a - b` in an instruction's operands (both must be defined in the
  same section). -/
  instrDiffs : Instr → List (Kraken.Label × Kraken.Label)
  /-- An upper bound on the encoded length of any instruction (bounds section sizes). -/
  maxInstrSize : Nat
  /-- Why `printInstr` cannot render an instruction faithfully (empty: it can). -/
  instrIssues : Instr → List FormIssue
  /-- The shape of a data word of the given width, or `none` when it is not supported. -/
  wordShape : Nat → Const → Option WordShape
  /-- The assembler text of an instruction (without indentation). -/
  printInstr : Instr → String
  /-- Whether `printInstr` quotes the names that are not plain (`Names.quote`), so that
  instructions may refer to any valid name `as` reads quoted in this target's operands (the
  checker's x86-64 rules: not ending in `\`, and under a relocation modifier without `,` or
  `;`). When `false` (the default) instructions may refer to plain names only. -/
  quotesInstrNames : Bool := false
  /-- The assembler text of a data word of the given width (directive and operand). -/
  printWord : Nat → Const → String
  /-- The directives aligning a code section to `2 ^ k`, padding with no-ops only. -/
  printCodeAlign : Nat → List String
  /-- `.cfi_offset` offsets must be multiples of this (the CIE's data alignment factor). -/
  cfiOffsetAlign : Nat
  /-- The CFA offset at `.cfi_startproc`, set by the CIE's initial instructions (x86-64:
  `%rsp + 8`, the state after a call); the relative CFI directives start from it. -/
  cfiInitialCfaOffset : Int
  /-- The assembler's comment syntax: what starts a comment that runs to the end of the line
  (`#` for x86-64 GAS, `//` for AArch64 GAS). -/
  commentPrefix : String
  /-- The architecture's `*_FEATURE_1_AND` program property, the one property the
  `.note.gnu.property` note declares (`VerifiedAsm.Property`: x86-64's type `0xc0000002`,
  AArch64's `0xc0000000`), or `none` when it declares none. -/
  featureAndNote : Option FeatureAndNote := none
  /-- The DWARF column of the return-address signing state that `.cfi_negate_ra_state`
  toggles, when the architecture has one (AArch64's `RA_SIGN_STATE`, 34, AADWARF64). With
  `none` the checker refuses the directive; with `some c` it refuses every other CFI rule for
  column `c`, so the toggle is the column's only rule. -/
  cfiRaStateReg : Option Nat := none
  /-- Whether the architecture has the TLS-descriptor call marker (`Item.tlsdescCall`,
  AArch64's `.tlsdesccall`). With `false` the checker refuses it. -/
  hasTlsdescCall : Bool := false

/-- Who chooses the bytes of an alignment item's padding. Either way the padding has the same
size (from the offset to the next multiple of the alignment), so the layout does not depend on
it. -/
inductive AlignFill where
  /-- The printer writes the fill: the architecture's no-ops in code sections
  (`Arch.printCodeAlign`, never a jump over the padding), zero bytes elsewhere. -/
  | explicit
  /-- The assembler chooses: `.p2align k` with no fill. In code sections GNU `as` pads with its
  own multi-byte no-ops (on x86-64 starting with a short or near `jmp` over the rest for large
  paddings; see `docs/ASM-x86_64.md`, "Items on x86-64"), elsewhere with zero bytes. -/
  | assembler
  deriving DecidableEq, Repr, Inhabited

/-- An item of a section body. -/
inductive Item (A : Arch) where
  /-- A Kraken directive: an instruction, a label, raw bytes, or a symbolic data word. -/
  | kraken (d : Kraken.Directive A.Instr A.Const)
  /-- `n` zero bytes. The only data allowed in `@nobits` sections. -/
  | zero (n : Nat)
  /-- Pad to a multiple of `2 ^ log2`: with `fill = .explicit`, with the architecture's no-ops in
  code sections (never a jump over the padding) and with zero bytes elsewhere; with
  `fill = .assembler`, with the assembler's own fill (see `AlignFill`). -/
  | align (log2 : Nat) (fill : AlignFill)
  /-- `.loc file line column`: the following instructions come from this source line. -/
  | loc (file line column : Nat)
  | cfi (c : CfiDirective)
  /-- A free-form comment or annotation, printed as an assembler comment on a line of its own
  (`# text` on x86-64). It occupies no bytes and means nothing: every check, the layout, the
  object writer and the peephole pass ignore it, except that its text must be one line of
  printable characters (`commentOk`), so that it cannot end the comment early. -/
  | comment (text : String)
  /-- The `.comm` directive of the common symbol `sym` (a symbol-table entry defined by
  `Definition.common`), here instead of after the sections. It occupies no bytes and does not
  depend on the section it is in; it only moves the point where `as` creates the symbol (with
  `PrintOptions.declsAtUse`, its declarations come just before it, as at a label) and, for a
  local common symbol, its turn among the local commons `as` allocates at the end of `.bss`
  (`Program.commOrder`). Each common symbol has at most one. -/
  | comm (sym : Kraken.Label)
  /-- The TLS-descriptor call marker of the thread-local symbol `sym` (AArch64's
  `.tlsdesccall sym`, on architectures with `Arch.hasTlsdescCall`), immediately before the
  descriptor call's `blr`. It occupies no bytes and has no semantics: the assembler puts an
  `R_AARCH64_TLSDESC_CALL` relocation against `sym` at the next instruction, so that the linker
  can relax the descriptor sequence. Where it may appear is the architecture's code-model
  checker's. -/
  | tlsdescCall (sym : Kraken.Label)

/-- The text of a comment item is one line of printable characters: no ASCII control character
(below `0x20`, which includes the line feed and carriage return, nor `0x7f`). The printer writes
it after the architecture's comment prefix, which runs to the end of the line, so nothing in it
is read as assembly. -/
def commentOk (text : String) : Bool :=
  text.toList.all fun c => 0x20 ≤ c.toNat && c.toNat != 0x7f

/-- The item is a comment (`Item.comment`). -/
def Item.isComment {A : Arch} : Item A → Bool
  | .comment _ => true
  | _ => false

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

/-- The common symbols of a program in the order of their `.comm` directives in the printed
source: those placed by `Item.comm`, in program order, then the others, in symbol-table order.
GNU `as` allocates the local ones at the end of `.bss` in this order. -/
def Program.commOrder {A : Arch} (p : Program A) : List Symbol :=
  let commons := p.symbols.filter fun s => match s.definition with
    | some (.common ..) => true
    | _ => false
  let placed := p.sections.flatMap fun s => s.items.filterMap fun
    | .comm l => some l
    | _ => none
  let placedSet : Std.HashSet Kraken.Label := placed.foldl (·.insert ·) {}
  -- The first symbol of each placed name (the checker refuses duplicate names and placements).
  let byName : Std.HashMap Kraken.Label Symbol :=
    commons.foldl (fun m s => if m.contains s.name then m else m.insert s.name s) {}
  let (_, firsts) := placed.foldl (init := ((∅ : Std.HashSet Kraken.Label), #[]))
    fun (seen, acc) l => if seen.contains l then (seen, acc) else
      (seen.insert l, match byName[l]? with | some s => acc.push s | none => acc)
  firsts.toList ++ commons.filter (fun s => !placedSet.contains s.name)

/-- The code model: how references to symbols are lowered. All use the small address-size
model (code and data within ±2 GiB). -/
inductive CodeModel where
  | nonPic | pie | pic
  deriving DecidableEq, Repr, Inhabited

namespace Symbol

/-- Whether `s` is a common symbol (`.comm`). -/
def isCommon (s : Symbol) : Bool :=
  match s.definition with
  | some (.common ..) => true
  | _ => false

/-- Whether a reference to `s` may resolve, at link or load time, to a definition outside this
object (ELF symbol preemption), for a symbol of default visibility and non-local binding. An
undefined symbol may resolve to a shared library's definition under every code model, and so
may a common symbol: GNU `ld` lets a shared library's definition win over an executable's
`.comm` (a direct reference then needs a copy relocation, which fails for a protected
definition). A symbol defined here otherwise is preemptible only in a shared library (`pic`). -/
def preemptible (cm : CodeModel) (s : Symbol) : Bool :=
  s.binding != .local && s.visibility == .default &&
    (!s.definedHere || s.isCommon || cm == .pic)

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

end VerifiedAsm
