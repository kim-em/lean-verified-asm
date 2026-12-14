/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Kraken

/-!
# Encoder basics

Values of instruction fields (constants or symbol references), relocation kinds, fixups,
fragments, encoding errors, and the hardware numbering of Kraken's registers.

A field's value comes from a Kraken `ConstExpr`. The encoder accepts exactly the expressions
that a single ELF relocation can express:

* a constant (no label, no reference to the current instruction's position);
* `sym + k`, an absolute reference;
* `sym + k - .` measured from the start (`before_current_instruction`) or the end
  (`after_current_instruction`) of the instruction, a PC-relative reference. Kraken's parser
  produces `sym - after_current_instruction` for `sym(%rip)` and for branch targets;
* `sym@MOD + k`, with a relocation modifier (`ConstExpr.sym`): measured from the end of the
  instruction for the PC-relative modifiers (`@GOTPCREL`, `@PLT`, `@gottpoff`, `@tlsgd`,
  `@tlsld`, as Kraken's parser produces them), unanchored for `@tpoff` and `@dtpoff`.

Anything else (label differences, multiples of labels, positions without a label, a modifier
anchored the other way) is rejected with `EncodeError.unsupportedExpr`.
-/

@[expose] public section

namespace X86Asm.Encode

/-- `x` reduced to the signed range of `bits` bits, `[-2^(bits-1), 2^(bits-1))`. -/
def signed (bits : Nat) (x : Int) : Int := Int.bmod x (2 ^ bits)

/-- Where a PC-relative value is measured from: the start or the end of the instruction. -/
inductive Anchor where
  | start
  | finish
  deriving DecidableEq, Repr, Inhabited

/-- The value of an encoder field. Constants are kept as signed 64-bit integers (Kraken's
`ConstExpr` arithmetic is 64-bit). A symbol reference stands for `s + addend` (with a modifier
`m`, the value `s@m` the linker or loader supplies, plus `addend`), minus the address of the
instruction's start or end when `anchor` is set. -/
inductive Value where
  | const (v : Int)
  | sym (s : Kraken.Label) (addend : Int) (anchor : Option Anchor) (mod : Option SymModifier)
  deriving DecidableEq, Repr, Inhabited

/-- A symbol, possibly with a relocation modifier. -/
abbrev SymRef := Kraken.Label × Option SymModifier

/-- A linear combination of symbols, constants and the two instruction positions. -/
structure Lin where
  k : Int := 0
  syms : List (SymRef × Int) := []
  before : Int := 0
  after : Int := 0
  deriving Repr

/-- Add `c` to the coefficient of `s` in a linear form's symbol list. -/
def addSym (s : SymRef) (c : Int) : List (SymRef × Int) → List (SymRef × Int)
  | [] => [(s, c)]
  | (s', c') :: rest => if s = s' then (s, c + c') :: rest else (s', c') :: addSym s c rest

def Lin.scale (c : Int) (l : Lin) : Lin :=
  { k := c * l.k, syms := l.syms.map fun (s, d) => (s, c * d), before := c * l.before,
    after := c * l.after }

def Lin.add (a b : Lin) : Lin :=
  { k := a.k + b.k, syms := b.syms.foldl (fun acc (s, c) => addSym s c acc) a.syms,
    before := a.before + b.before, after := a.after + b.after }

/-- The linear form of a constant expression. -/
def lin : ConstExpr → Lin
  | .label l => { syms := [((l, none), 1)] }
  | .sym m l => { syms := [((l, some m), 1)] }
  | .int64 i => { k := i.toInt }
  | .before_current_instruction => { before := 1 }
  | .after_current_instruction => { after := 1 }
  | .add a b => (lin a).add (lin b)
  | .sub a b => (lin a).add ((lin b).scale (-1))

/-- Relocation kinds, named after the ELF x86-64 relocation types they become (System V AMD64
psABI and its TLS supplement). The width of the patched field is `RelocKind.bytes`. In the
formulas, `S` is the symbol's value, `A` the addend and `P` the field's address; the GOT, PLT and
TLS kinds use the value `RelocKind.modifier?` names in place of `S` (`G + GOT` is the address of
the symbol's GOT slot, `L` its PLT entry). -/
inductive RelocKind where
  /-- `R_X86_64_8`: `S + A`, 8 bits. -/
  | abs8
  /-- `R_X86_64_16`: `S + A`, 16 bits. -/
  | abs16
  /-- `R_X86_64_32`: `S + A`, zero-extended 32 bits. -/
  | abs32
  /-- `R_X86_64_32S`: `S + A`, sign-extended 32 bits. -/
  | abs32s
  /-- `R_X86_64_64`: `S + A`, 64 bits. -/
  | abs64
  /-- `R_X86_64_PC8`: `S + A - P`, 8 bits. -/
  | pc8
  /-- `R_X86_64_PC16`: `S + A - P`, 16 bits. -/
  | pc16
  /-- `R_X86_64_PC32`: `S + A - P`, 32 bits. -/
  | pc32
  /-- `R_X86_64_PC64`: `S + A - P`, 64 bits. -/
  | pc64
  /-- `R_X86_64_GOTPCREL`: `G + GOT + A - P`, 32 bits (`sym@GOTPCREL`). -/
  | gotpcrel
  /-- `R_X86_64_GOTPCRELX`: as `GOTPCREL`, for an instruction the linker may relax (a `mov`
  load, an ALU load, `test`, or an indirect `call`/`jmp`), without a REX prefix. -/
  | gotpcrelx
  /-- `R_X86_64_REX_GOTPCRELX`: as `GOTPCRELX`, with a REX prefix. -/
  | rexGotpcrelx
  /-- `R_X86_64_PLT32`: `L + A - P`, 32 bits (`sym@PLT`). -/
  | plt32
  /-- `R_X86_64_GOTTPOFF`: the GOT slot of the symbol's offset from the thread pointer,
  PC-relative, 32 bits (`sym@gottpoff`). -/
  | gottpoff
  /-- `R_X86_64_TLSGD`: the GOT pair of the symbol's `tls_index`, PC-relative, 32 bits
  (`sym@tlsgd`). -/
  | tlsgd
  /-- `R_X86_64_TLSLD`: the GOT pair of the module's `tls_index`, PC-relative, 32 bits
  (`sym@tlsld`). -/
  | tlsld
  /-- `R_X86_64_TPOFF32`: the symbol's offset from the thread pointer, sign-extended 32 bits
  (`sym@tpoff`). -/
  | tpoff32
  /-- `R_X86_64_TPOFF64`: the same, 64 bits. -/
  | tpoff64
  /-- `R_X86_64_DTPOFF32`: the symbol's offset in its module's TLS block, sign-extended 32 bits
  (`sym@dtpoff`). -/
  | dtpoff32
  /-- `R_X86_64_DTPOFF64`: the same, 64 bits. -/
  | dtpoff64
  deriving DecidableEq, Repr, Inhabited

/-- The width of the patched field, in bytes. -/
def RelocKind.bytes : RelocKind → Nat
  | .abs8 | .pc8 => 1
  | .abs16 | .pc16 => 2
  | .abs32 | .abs32s | .pc32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff
  | .tlsgd | .tlsld | .tpoff32 | .dtpoff32 => 4
  | .abs64 | .pc64 | .tpoff64 | .dtpoff64 => 8

/-- Whether the relocation subtracts the address of the patched field. -/
def RelocKind.pcrel : RelocKind → Bool
  | .pc8 | .pc16 | .pc32 | .pc64 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff
  | .tlsgd | .tlsld => true
  | _ => false

/-- The modifier whose value the relocation uses in place of the symbol's address, if any. -/
def RelocKind.modifier? : RelocKind → Option SymModifier
  | .gotpcrel | .gotpcrelx | .rexGotpcrelx => some .got
  | .plt32 => some .plt
  | .gottpoff => some .gottpoff
  | .tlsgd => some .tlsgd
  | .tlsld => some .tlsld
  | .tpoff32 | .tpoff64 => some .tpoff
  | .dtpoff32 | .dtpoff64 => some .dtpoff
  | _ => none

/-- The ELF relocation type name, as printed by `readelf -r`. -/
def RelocKind.elfName : RelocKind → String
  | .abs8 => "R_X86_64_8" | .abs16 => "R_X86_64_16" | .abs32 => "R_X86_64_32"
  | .abs32s => "R_X86_64_32S" | .abs64 => "R_X86_64_64" | .pc8 => "R_X86_64_PC8"
  | .pc16 => "R_X86_64_PC16" | .pc32 => "R_X86_64_PC32" | .pc64 => "R_X86_64_PC64"
  | .gotpcrel => "R_X86_64_GOTPCREL" | .gotpcrelx => "R_X86_64_GOTPCRELX"
  | .rexGotpcrelx => "R_X86_64_REX_GOTPCRELX" | .plt32 => "R_X86_64_PLT32"
  | .gottpoff => "R_X86_64_GOTTPOFF" | .tlsgd => "R_X86_64_TLSGD" | .tlsld => "R_X86_64_TLSLD"
  | .tpoff32 => "R_X86_64_TPOFF32" | .tpoff64 => "R_X86_64_TPOFF64"
  | .dtpoff32 => "R_X86_64_DTPOFF32" | .dtpoff64 => "R_X86_64_DTPOFF64"

/-- The kind of an absolute or PC-relative field of `bytes` bytes. `signedExt` selects
`R_X86_64_32S` for a 32-bit field the processor sign-extends to 64 bits. -/
def RelocKind.ofField (bytes : Nat) (pcrel signedExt : Bool) : RelocKind :=
  match bytes, pcrel with
  | 1, false => .abs8 | 2, false => .abs16
  | 4, false => if signedExt then .abs32s else .abs32
  | 1, true => .pc8 | 2, true => .pc16 | 4, true => .pc32 | _, true => .pc64
  | _, false => .abs64

/-- The kind of a field holding `sym@m`, given the kind `k` it would have without the modifier:
the PC-relative modifiers need a 32-bit PC-relative field, and `@tpoff`/`@dtpoff` a 32-bit
sign-extended or a 64-bit absolute one (there are no other relocations for them). The GOT kinds
start as `R_X86_64_GOTPCREL`; `encodeNorm` picks the relaxable forms. -/
def RelocKind.withModifier (k : RelocKind) : Option SymModifier → Option RelocKind
  | none => some k
  | some m =>
    match m, k with
    | .got, .pc32 => some .gotpcrel
    | .plt, .pc32 => some .plt32
    | .gottpoff, .pc32 => some .gottpoff
    | .tlsgd, .pc32 => some .tlsgd
    | .tlsld, .pc32 => some .tlsld
    | .tpoff, .abs32s => some .tpoff32
    | .tpoff, .abs64 => some .tpoff64
    | .dtpoff, .abs32s => some .dtpoff32
    | .dtpoff, .abs64 => some .dtpoff64
    | _, _ => none

/-- A placeholder field to be patched with a symbol's address: at byte `offset` of the
fragment, a field of `kind.bytes` bytes holding `symbol + addend` (minus the field's own address
for PC-relative kinds, as in ELF RELA relocations). The placeholder bytes are zero. -/
structure Fixup where
  offset : Nat
  kind : RelocKind
  symbol : Kraken.Label
  addend : Int
  deriving DecidableEq, Repr, Inhabited

/-- The machine code of one instruction: its bytes, with zero placeholders where `fixups`
apply. -/
structure Fragment where
  bytes : List UInt8
  fixups : List Fixup := []
  deriving DecidableEq, Repr, Inhabited

def Fragment.size (f : Fragment) : Nat := f.bytes.length

/-- Why an instruction can't be encoded. `unsupported` and `unsupportedExpr` are forms outside
the library's instruction set (a well-formed instruction GNU `as` may well accept); every other
error is a form with no x86-64 encoding (see `EncodeError.isUnsupported`). -/
inductive EncodeError where
  /-- The instruction is outside the supported set (AVX, AVX-512, SSSE3, SSE4.1, SHA,
  and a few Kraken forms the printer can't express). -/
  | unsupported (what : String)
  /-- The constant expression is not a constant, `sym + k`, or `sym + k - .`. -/
  | unsupportedExpr (e : ConstExpr)
  /-- No encoding of this mnemonic for these operand kinds or this operand size. -/
  | invalidOperands (what : String)
  /-- Two memory operands. -/
  | memToMem
  /-- `%ah`, `%bh`, `%ch` or `%dh` in an instruction that needs a REX prefix. -/
  | highByteWithRex
  /-- `%rsp` (or `%esp`) as an index register. -/
  | rspIndex
  /-- `%rip` with an index register. -/
  | ripWithIndex
  /-- A 16- or 8-bit address size (there is no 16-bit addressing in 64-bit mode). -/
  | addressSize (w : Width)
  /-- An `%xmm16`–`%xmm31`, `%ymm` or `%zmm` register in a legacy SSE instruction. -/
  | invalidRegister (what : String)
  /-- An immediate outside the range of its field. -/
  | immOutOfRange (v lo hi : Int)
  /-- A displacement outside the signed 32-bit range (the unsigned 32-bit range too at a 32-bit
  address size). -/
  | dispOutOfRange (v : Int)
  /-- A constant branch displacement outside the range of the selected branch form. -/
  | relOutOfRange (v : Int)
  /-- `lock` on an instruction that is not lockable, or without a memory destination. -/
  | lockNotAllowed (what : String)
  /-- A segment override on `lea` (GNU `as` warns that it is ineffectual). -/
  | segmentOnLea
  /-- A `nop` length outside 1–11. -/
  | nopLength (n : Nat)
  /-- A relocation modifier in a field no relocation of that modifier can fill (`@tpoff` in a
  zero-extended 32-bit or a narrow field, `@PLT` in a short branch, ...). -/
  | modifierField (m : SymModifier) (field : String)
  /-- `notrack` on anything but an indirect `jmp` or `call`, or with a segment override (both
  are segment-class prefixes). -/
  | notrackNotAllowed (what : String)
  deriving Repr, Inhabited

/-- Whether the error says the form is outside the supported set, rather than unencodable. -/
def EncodeError.isUnsupported : EncodeError → Bool
  | .unsupported _ | .unsupportedExpr _ => true
  | _ => false

instance : ToString EncodeError where
  toString
    | .unsupported w => s!"unsupported instruction: {w}"
    | .unsupportedExpr e => s!"unsupported expression (not a constant, sym+k or sym+k-.): {e}"
    | .invalidOperands w => s!"no encoding for {w}"
    | .memToMem => "two memory operands"
    | .highByteWithRex => "%ah/%bh/%ch/%dh in an instruction that needs a REX prefix"
    | .rspIndex => "%rsp can't be an index register"
    | .ripWithIndex => "%rip can't be used with an index register"
    | .addressSize w => s!"address size {w} is not available in 64-bit mode"
    | .invalidRegister w => s!"register {w} has no legacy SSE encoding"
    | .immOutOfRange v lo hi => s!"immediate {v} outside [{lo}, {hi}]"
    | .dispOutOfRange v => s!"displacement {v} outside the 32-bit range"
    | .relOutOfRange v => s!"branch displacement {v} out of range"
    | .lockNotAllowed w => s!"lock not allowed: {w}"
    | .segmentOnLea => "segment override on lea is ineffectual"
    | .nopLength n => s!"no single nop of length {n} (1-11)"
    | .modifierField m f => s!"no relocation for @{m} in {f}"
    | .notrackNotAllowed w => s!"notrack not allowed: {w}"

/-- The field value of a constant expression (see the module docstring). -/
def Value.ofConstExpr (e : ConstExpr) : Except EncodeError Value :=
  let l := lin e
  let syms := l.syms.filter (·.2 ≠ 0)
  let k := signed 64 l.k
  match syms with
  | [] => if l.before = 0 ∧ l.after = 0 then .ok (.const k) else .error (.unsupportedExpr e)
  | [((s, none), 1)] =>
    if l.before = 0 ∧ l.after = 0 then .ok (.sym s k none none)
    else if l.before = -1 ∧ l.after = 0 then .ok (.sym s k (some .start) none)
    else if l.before = 0 ∧ l.after = -1 then .ok (.sym s k (some .finish) none)
    else .error (.unsupportedExpr e)
  | [((s, some m), 1)] =>
    if m.pcRelative then
      if l.before = 0 ∧ l.after = -1 then .ok (.sym s k (some .finish) (some m))
      else .error (.unsupportedExpr e)
    else if l.before = 0 ∧ l.after = 0 then .ok (.sym s k none (some m))
    else .error (.unsupportedExpr e)
  | _ => .error (.unsupportedExpr e)

/-! ## Register numbers -/

/-- The hardware number of a general-purpose register (`REX.B`/`REX.R`/`REX.X` is bit 3). -/
def _root_.Reg64.num : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14
  | .r15 => 15

/-- The register with hardware number `n % 16`. -/
def _root_.Reg64.ofNum (n : Nat) : Reg64 :=
  match n % 16 with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi
  | 7 => .rdi | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13
  | 14 => .r14 | _ => .r15

theorem _root_.Reg64.ofNum_num (r : Reg64) : Reg64.ofNum r.num = r := by cases r <;> rfl

theorem _root_.Reg64.num_lt (r : Reg64) : r.num < 16 := by cases r <;> decide

/-- All sixteen registers, in hardware order. -/
def _root_.Reg64.all : List Reg64 := (List.range 16).map Reg64.ofNum

/-- The xmm register number of a Kraken `RegMm` (`mm0`–`mm31`). -/
def _root_.RegMm.num : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6
  | .mm7 => 7 | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12
  | .mm13 => 13 | .mm14 => 14 | .mm15 => 15 | .mm16 => 16 | .mm17 => 17 | .mm18 => 18
  | .mm19 => 19 | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23 | .mm24 => 24
  | .mm25 => 25 | .mm26 => 26 | .mm27 => 27 | .mm28 => 28 | .mm29 => 29 | .mm30 => 30
  | .mm31 => 31

/-- `RegMm` number `n` for `n < 16`, else `mm15`. -/
def _root_.RegMm.ofNum (n : Nat) : RegMm :=
  match n with
  | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3 | 4 => .mm4 | 5 => .mm5 | 6 => .mm6
  | 7 => .mm7 | 8 => .mm8 | 9 => .mm9 | 10 => .mm10 | 11 => .mm11 | 12 => .mm12
  | 13 => .mm13 | 14 => .mm14 | _ => .mm15

/-- The hardware number of a register (`ah`..`bh` are 4–7 without REX), and whether it needs or
forbids a REX prefix. -/
structure RegInfo where
  num : Nat
  needsRex : Bool := false
  highByte : Bool := false

def regInfo {w} : Reg w → RegInfo
  | .low r w => { num := r.num, needsRex := w == .W8 && 4 ≤ r.num && r.num < 8 }
  | .ah => { num := 4, highByte := true }
  | .ch => { num := 5, highByte := true }
  | .dh => { num := 6, highByte := true }
  | .bh => { num := 7, highByte := true }

/-- The register of width `w` with hardware number `n`, given whether the instruction has a REX
prefix (which turns 8-bit numbers 4–7 from `ah`..`bh` into `spl`..`dil`). -/
def regOfNum (w : Width) (n : Nat) (rex : Bool) : RegW :=
  match w, rex, n with
  | .W8, false, 4 => ⟨.W8, .ah⟩
  | .W8, false, 5 => ⟨.W8, .ch⟩
  | .W8, false, 6 => ⟨.W8, .dh⟩
  | .W8, false, 7 => ⟨.W8, .bh⟩
  | w, _, n => ⟨w, .low (Reg64.ofNum n) w⟩

end X86Asm.Encode
