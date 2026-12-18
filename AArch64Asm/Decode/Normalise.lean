/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Decode

/-!
# Normalisation

`normalise L G pc i` is the instruction the decoder gives back for the word `encode i` resolves
to at address `pc`, with symbols at `L` and their GOT slots at `G`
(`Fragment.resolveWith (withGot L G) pc`). It resolves `i` the way the fixup does, and makes
canonical every choice the encoding loses. The encoder/decoder agreement (the inverse theorem,
milestone 19, after x86-64's `X86Asm.Decode.Inverse`) is then

  `encode i = .ok f → f.resolveWith (withGot L G) pc = .ok bs →
     decodeBytes bs = some (normalise L G pc i)`

proved for every form the encoder accepts (`encode_resolveWith_decode`, in
`AArch64Asm.Decode.Inverse.Main`), and tested on every encoder class (`tests/A64DecodeTests.lean`).

**Resolution.** Each symbolic field becomes the literal the resolved word holds:
* a branch, `cbz`/`tbz` or `adr` target `sym + k` becomes the displacement `S + A - P`, and an
  `adrp` target (`sym + k` or `:pg_hi21:(sym + k)`) the page displacement
  `Page(S + A) - Page(P)`: the value of the fixup's relocation kind (`RelocKind.value`, in
  64-bit arithmetic);
* a `:lo12:(sym + k)` field (`add`, and a load's, store's or `prfm`'s unsigned offset) becomes
  the low 12 bits of `S + A`: the immediate of `add`, the byte offset of a load or store;
* the GOT forms likewise, with the GOT slot's address `G s` for `S` (and no addend): an `adrp`
  target `:got:s` becomes `Page(G s) - Page(P)` (`ADR_GOT_PAGE`), and a 64-bit load's
  `:got_lo12:s` the low 12 bits of `G s` (`LD64_GOT_LO12_NC`). The decoder needs nothing new:
  the words are an ordinary `adrp` and `ldr`.

**What the encoding loses**, each made canonical here (the decoder produces the canonical
choice):
1. *Constant expressions.* A field taking a constant (`constOf`: immediates, offsets, logical
   and move-wide immediates) takes any expression of literals, folded in 64-bit arithmetic: it
   becomes the literal it folds to (`1 + 2` is `3`). A literal target (`.int64 k`) is kept.
2. *The width of `nop`.* `NOP {w}` is one word at either width: the normal form is 64-bit.
3. *`tbz`/`tbnz` of an X register below bit 32.* The word's `b5` is the bit's bit 5, and so is
   0 for the 32-bit form as well: the normal form is the 32-bit form, on the same register
   (GNU `as` encodes `tbz x0, #3` the same way).
4. *Logical immediates.* The word holds the `w`-bit pattern: a 32-bit immediate may be written
   negative (`-2` is `0xfffffffe`), and becomes its value in `[0, 2^32)`; a 64-bit one is its
   `Int64` already.

Nothing else is lost. Every other field is a distinct bit pattern (registers, including `sp`
and the zero register in their positions; shift and extend types and amounts; widths of
operations, registers and accesses; conditions; `nzcv`; bitfield, `extr` and `tbz` bit
numbers; `brk`/`udf` immediates; prefetch operations; pre-, post- or no indexing; `ret`'s
register, which `ret` without one leaves as `x30` in the AST already).

**Only encodable, resolvable instructions are rewritten.** `normalise` first runs the encoder
and resolves its fragment at `pc` under `L` and `G`; if either fails, `i` is returned unchanged, and
only otherwise are the rules above applied (`normaliseCore`). So normalising never turns a
form the encoder refuses (`and w0, w1, #0x100000001`, an out-of-range constant expression,
`tbz x0, #64`) into a different, valid one, and never touches a field whose symbol `L` (or,
for a GOT form, whose slot `G`) does not define or whose fixup is out of range.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64
open AArch64Asm.Encode

/-- A constant field (`constOf`) as the literal it folds to; anything else unchanged. -/
def fold (e : ConstExpr) : ConstExpr :=
  match constOf e with
  | .ok v => imm v
  | .error _ => e

/-- A logical immediate of an operation of width `w` as its `w`-bit value. -/
def logicalConst (w : RegWidth) (e : ConstExpr) : ConstExpr :=
  match constOf e with
  | .ok v => imm (bitsOf v (widthBits w))
  | .error _ => e

/-- A PC-relative target of relocation kind `k` (`relTarget`): `sym + k` resolved to the
relocation's value at `pc`; a literal displacement unchanged. -/
def target (L : Kraken.Label → Option Int) (pc : Int) (k : RelocKind) (e : ConstExpr) :
    ConstExpr :=
  match relTarget e with
  | .ok (.inr (s, a)) =>
    match L s with
    | some x => imm (RelocKind.value k (x + a) pc)
    | none => e
  | _ => e

/-- An `adrp` target: `sym + k` or `:pg_hi21:(sym + k)`, resolved to the page displacement;
`:got:s`, to the page displacement of `s`'s GOT slot at `G`. -/
def adrpTarget (L G : Kraken.Label → Option Int) (pc : Int) (e : ConstExpr) : ConstExpr :=
  match e with
  | .pg_hi21 (.sym .got s) =>
    match G s with
    | some x => imm (RelocKind.value .adrGotPage x pc)
    | none => e
  | .pg_hi21 e' => target L pc .adrPrelPgHi21 e'
  | e => target L pc .adrPrelPgHi21 e

/-- An immediate field that takes `:lo12:` with relocation kind `k`: `:lo12:(sym + k)` resolved
to the low 12 bits of `S + A`, and `:got_lo12:s` to the low 12 bits of `s`'s GOT slot at `G`
(the encoder takes it only in a 64-bit `ldr`); a constant folded. -/
def lo12Field (L G : Kraken.Label → Option Int) (k : RelocKind) (e : ConstExpr) : ConstExpr :=
  match e with
  | .lo12 (.sym .got s) =>
    match G s with
    | some x => imm (RelocKind.value .ld64GotLo12Nc x 0 % 4096)
    | none => e
  | .lo12 e' =>
    match symOf e e' with
    | .ok (s, a) =>
      match L s with
      | some x => imm (RelocKind.value k (x + a) 0 % 4096)
      | none => e
    | .error _ => e
  | e => fold e

/-- An arithmetic immediate operand (`add` takes `:lo12:`). -/
def normImm (L G : Kraken.Label → Option Int) : ExtOrImmReg → ExtOrImmReg
  | .imm ⟨i, sh⟩ => .imm ⟨lo12Field L G .addAbsLo12Nc i, sh⟩
  | e => e

/-- A single load's or store's address, for an access of `2 ^ size` bytes. -/
def normAddr (L G : Kraken.Label → Option Int) (size : Nat) (a : AddrExpr) : AddrExpr :=
  match a.off with
  | .imm ⟨i, none⟩ => { a with off := .imm ⟨lo12Field L G (.ldstLo12 size) i, none⟩ }
  | .imm ⟨i, ix⟩ => { a with off := .imm ⟨fold i, ix⟩ }
  | .reg _ => a

/-- A pair's address (no `:lo12:`). -/
def normPairAddr (a : AddrExpr) : AddrExpr :=
  match a.off with
  | .imm ⟨i, ix⟩ => { a with off := .imm ⟨fold i, ix⟩ }
  | .reg _ => a

/-- An unscaled address. -/
def normUnscaled (a : UnscaledAddrExpr) : UnscaledAddrExpr := { a with imm := fold a.imm }

/-- A load from a single address (literal loads are refused: unchanged). -/
def normAddrOrLit (L G : Kraken.Label → Option Int) (size : Nat) : AddrOrLit → AddrOrLit
  | .addr a => .addr (normAddr L G size a)
  | l => l

/-- `normalise` of the loads and stores. -/
def normaliseMem (L G : Kraken.Label → Option Int) :
    {w : RegWidth} → Operation w → Operation w
  | w, .LDR d a => .LDR d (normAddrOrLit L G (regSize w) a)
  | w, .STR s a => .STR s (normAddr L G (regSize w) a)
  | _, .LDUR d a => .LDUR d (normUnscaled a)
  | _, .STUR s a => .STUR s (normUnscaled a)
  | _, .LDP d1 d2 a => .LDP d1 d2 (normPairAddr a)
  | _, .STP s1 s2 a => .STP s1 s2 (normPairAddr a)
  | _, .LDRB d a => .LDRB d (normAddr L G 0 a)
  | _, .LDURB d a => .LDURB d (normUnscaled a)
  | _, .STRB s a => .STRB s (normAddr L G 0 a)
  | _, .STURB s a => .STURB s (normUnscaled a)
  | _, .LDRSB d a => .LDRSB d (normAddr L G 0 a)
  | _, .LDURSB d a => .LDURSB d (normUnscaled a)
  | _, .LDRH d a => .LDRH d (normAddr L G 1 a)
  | _, .LDURH d a => .LDURH d (normUnscaled a)
  | _, .STRH s a => .STRH s (normAddr L G 1 a)
  | _, .STURH s a => .STURH s (normUnscaled a)
  | _, .LDRSH d a => .LDRSH d (normAddr L G 1 a)
  | _, .LDURSH d a => .LDURSH d (normUnscaled a)
  | _, .LDRSW d a => .LDRSW d (normAddrOrLit L G 2 a)
  | _, .LDURSW d a => .LDURSW d (normUnscaled a)
  | _, .LDPSW d1 d2 a => .LDPSW d1 d2 (normPairAddr a)
  | _, .PRFM p a => .PRFM p (normAddr L G 3 a)
  | _, op => op

/-- `normalise` of the data-processing instructions with constant fields. -/
def normaliseData (L G : Kraken.Label → Option Int) :
    {w : RegWidth} → Operation w → Operation w
  | _, .ADD_e d s1 s2 => .ADD_e d s1 (normImm L G s2)
  | _, .ADDS_e d s1 s2 => .ADDS_e d s1 (normImm L G s2)
  | _, .SUB_e d s1 s2 => .SUB_e d s1 (normImm L G s2)
  | _, .SUBS_e d s1 s2 => .SUBS_e d s1 (normImm L G s2)
  | w, .AND_i d s1 i => .AND_i d s1 (logicalConst w i)
  | w, .ANDS_i d s1 i => .ANDS_i d s1 (logicalConst w i)
  | w, .ORR_i d s1 i => .ORR_i d s1 (logicalConst w i)
  | w, .EOR_i d s1 i => .EOR_i d s1 (logicalConst w i)
  | _, .MOVZ d i sh => .MOVZ d (fold i) sh
  | _, .MOVK d i sh => .MOVK d (fold i) sh
  | _, .MOVN d i sh => .MOVN d (fold i) sh
  | _, op => op

/-- `normalise` of the PC-relative instructions, at `pc`, and of `nop` and `tbz`/`tbnz`, whose
widths change. -/
def normaliseBranch (L G : Kraken.Label → Option Int) (pc : Int) :
    {w : RegWidth} → Operation w → Instr
  | _, .ADR d t => ⟨.W64, .ADR d (target L pc .adrPrelLo21 t)⟩
  | _, .ADRP d t => ⟨.W64, .ADRP d (adrpTarget L G pc t)⟩
  | _, .B t => ⟨.W64, .B (target L pc .jump26 t)⟩
  | _, .BL t => ⟨.W64, .BL (target L pc .call26 t)⟩
  | _, .B_cond c t => ⟨.W64, .B_cond c (target L pc .condbr19 t)⟩
  | w, .CBZ r t => ⟨w, .CBZ r (target L pc .condbr19 t)⟩
  | w, .CBNZ r t => ⟨w, .CBNZ r (target L pc .condbr19 t)⟩
  | w, .TBZ (.low r _) bit t =>
    if bit < 32 then ⟨.W32, .TBZ (.low r .W32) bit (target L pc .tstbr14 t)⟩
    else ⟨w, .TBZ (.low r w) bit (target L pc .tstbr14 t)⟩
  | w, .TBNZ (.low r _) bit t =>
    if bit < 32 then ⟨.W32, .TBNZ (.low r .W32) bit (target L pc .tstbr14 t)⟩
    else ⟨w, .TBNZ (.low r w) bit (target L pc .tstbr14 t)⟩
  | _, .NOP => ⟨.W64, .NOP⟩
  | w, op => ⟨w, normaliseData L G (normaliseMem L G op)⟩

/-- The canonical form of an instruction, by the rules of the module docstring, whether or not
it encodes: `normalise` applies it only to an instruction that encodes and resolves. -/
def normaliseCore (L G : Kraken.Label → Option Int) (pc : Int) (i : Instr) : Instr :=
  normaliseBranch L G pc i.operation

/-- The instruction the decoder gives back for `i`, encoded and resolved at `pc` with symbols
at `L` and their GOT slots at `G`; `i` itself if the encoder refuses it or its fixup does not
resolve (see the module docstring). -/
def normalise (L G : Kraken.Label → Option Int) (pc : Int) (i : Instr) : Instr :=
  match encode i with
  | .ok f =>
    match f.resolveWith (VerifiedAsm.Encode.withGot L G) pc with
    | .ok _ => normaliseCore L G pc i
    | .error _ => i
  | .error _ => i

end AArch64Asm.Decode
