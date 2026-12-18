/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Encode.Basic
public import AArch64Asm.Encode.BitMask

/-!
# Data-processing encodings

The data-processing classes of the Arm ARM's A64 encoding index, one function per class, over
the operands of Kraken's `Operation` (dispatched in `AArch64Asm.Encode.Encode`). Each checks
the ranges Kraken's types leave open (shift amounts, `Nat` fields, `RegOrZrW` widths) and
builds the word from its fields.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64
open VerifiedAsm.Encode (Fragment)

/-- The kind, symbol and addend of an `add` immediate `:lo12:` operand `e` (in `outer`):
`:tlsdesc_lo12:s` of a bare symbol (`TLSDESC_ADD_LO12`, addend 0), `:tprel_lo12_nc:(s + k)`
(`TLSLE_ADD_TPREL_LO12_NC`, `tprelOf`), or `:lo12:(s + k)` (`ADD_ABS_LO12_NC`, `symOf`). -/
def addLo12 (outer e : ConstExpr) : Except EncodeError (RelocKind × Kraken.Label × Int) :=
  match e with
  | .sym .tlsdesc l => .ok (.tlsdescAddLo12, l, 0)
  | e =>
    match tprelOf outer e with
    | .ok (l, a) => .ok (.tlsleAddTprelLo12Nc, l, a)
    | .error _ => do
      let (l, a) ← symOf outer e
      return (.addAbsLo12Nc, l, a)

/-- `ADD`/`ADDS`/`SUB`/`SUBS` (immediate), "Add/subtract (immediate)":
`sf op S 100010 sh imm12 Rn Rd`. A `:lo12:` immediate (`addLo12`: `ADD_ABS_LO12_NC`,
`TLSLE_ADD_TPREL_LO12_NC` or `TLSDESC_ADD_LO12`) is taken only by `add` without `lsl #12`
(`lo12`), and `:tprel_hi12:(s + k)` (`TLSLE_ADD_TPREL_HI12`, `tprelOf`) only by `add` with it,
as GNU `as` takes them (it keeps the shift of a `:lo12:` with `lsl #12`, and puts the low 12
bits in the shifted field). -/
def addSubImm (mn : String) (w : RegWidth) (op s : Nat) (rd rn : Nat) (i : ImmExpr)
    (lo12 : Bool) : Except EncodeError (Fragment RelocKind) := do
  let sh := match i.shift with | .S0 => 0 | .S12 => 1
  let base := sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x11000000 ||| sh <<< 22 ||| rn <<< 5 ||| rd
  match i.imm with
  | .lo12 e =>
    unless lo12 && sh = 0 do throw (.unsupportedExpr i.imm)
    let (k, l, a) ← addLo12 i.imm e
    return wordFix base k l a
  | .hi12 e =>
    unless lo12 && sh = 1 do throw (.unsupportedExpr i.imm)
    let (l, a) ← tprelOf i.imm e
    return wordFix base .tlsleAddTprelHi12 l a
  | e =>
    let v ← constOf e
    let other := if op = 0 then "sub" else "add"
    inRange s!"{mn} immediate (GNU as would silently assemble a negative one as {other}, and \
      one above 4095 with lsl #12)" v 0 4095
    return word (base ||| v.toNat <<< 10)

/-- The `option` field of an extended register. -/
def extendNum : ExtendType → Nat
  | .UXTB => 0 | .UXTH => 1 | .UXTW => 2 | .UXTX => 3
  | .SXTB => 4 | .SXTH => 5 | .SXTW => 6 | .SXTX => 7

/-- The shift of an extended register. -/
def extendAmountNum : ExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

/-- `ADD`/`ADDS`/`SUB`/`SUBS` (extended register), "Add/subtract (extended register)":
`sf op S 01011 00 1 Rm option imm3 Rn Rd`. `Rm` is a W register, except at 64 bits with
`uxtx`/`sxtx`, where it is an X register. -/
def addSubExt (mn : String) (w : RegWidth) (op s : Nat) (rd rn : Nat) (e : ExtRegExpr) :
    Except EncodeError (Fragment RelocKind) := do
  let x := match e.ext.type with | .UXTX | .SXTX => true | _ => false
  let want : RegWidth := if w == .W64 && x then .W64 else .W32
  require (e.reg.w = want) (.invalidOperands s!"{mn} (extended register): the extended \
    register must be a {if want = .W64 then "64" else "32"}-bit register")
  return word (sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x0B200000 ||| zrNum e.reg.reg <<< 16 |||
    extendNum e.ext.type <<< 13 ||| extendAmountNum e.ext.amount <<< 10 ||| rn <<< 5 ||| rd)

/-- The `shift` field of a shifted register. -/
def shiftNum : ShiftType → Nat
  | .LSL => 0 | .LSR => 1 | .ASR => 2 | .ROR => 3

/-- The shift amount of a shifted register, in `[0, width)`. -/
def shiftAmount (mn : String) (w : RegWidth) (s : ShiftRegExpr w) : Except EncodeError Nat := do
  inRange s!"{mn} shift amount" s.amount.toInt 0 (widthBits w - 1)
  return s.amount.toInt.toNat

/-- `ADD`/`ADDS`/`SUB`/`SUBS` (shifted register), "Add/subtract (shifted register)":
`sf op S 01011 shift 0 Rm imm6 Rn Rd`; `ror` is reserved. -/
def addSubShift (mn : String) (w : RegWidth) (op s : Nat) (rd rn : Nat) (r : ShiftRegExpr w) :
    Except EncodeError (Fragment RelocKind) := do
  require (r.shift != .ROR) (.invalidOperands s!"{mn} with ror (only logical instructions \
    rotate)")
  let amt ← shiftAmount mn w r
  return word (sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x0B000000 ||| shiftNum r.shift <<< 22 |||
    zrNum r.reg <<< 16 ||| amt <<< 10 ||| rn <<< 5 ||| rd)

/-- `ADC`/`ADCS`/`SBC`/`SBCS`, "Add/subtract (with carry)": `sf op S 11010000 Rm 000000 Rn Rd`. -/
def addSubCarry (w : RegWidth) (op s : Nat) (rd rn rm : Nat) : Fragment RelocKind :=
  word (sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x1A000000 ||| rm <<< 16 ||| rn <<< 5 ||| rd)

/-- `AND`/`ORR`/`EOR`/`ANDS` (immediate), "Logical (immediate)":
`sf opc 100100 N immr imms Rn Rd`. The immediate is read as Kraken's semantics reads it, as its
`w`-bit pattern; at 32 bits it must lie in `[-2^31, 2^32)`. -/
def logicalImm (mn : String) (w : RegWidth) (opc : Nat) (rd rn : Nat) (imm : ConstExpr) :
    Except EncodeError (Fragment RelocKind) := do
  let v ← constOf imm
  if w = .W32 then inRange s!"{mn} immediate" v (-2 ^ 31) (2 ^ 32 - 1)
  let m := widthBits w
  match encodeBitMask w (bitsOf v m) with
  | none => throw (.notBitmask v m)
  | some b =>
    return word (sf w <<< 31 ||| opc <<< 29 ||| 0x12000000 ||| b.n <<< 22 ||| b.immr <<< 16 |||
      b.imms <<< 10 ||| rn <<< 5 ||| rd)

/-- `AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON`, `ANDS`, `BICS` (shifted register), "Logical
(shifted register)": `sf opc 01010 shift N Rm imm6 Rn Rd`. -/
def logicalShift (mn : String) (w : RegWidth) (opc n : Nat) (rd rn : Nat) (r : ShiftRegExpr w) :
    Except EncodeError (Fragment RelocKind) := do
  let amt ← shiftAmount mn w r
  return word (sf w <<< 31 ||| opc <<< 29 ||| 0x0A000000 ||| shiftNum r.shift <<< 22 ||| n <<< 21 |||
    zrNum r.reg <<< 16 ||| amt <<< 10 ||| rn <<< 5 ||| rd)

/-- `MOVN`/`MOVZ`/`MOVK`, "Move wide (immediate)": `sf opc 100101 hw imm16 Rd`. The immediate
is in `[0, 65535]`: GNU `as` would read a negative one as `movn` or reject it. -/
def moveWide (mn : String) (w : RegWidth) (opc : Nat) (rd : Nat) (imm : ConstExpr)
    (sh : MovShift w) : Except EncodeError (Fragment RelocKind) := do
  let v ← constOf imm
  inRange s!"{mn} immediate" v 0 65535
  return word (sf w <<< 31 ||| opc <<< 29 ||| 0x12800000 ||| (sh.toNat / 16) <<< 21 ||| v.toNat <<< 5 |||
    rd)

/-- `SBFM`/`BFM`/`UBFM`, "Bitfield": `sf opc 100110 N immr imms Rn Rd`, `N = sf`, both fields
below the width. -/
def bitfield (mn : String) (w : RegWidth) (opc : Nat) (rd rn immr imms : Nat) :
    Except EncodeError (Fragment RelocKind) := do
  let m := widthBits w
  inRange s!"{mn} immr" immr 0 (m - 1)
  inRange s!"{mn} imms" imms 0 (m - 1)
  return word (sf w <<< 31 ||| opc <<< 29 ||| 0x13000000 ||| sf w <<< 22 ||| immr <<< 16 |||
    imms <<< 10 ||| rn <<< 5 ||| rd)

/-- `EXTR`, "Extract": `sf 00 100111 N 0 Rm imms Rn Rd`, `N = sf`, `lsb` below the width. -/
def extract (w : RegWidth) (rd rn rm lsb : Nat) : Except EncodeError (Fragment RelocKind) := do
  inRange "extr lsb" lsb 0 (widthBits w - 1)
  return word (sf w <<< 31 ||| 0x13800000 ||| sf w <<< 22 ||| rm <<< 16 ||| lsb <<< 10 ||| rn <<< 5 |||
    rd)

/-- "Data-processing (2 source)": `sf 0 0 11010110 Rm opcode Rn Rd` (`udiv` 2, `sdiv` 3,
`lslv` 8, `lsrv` 9, `asrv` 10, `rorv` 11). -/
def dp2 (w : RegWidth) (opcode : Nat) (rd rn rm : Nat) : Fragment RelocKind :=
  word (sf w <<< 31 ||| 0x1AC00000 ||| rm <<< 16 ||| opcode <<< 10 ||| rn <<< 5 ||| rd)

/-- "Data-processing (1 source)": `sf 1 0 11010110 00000 opcode Rn Rd` (`rbit` 0, `rev16` 1,
`rev` 2 at 32 bits and 3 at 64, `rev32` 2 at 64, `clz` 4, `cls` 5). -/
def dp1 (w : RegWidth) (opcode : Nat) (rd rn : Nat) : Fragment RelocKind :=
  word (sf w <<< 31 ||| 0x5AC00000 ||| opcode <<< 10 ||| rn <<< 5 ||| rd)

/-- "Data-processing (3 source)": `sf op54 11011 op31 Rm o0 Ra Rn Rd`, from the word of the
instruction with every register field zero (`madd` `0x1B000000` at 32 bits, …). -/
def dp3 (base : Nat) (rd rn rm ra : Nat) : Fragment RelocKind :=
  word (base ||| rm <<< 16 ||| ra <<< 10 ||| rn <<< 5 ||| rd)

/-- `CSEL`/`CSINC`/`CSINV`/`CSNEG`, "Conditional select":
`sf op 0 11010100 Rm cond op2 Rn Rd`. -/
def condSelect (w : RegWidth) (op op2 : Nat) (rd rn rm : Nat) (c : CondCode) :
    Fragment RelocKind :=
  word (sf w <<< 31 ||| op <<< 30 ||| 0x1A800000 ||| rm <<< 16 ||| condNum c <<< 12 ||| op2 <<< 10 |||
    rn <<< 5 ||| rd)

/-- `CCMN`/`CCMP` (register or immediate), "Conditional compare (register)" and
"(immediate)": `sf op 1 11010010 Rm|imm5 cond i 0 Rn 0 nzcv`, with `imm5 < 32` and
`nzcv < 16`. -/
def condCompare (mn : String) (w : RegWidth) (op : Nat) (rn : Nat) (rmOrImm : Nat) (imm : Bool)
    (nzcv : Nat) (c : CondCode) : Except EncodeError (Fragment RelocKind) := do
  if imm then inRange s!"{mn} immediate" rmOrImm 0 31
  inRange s!"{mn} nzcv" nzcv 0 15
  return word (sf w <<< 31 ||| op <<< 30 ||| 0x3A400000 ||| rmOrImm <<< 16 ||| condNum c <<< 12 |||
    (if imm then 1 else 0) <<< 11 ||| rn <<< 5 ||| nzcv)

end AArch64Asm.Encode
