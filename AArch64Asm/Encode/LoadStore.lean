/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Encode.Basic

/-!
# Load and store encodings

The load/store classes of the Arm ARM's A64 encoding index for general registers:
"Load/store register" (unsigned immediate, unscaled immediate, immediate post-indexed and
pre-indexed, register offset) and "Load/store register pair" (offset, post-indexed,
pre-indexed). A single load or store is described by its `size` (log2 of the access in bytes)
and `opc` (store 0, load 1, signed load to 64 bits 2, signed load to 32 bits 3; `prfm` is
`size` 3, `opc` 2), which give every one of its forms.

* `index = none` is the *scaled unsigned* offset only: a multiple of the access size in
  `[0, 4095 × size]`, or `:lo12:sym + k` (`LDSTn_ABS_LO12_NC`), or, in a 64-bit `ldr` only
  (`size` 3, `opc` 1), `:got_lo12:s`, `:gottprel_lo12:s` or `:tlsdesc_lo12:s` of a bare symbol
  (`LD64_GOT_LO12_NC`, `TLSIE_LD64_GOTTPREL_LO12_NC`, `TLSDESC_LD64_LO12`:
  `RelocKind.modLd64`; not in `str`, narrower loads, `ldrsw` or `prfm`, where GNU `as` would
  write the same 8-scaled relocation). Any other offset is refused
  (`EncodeError.unscaledOffset`): GNU `as` would assemble it as `ldur`/`stur`, which Kraken
  writes `LDUR`/`STUR` (decision D3).
* Pre- and post-index offsets are in `[-256, 255]`.
* A register offset is `Xm` with `lsl` (`uxtx`) or `sxtx`, or `Wm` with `uxtw` or `sxtw`,
  shifted by 0 or by log2 of the size. Kraken prints the amount (`lsl #0`), which GNU `as`
  encodes with `S = 1` for a byte access and `S = 0` otherwise; so does the encoder.
* Writeback to a base register that is also transferred, and a pair load into one register
  twice, are CONSTRAINED UNPREDICTABLE: refused.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64
open VerifiedAsm.Encode (Fragment)

/-- A single load or store (or `prfm`): its mnemonic, size, `opc` and transfer register (the
`Rt` field; for `prfm`, the operation). `reg` is the transferred general register, for the
writeback check (`none` for the zero register and `prfm`). -/
structure Single where
  mn : String
  size : Nat
  opc : Nat
  rt : Nat
  reg : Option XReg
  deriving Repr

/-- The word of a single load or store's class, without its offset fields. -/
def Single.base (s : Single) (rn : Nat) : Nat :=
  s.size <<< 30 ||| 0x38000000 ||| s.opc <<< 22 ||| rn <<< 5 ||| s.rt

/-- The `option` field of a memory index register. -/
def memExtendNum : MemExtendType → Nat
  | .UXTW => 2 | .UXTX => 3 | .SXTW => 6 | .SXTX => 7

/-- The shift of a memory index register. -/
def memExtendAmountNum : MemExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3

/-- Refuse writeback to a register the instruction transfers. -/
def checkWriteback (mn : String) (base : Option XReg) (regs : List (Option XReg)) :
    Except EncodeError Unit :=
  match base with
  | some b => require (!regs.contains (some b)) (.writebackOverlap mn)
  | none => .ok ()

/-- A single load or store through an `AddrExpr`. `writeback` says whether pre- and
post-indexing are allowed (not for `prfm`). -/
def single (s : Single) (a : AddrExpr) (writeback : Bool := true) :
    Except EncodeError (Fragment RelocKind) := do
  let rn := spNum a.base
  let bytes := 2 ^ s.size
  match a.off with
  | .imm { imm, index := none } =>
    let base := s.base rn ||| 0x01000000
    match imm with
    | .lo12 (.sym m l) =>
      match RelocKind.modLd64 m with
      | some k =>
        -- `LDR (immediate)` of an X register: `size` 3, `opc` 1.
        require (s.size == 3 && s.opc == 1) (.unsupportedExpr imm)
        return wordFix base k l 0
      | none => throw (.unsupportedExpr imm)
    | .lo12 e =>
      let (l, k) ← symOf imm e
      return wordFix base (.ldstLo12 s.size) l k
    | e =>
      let v ← constOf e
      require (decide (0 ≤ v ∧ v % bytes = 0 ∧ v / bytes < 4096))
        (.unscaledOffset s.mn v bytes)
      return word (base ||| (v / bytes).toNat <<< 10)
  | .imm { imm, index := some idx } =>
    require writeback (.invalidOperands s!"{s.mn} with writeback")
    let v ← constOf imm
    inRange s!"{s.mn} pre/post-index offset" v (-256) 255
    checkWriteback s.mn (spReg? a.base) [s.reg]
    let bits := match idx with | .Post => 1 | .Pre => 3
    return word (s.base rn ||| bitsOf v 9 <<< 12 ||| bits <<< 10)
  | .reg { reg, ext := { type, amount } } =>
    let x := match type with | .UXTX | .SXTX => true | .UXTW | .SXTW => false
    require (reg.w = if x then .W64 else .W32) (.invalidOperands s!"{s.mn}: a \
      {if x then "64" else "32"}-bit index register is needed with this extend")
    let amt := memExtendAmountNum amount
    let sBit ← if amt = 0 then pure (if s.size = 0 then 1 else 0)
      else if amt = s.size then pure 1
      else throw (.invalidOperands s!"{s.mn}: index shift {amt} (0 or {s.size})")
    return word (s.base rn ||| 1 <<< 21 ||| zrNum reg.reg <<< 16 ||| memExtendNum type <<< 13 |||
      sBit <<< 12 ||| 2 <<< 10)

/-- A single unscaled load or store (`ldur`, `stur`, …): an offset in `[-256, 255]`. -/
def unscaled (s : Single) (a : UnscaledAddrExpr) : Except EncodeError (Fragment RelocKind) := do
  let v ← constOf a.imm
  inRange s!"{s.mn} offset" v (-256) 255
  return word (s.base (spNum a.base) ||| bitsOf v 9 <<< 12)

/-- A load or store pair, "Load/store register pair": `opc 101 0 idx L imm7 Rt2 Rn Rt`
(`idx`: post-index 1, offset 2, pre-index 3), the offset a multiple of `2 ^ scale` with
quotient in `[-64, 63]`. -/
def pair (mn : String) (opc l scale : Nat) (rt rt2 : Nat) (r1 r2 : Option XReg) (a : AddrExpr) :
    Except EncodeError (Fragment RelocKind) := do
  if l = 1 then require (rt != rt2) (.pairOverlap mn)
  match a.off with
  | .reg _ => throw (.invalidOperands s!"{mn} with a register offset")
  | .imm { imm, index } =>
    let v ← constOf imm
    let sz : Int := 2 ^ scale
    require (v % sz = 0) (.misaligned s!"{mn} offset" v (2 ^ scale))
    inRange s!"{mn} offset" v (-64 * sz) (63 * sz)
    let idx := match index with | none => 2 | some .Post => 1 | some .Pre => 3
    if index.isSome then checkWriteback mn (spReg? a.base) [r1, r2]
    return word (opc <<< 30 ||| 0x28000000 ||| idx <<< 23 ||| l <<< 22 ||| bitsOf (v / sz) 7 <<< 15 |||
      rt2 <<< 10 ||| spNum a.base <<< 5 ||| rt)

/-- The `Rt` field of `prfm`: the type (`pld` 0, `pli` 1, `pst` 2), the target cache level
less one, and the policy (`keep` 0, `strm` 1). -/
def prfopNum : PrefetchOp → Nat
  | .pldl1keep => 0 | .pldl1strm => 1 | .pldl2keep => 2 | .pldl2strm => 3
  | .pldl3keep => 4 | .pldl3strm => 5
  | .plil1keep => 8 | .plil1strm => 9 | .plil2keep => 10 | .plil2strm => 11
  | .plil3keep => 12 | .plil3strm => 13
  | .pstl1keep => 16 | .pstl1strm => 17 | .pstl2keep => 18 | .pstl2strm => 19
  | .pstl3keep => 20 | .pstl3strm => 21

end AArch64Asm.Encode
