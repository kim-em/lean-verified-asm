/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Atomic

/-!
# Decoding the load/store classes

"Load/store register (unsigned immediate)", "(unscaled immediate)", "(immediate post-indexed)",
"(immediate pre-indexed)", "(register offset)" and "Load/store register pair (offset, post- and
pre-indexed)" of the Arm ARM's A64 encoding index for general registers, the inverses of
`AArch64Asm.Encode.LoadStore`. A single load or store is selected by `size` and `opc`
(`singleOp`, `unscaledOp`), as in the encoder.

Words the encoder never produces decode to `none`: the unallocated `size`/`opc` pairs,
`prfum` and `prfm` with writeback, the unprivileged forms (`ldtr`, …), the prefetch operations
Kraken has no name for, register-offset `option`s other than `uxtw`/`lsl`/`sxtw`/`sxtx`, a byte
access's register offset with `S = 0` (the encoder writes `S = 1` for its shift 0, as GNU `as`
does for the printed `lsl #0`), writeback to a transferred register and a pair load into one
register twice (CONSTRAINED UNPREDICTABLE), and the no-allocate pairs (`ldnp`, `stnp`) and
`stgp`.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64

/-- The `prfm` operation numbered `n` (the `Rt` field), if Kraken names it. -/
def prfop : Nat → Option PrefetchOp
  | 0 => some .pldl1keep | 1 => some .pldl1strm | 2 => some .pldl2keep | 3 => some .pldl2strm
  | 4 => some .pldl3keep | 5 => some .pldl3strm
  | 8 => some .plil1keep | 9 => some .plil1strm | 10 => some .plil2keep | 11 => some .plil2strm
  | 12 => some .plil3keep | 13 => some .plil3strm
  | 16 => some .pstl1keep | 17 => some .pstl1strm | 18 => some .pstl2keep | 19 => some .pstl2strm
  | 20 => some .pstl3keep | 21 => some .pstl3strm
  | _ => none

/-- The single load or store of `size` and `opc` through `a`, transferring register `rt` (for
`prfm`, `size` 3 and `opc` 2, the operation). -/
def singleOp (size opc rt : Nat) (a : AddrExpr) : Option Instr :=
  match size, opc with
  | 3, 0 => some ⟨.W64, .STR (zr .W64 rt) a⟩
  | 3, 1 => some ⟨.W64, .LDR (zr .W64 rt) (.addr a)⟩
  | 3, 2 => (prfop rt).map fun p => ⟨.W64, .PRFM p a⟩
  | 2, 0 => some ⟨.W32, .STR (zr .W32 rt) a⟩
  | 2, 1 => some ⟨.W32, .LDR (zr .W32 rt) (.addr a)⟩
  | 2, 2 => some ⟨.W64, .LDRSW (zr .W64 rt) (.addr a)⟩
  | 1, 0 => some ⟨.W32, .STRH (zr .W32 rt) a⟩
  | 1, 1 => some ⟨.W32, .LDRH (zr .W32 rt) a⟩
  | 1, 2 => some ⟨.W64, .LDRSH (zr .W64 rt) a⟩
  | 1, 3 => some ⟨.W32, .LDRSH (zr .W32 rt) a⟩
  | 0, 0 => some ⟨.W32, .STRB (zr .W32 rt) a⟩
  | 0, 1 => some ⟨.W32, .LDRB (zr .W32 rt) a⟩
  | 0, 2 => some ⟨.W64, .LDRSB (zr .W64 rt) a⟩
  | 0, 3 => some ⟨.W32, .LDRSB (zr .W32 rt) a⟩
  | _, _ => none

/-- The unscaled load or store of `size` and `opc` (`prfum` is not in the encoder's set). -/
def unscaledOp (size opc rt : Nat) (a : UnscaledAddrExpr) : Option Instr :=
  match size, opc with
  | 3, 0 => some ⟨.W64, .STUR (zr .W64 rt) a⟩
  | 3, 1 => some ⟨.W64, .LDUR (zr .W64 rt) a⟩
  | 2, 0 => some ⟨.W32, .STUR (zr .W32 rt) a⟩
  | 2, 1 => some ⟨.W32, .LDUR (zr .W32 rt) a⟩
  | 2, 2 => some ⟨.W64, .LDURSW (zr .W64 rt) a⟩
  | 1, 0 => some ⟨.W32, .STURH (zr .W32 rt) a⟩
  | 1, 1 => some ⟨.W32, .LDURH (zr .W32 rt) a⟩
  | 1, 2 => some ⟨.W64, .LDURSH (zr .W64 rt) a⟩
  | 1, 3 => some ⟨.W32, .LDURSH (zr .W32 rt) a⟩
  | 0, 0 => some ⟨.W32, .STURB (zr .W32 rt) a⟩
  | 0, 1 => some ⟨.W32, .LDURB (zr .W32 rt) a⟩
  | 0, 2 => some ⟨.W64, .LDURSB (zr .W64 rt) a⟩
  | 0, 3 => some ⟨.W32, .LDURSB (zr .W32 rt) a⟩
  | _, _ => none

/-- Writeback to base `rn` is allowed: the base is `sp`, or no transferred register. -/
def writebackOk (rn : Nat) (rts : List Nat) : Bool := rn = 31 || !rts.contains rn

/-- "Load/store register (unsigned immediate)": `size 111 0 01 opc imm12 Rn Rt`, the byte
offset `imm12 × 2 ^ size`. -/
def singleUnsigned (x : Nat) : Option Instr :=
  let size := field x 30 2
  let a : AddrExpr := ⟨sp .W64 (field x 5 5), .imm ⟨imm (field x 10 12 * 2 ^ size), none⟩⟩
  singleOp size (field x 22 2) (field x 0 5) a

/-- The memory index's extend (`memExtendNum`'s inverse), for `option` 2, 3, 6 or 7. -/
def memExtendType : Nat → Option MemExtendType
  | 2 => some .UXTW | 3 => some .UXTX | 6 => some .SXTW | 7 => some .SXTX
  | _ => none

/-- The index shift `S × size` of a register offset: `S = 1` is shift 0 for a byte access (and
`S = 0` is not produced), otherwise `S = 1` is `size`. -/
def memExtendAmount (size s : Nat) : Option MemExtendAmount :=
  if size = 0 then (if s = 1 then some .E0 else none)
  else if s = 0 then some .E0
  else if size = 1 then some .E1
  else if size = 2 then some .E2
  else some .E3

/-- The other single load/store classes, `size 111 0 00 opc …`: with bit 21 clear,
"unscaled immediate" (bits 11:10 = 00), "immediate post-indexed" (01) and "pre-indexed" (11)
`imm9`; with bit 21 set and bits 11:10 = 10, "register offset" (`Rm option S`), and with
bits 11:10 = 00 "Atomic memory operations" (`atomicMem`). -/
def singleOther (x : Nat) : Option Instr := do
  let size := field x 30 2
  let opc := field x 22 2
  let rn := field x 5 5
  let rt := field x 0 5
  let kind := field x 10 2
  if field x 21 1 = 0 then
    let off := imm (sext (field x 12 9) 9)
    if kind = 0 then unscaledOp size opc rt ⟨sp .W64 rn, off⟩
    else if kind = 2 then none
    else
      -- `prfm` has no pre- or post-indexed form.
      guard (!(size = 3 ∧ opc = 2) ∧ writebackOk rn [rt])
      singleOp size opc rt
        ⟨sp .W64 rn, .imm ⟨off, some (if kind = 1 then .Post else .Pre)⟩⟩
  else if kind = 0 then atomicMem x
  else do
    guard (kind = 2)
    let option := field x 13 3
    let type ← memExtendType option
    let amount ← memExtendAmount size (field x 12 1)
    let rm := field x 16 5
    let reg : RegOrZrW := if option % 4 = 3 then ⟨.W64, zr .W64 rm⟩ else ⟨.W32, zr .W32 rm⟩
    singleOp size opc rt ⟨sp .W64 rn, .reg ⟨reg, ⟨type, amount⟩⟩⟩

/-- The pair of `opc` and `L` through `a`, transferring registers `rt` and `rt2`: `opc` 0 (W),
2 (X), or 1 with `L = 1` (`ldpsw`). -/
def pairOp (opc l rt rt2 : Nat) (a : AddrExpr) : Option Instr :=
  match opc, l with
  | 0, 0 => some ⟨.W32, .STP (zr .W32 rt) (zr .W32 rt2) a⟩
  | 0, _ => some ⟨.W32, .LDP (zr .W32 rt) (zr .W32 rt2) a⟩
  | 2, 0 => some ⟨.W64, .STP (zr .W64 rt) (zr .W64 rt2) a⟩
  | 2, _ => some ⟨.W64, .LDP (zr .W64 rt) (zr .W64 rt2) a⟩
  | 1, 1 => some ⟨.W64, .LDPSW (zr .W64 rt) (zr .W64 rt2) a⟩
  | _, _ => none

/-- "Load/store register pair": `opc 101 0 idx L imm7 Rt2 Rn Rt`, `idx` post-index 1, offset
2, pre-index 3; `opc` 0 (W), 2 (X), or 1 with `L = 1` (`ldpsw`); the offset `imm7` scaled by
the register size. -/
def pair (x : Nat) : Option Instr := do
  let opc := field x 30 2
  let idx := field x 23 2
  let l := field x 22 1
  let rt := field x 0 5
  let rt2 := field x 10 5
  let rn := field x 5 5
  guard (idx ≠ 0 ∧ (l = 1 → rt ≠ rt2) ∧ (idx = 2 || writebackOk rn [rt, rt2]))
  let scale := if opc = 2 then 3 else 2
  let index : Option Index := if idx = 1 then some .Post else if idx = 3 then some .Pre else none
  let a : AddrExpr := ⟨sp .W64 rn, .imm ⟨imm (sext (field x 15 7) 7 * 2 ^ scale), index⟩⟩
  pairOp opc l rt rt2 a

end AArch64Asm.Decode
