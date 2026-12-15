/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.Syntax

/-!
# Logical immediates

The immediate of `and`, `orr`, `eor` and `ands` (immediate) is a *bitmask*: an element of 2, 4,
8, 16, 32 or 64 bits holding a rotated run of ones, neither all zeros nor all ones, replicated
to the operation's width. The instruction holds it as three fields `N:immr:imms`.

`decodeBitMask` is the Arm ARM's `DecodeBitMasks(N, imms, immr, TRUE, M)` (shared pseudocode),
for `M` = 32 or 64. `encodeBitMask` computes the fields of a value directly (the smallest
element size whose replication gives the value, the run's length and its rotation), then
keeps them only if `decodeBitMask` gives the value back, so its result is right by
construction (`decodeBitMask_encodeBitMask`). That it finds every bitmask is tested
exhaustively (`tests/A64EncodeTests.lean`: every `N:immr:imms`, at both widths).

The encoding of a bitmask is unique up to the bits of `immr` above the element size: a value
replicated from an element of `e` bits is not a single rotated run in any larger element, and
the rotation of a run of ones of length `0 < k < e` within the element is unique.
`encodeBitMask` gives `immr < e`, as GNU `as` does.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64

/-- The fields of a logical immediate. -/
structure BitMaskImm where
  n : Nat
  immr : Nat
  imms : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The width of an operation, in bits. -/
def widthBits : RegWidth → Nat
  | .W32 => 32
  | .W64 => 64

/-- `x` (of `e` bits) rotated right by `r < e`. -/
def rorBits (x e r : Nat) : Nat := (x >>> r ||| x <<< (e - r)) % 2 ^ e

/-- `x` (of `e` bits) replicated `m / e` times. -/
def replicate (x e m : Nat) : Nat :=
  ((List.range (m / e)).map fun i => x <<< (i * e)).foldl (· ||| ·) 0

/-- `DecodeBitMasks(N, imms, immr, TRUE, M)` for an operation of width `w`: the value, or
`none` for a reserved encoding (`len < 1`, all-ones `imms` within the element, or `N = 1` at
32 bits). The fields must fit (`N < 2`, `immr, imms < 64`). -/
def decodeBitMask (w : RegWidth) (b : BitMaskImm) : Option Nat :=
  if b.n < 2 ∧ b.immr < 64 ∧ b.imms < 64 ∧ ¬(w = .W32 ∧ b.n = 1) then
    let x := b.n * 64 + (63 - b.imms)
    if x = 0 then none else
    let len := Nat.log2 x
    if len < 1 then none else
    let levels := 2 ^ len - 1
    if b.imms &&& levels = levels then none else
    let s := b.imms &&& levels
    let r := b.immr &&& levels
    let e := 2 ^ len
    let welem := 2 ^ (s + 1) - 1
    some (replicate (rorBits welem e r) e (widthBits w))
  else none

/-- The fields `encodeBitMask` proposes for `v` (see the module docstring), unchecked. -/
def bitMaskCandidate (w : RegWidth) (v : Nat) : Option BitMaskImm := do
  let m := widthBits w
  let e ← [2, 4, 8, 16, 32, 64].find? fun e => e ≤ m && replicate (v % 2 ^ e) e m == v
  let x := v % 2 ^ e
  let k := (List.range e).countP fun i => x.testBit i
  let r ← (List.range e).find? fun r => rorBits (2 ^ k - 1) e r == x
  -- `imms` is `NOT(e - 1)` in its high bits (`1…10` above the run length), `k - 1` below.
  return { n := if e = 64 then 1 else 0, immr := r, imms := (64 - 2 * e) % 64 + (k - 1) }

/-- The fields of the logical immediate `v` (a `w`-bit pattern), if it is one. -/
def encodeBitMask (w : RegWidth) (v : Nat) : Option BitMaskImm :=
  match bitMaskCandidate w v with
  | some b => if decodeBitMask w b = some v then some b else none
  | none => none

/-- `encodeBitMask` is right: the fields it gives decode to the value. -/
theorem decodeBitMask_encodeBitMask {w : RegWidth} {v : Nat} {b : BitMaskImm}
    (h : encodeBitMask w v = some b) : decodeBitMask w b = some v := by
  unfold encodeBitMask at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

end AArch64Asm.Encode
