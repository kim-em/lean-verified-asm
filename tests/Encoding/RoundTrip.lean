/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import Encoding.Cases
import LeanX86Asm.Decode.Normalise

/-!
# Round trip: `decode ∘ resolve ∘ encode = normalise`

For every generated instance `i` (at address `pc`, with symbols at addresses `L`):
`encode i` succeeds, its fixups resolve, the resolved bytes decode to `normalise L pc i`, and the
decoded length is the fragment's size.
-/

namespace Encoding

open LeanX86Asm.Encode LeanX86Asm.Decode

def hex (bs : List UInt8) : String :=
  " ".intercalate (bs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length = 1 then "0" ++ s else s)

/-- Symbol addresses for the round trip, with `SELF` at `pc`. -/
def symbols (pc : Int) (base : Int) : Kraken.Label → Option Int := fun s =>
  if s = "SELF" then some pc else if s = "ext2" then some (base + 16) else some base

/-- Check one instance; `none` if it passes. `allowOverflow` skips instances whose fixups
overflow with these symbol addresses. -/
def roundTrip (c : Case) (pc base : Int) (allowOverflow := false) : Option String :=
  let L := symbols pc base
  let att := Kraken.X64.ATT.instr c.instr
  match encode c.instr c.bs c.movabs with
  | .error e => some s!"{att}: encode failed: {e}"
  | .ok f =>
    match f.resolve L pc with
    | .error e => if allowOverflow then none else some s!"{att}: resolve failed: {e}"
    | .ok bytes =>
      match normalise L pc c.instr c.bs c.movabs, decodeList bytes with
      | .error e, _ => some s!"{att}: normalise failed: {e}"
      | _, .error e => some s!"{att}: [{hex bytes}] decode failed: {e}"
      | .ok n, .ok (d, len) =>
        if d == n && len == f.size then none
        else some s!"{att}: [{hex bytes}]\n  decoded    {repr d} ({len} bytes)\n  normalised {repr n} ({f.size} bytes)"

/-- All round-trip failures over the generated instances. -/
def roundTripFailures (m : Mode) (seed : Nat) : List String :=
  let cases := acceptedCases m seed
  cases.filterMap (roundTrip · 0x10 0x50) ++
    cases.filterMap (roundTrip · 0x400000 0x7FFF0000 (allowOverflow := true))

end Encoding
