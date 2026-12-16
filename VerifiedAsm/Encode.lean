/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Layout
public import VerifiedAsm.Elf.Format

/-!
# Machine code fragments, over an architecture's relocation kinds

An encoder turns one instruction into a `Fragment K`: its bytes, with zero placeholders where
its fixups apply, each fixup a field holding a symbol's address plus an addend, of a relocation
kind `K` of the architecture. What the core needs to know of a kind is a `RelocInfo K`:

* `elfName` and `elfType`: the ELF relocation type, as `readelf -r` prints it and as `r_info`
  holds it;
* `pcrel`: whether the relocation subtracts the address of the patched field (`S + A - P`
  rather than `S + A`);
* `bytes`: the width of the patched field;
* `value`: what the relocation computes from the target `S + A` and the place `P` (by default
  `S + A - P` or `S + A`, after `pcrel`; AArch64's page-relative kinds compute
  `Page(S + A) - Page(P)`);
* `viaGot`: whether the relocation is against the symbol's GOT slot rather than the symbol
  (AArch64's `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC`, whose `S` is the slot's address
  `G(GDAT(S))`); `false` by default;
* `addendZero`: whether the kind takes no addend (AAELF64 defines `ADR_GOT_PAGE` and
  `LD64_GOT_LO12_NC` only with `A = 0`): `Fragment.check`, and so `resolve` and `relocs`, refuse
  a fixup of such a kind with a nonzero addend; `false` by default;
* `apply`: patch the field's bytes with that value, checking the range, scaling and alignment
  the kind requires (as a static linker checks them), or say why it can't.

`Fragment.resolve L pc f` places `f` at address `pc` and applies each fixup with its symbol's
address under `L`, as a static linker would. Given final addresses its result is exact. Given
section offsets (an assembler's layout, before the linker places the section) it is exact only
for a kind whose value does not depend on where the section is placed: `S + A - P` with the
symbol in the fragment's own section (a local branch), but not `S + A`, nor a page-relative
kind such as AArch64's `ADR_PREL_PG_HI21` (`Page(S + A) - Page(P)` changes with the section's
address modulo the page size, unless its alignment fixes that), whose relocation must be kept.
Tests use it to compare resolved bytes with resolved instructions. `Fragment.relocs` gives the
ELF relocations the object writer (`VerifiedAsm.Elf.writeObject`) records, in offset order.

`Fragment.resolveWith S pc f` is the same with a symbol map per kind, `S k l` the address a fixup
of kind `k` against `l` uses. `withGot L G` is the map of a link with a GOT: the symbols at `L`,
and their GOT slots at `G` for the `viaGot` kinds (a missing slot is "no GOT slot for l", not
an undefined symbol). The symbol-only entry points refuse what one address per symbol can't
say, where a GOT slot is: `Fixup.value L` a fixup of a `viaGot` kind, pointing to
`valueWith (withGot L G)`, and `Fragment.resolve L` a fragment with one (`Fragment.hasGot`),
pointing to `resolveWith (withGot L G)`. On anything else they are `valueWith` and
`resolveWith` with `fun _ => L` (`Fixup.value_eq_valueWith`,
`Fragment.resolve_eq_resolveWith`), and so the same as under `withGot L G`.

Milestone 15 (step 15.1) adds these for AArch64; the x86-64 encoder keeps its own fragments
(`X86Asm.Encode.Fragment`, over `X86Asm.Encode.RelocKind`), with its GOT, PLT and TLS kinds.
The toy architecture of `tests/ToyArch.lean` is this module's first client and its tests.
-/

@[expose] public section

namespace VerifiedAsm.Encode

/-- What the core needs to know of a relocation kind `K` (see the module documentation). -/
class RelocInfo (K : Type) where
  /-- The ELF relocation type's name, as `readelf -r` prints it (`R_AARCH64_CALL26`). -/
  elfName : K → String
  /-- The ELF relocation type (`r_info`'s type). -/
  elfType : K → Nat
  /-- Whether the relocation subtracts the address of the patched field. -/
  pcrel : K → Bool
  /-- The width of the patched field, in bytes. -/
  bytes : K → Nat
  /-- The value the relocation computes from the target `S + A` and the place `P`, the address
  of the patched field. -/
  value (k : K) (target place : Int) : Int := if pcrel k then target - place else target
  /-- Whether the relocation is against the symbol's GOT slot: its `S` is the address of the
  slot, `G(GDAT(S))`, not of the symbol. -/
  viaGot : K → Bool := fun _ => false
  /-- Whether the relocation takes no addend: a fixup of this kind must have addend 0. -/
  addendZero : K → Bool := fun _ => false
  /-- Patch the field's `bytes k` bytes (the instruction word or data around the field) with
  the value, or say why the value doesn't fit: out of range, not a multiple of the field's
  scale, misaligned. -/
  apply : K → Int → List UInt8 → Except String (List UInt8)

/-- A placeholder field to be patched with a symbol's address: at byte `offset` of the
fragment, a field of `RelocInfo.bytes kind` bytes holding the relocation of `symbol + addend`.
-/
structure Fixup (K : Type) where
  offset : Nat
  kind : K
  symbol : Kraken.Label
  addend : Int
  deriving DecidableEq, Repr, Inhabited

/-- The machine code of one instruction: its bytes, with zero placeholders where `fixups`
apply (in the fields' other bits, the instruction's own). -/
structure Fragment (K : Type) where
  bytes : List UInt8
  fixups : List (Fixup K) := []
  deriving DecidableEq, Repr, Inhabited

variable {K : Type}

def Fragment.size (f : Fragment K) : Nat := f.bytes.length

/-- The unsigned little-endian number `bs` holds. -/
def readLe (bs : List UInt8) : Nat := bs.foldr (fun b acc => acc * 256 + b.toNat) 0

/-- `w` with its `n` bits from bit `lo` replaced by the low `n` bits of `v` (two's
complement). -/
def setBits (w lo n : Nat) (v : Int) : Nat :=
  let m : Nat := 2 ^ n
  w - w / 2 ^ lo % m * 2 ^ lo + (v % (m : Int)).toNat * 2 ^ lo

/-- How a field's value is checked before it is packed. -/
inductive Overflow where
  /-- The value fits the field as a signed number. -/
  | signed
  /-- The value fits the field as an unsigned number. -/
  | unsigned
  /-- The low bits are kept, whatever the value (AAELF64's `_NC` kinds). -/
  | truncate
  deriving DecidableEq, Repr, Inhabited

/-- Pack `v` into the `width`-bit field at bit `lo` of the little-endian word `word`, after
dividing it by `2 ^ shift`: the field must be at least one bit wide and lie inside `word`,
`v` must be a multiple of `2 ^ shift`, and the quotient fit the field as `check` says. -/
def packField (word : List UInt8) (v : Int) (shift lo width : Nat)
    (check : Overflow) : Except String (List UInt8) := do
  unless 0 < width do throw "a field of width 0"
  unless lo + width ≤ 8 * word.length do
    throw s!"a {width}-bit field at bit {lo} past the end of a {word.length}-byte word"
  unless v % 2 ^ shift = 0 do throw s!"{v} is not a multiple of {2 ^ shift}"
  let x := v / 2 ^ shift
  let ok : Bool := match check with
    | .signed => decide (-2 ^ (width - 1) ≤ x) && decide (x < 2 ^ (width - 1))
    | .unsigned => decide (0 ≤ x) && decide (x < 2 ^ width)
    | .truncate => true
  unless ok do
    let kind := if check == .signed then "signed" else "unsigned"
    let scaled := if shift = 0 then "" else s!", scaled by {2 ^ shift}"
    throw s!"{v} is out of range for a {width}-bit {kind} field{scaled}"
  return Elf.le word.length (setBits (readLe word) lo width x)

section
variable [RelocInfo K]

/-- How a fixup is named in messages. -/
def Fixup.describe (x : Fixup K) : String :=
  s!"{RelocInfo.elfName x.kind} against {x.symbol} at offset {x.offset}"

/-- The value a fixup puts in its field, for a fragment at `pc`, with the address a fixup of
kind `k` against `l` uses at `S k l` (the symbol's, or for a `viaGot` kind its GOT slot's). -/
def Fixup.valueWith (S : K → Kraken.Label → Option Int) (pc : Int) (f : Fixup K) :
    Except String Int :=
  match S f.kind f.symbol with
  | some s => .ok (RelocInfo.value f.kind (s + f.addend) (pc + f.offset))
  | none => .error <| match RelocInfo.viaGot f.kind with
    | true => s!"no GOT slot for {f.symbol}"
    | false => s!"undefined symbol {f.symbol}"

/-- The value a fixup puts in its field, for a fragment at `pc`, with symbols at `L`. One
address per symbol can't resolve a fixup against a GOT slot (`RelocInfo.viaGot`), so one is
refused: it is resolved by `valueWith (withGot L G)`, with the slots at `G`. -/
def Fixup.value (L : Kraken.Label → Option Int) (pc : Int) (f : Fixup K) : Except String Int :=
  match RelocInfo.viaGot f.kind with
  | true => .error s!"{f.describe}: a fixup against a GOT slot, which Fixup.value (one address \
      per symbol) can't resolve: use Fixup.valueWith (withGot L G), the slots at G"
  | false => f.valueWith (fun _ => L) pc

/-- On a fixup of a kind that is not `viaGot`, `value L` is `valueWith` with `L` for every
kind. -/
theorem Fixup.value_eq_valueWith (L : Kraken.Label → Option Int) (pc : Int) (f : Fixup K)
    (h : RelocInfo.viaGot f.kind = false) : f.value L pc = f.valueWith (fun _ => L) pc := by
  simp only [Fixup.value, h]

/-- The symbol map of a link with a GOT: a fixup of a `viaGot` kind against `l` uses the
address of `l`'s GOT slot, `G l`; any other, the address of `l`, `L l`. -/
def withGot (L G : Kraken.Label → Option Int) : K → Kraken.Label → Option Int :=
  fun k => if RelocInfo.viaGot k then G else L

/-- Check that the fixup's addend is 0 if its kind takes none (`RelocInfo.addendZero`), and that
its field lies inside a fragment of `size` bytes. -/
def Fixup.checkIn (size : Nat) (x : Fixup K) : Except String Unit := do
  unless !RelocInfo.addendZero x.kind || x.addend == 0 do
    throw s!"{x.describe}: addend {x.addend}, but the relocation takes none (its addend must be 0)"
  let n := RelocInfo.bytes x.kind
  unless x.offset + n ≤ size do
    throw s!"{x.describe}: a {n}-byte field past the fragment's end ({size})"

/-- Check that every fixup's field lies inside the fragment, and that a fixup of a kind that
takes no addend has none (`resolve` and `relocs` check it). -/
def Fragment.check (f : Fragment K) : Except String Unit :=
  f.fixups.forM (·.checkIn f.bytes.length)

/-- Apply every fixup of `f`, placed at `pc`, a fixup of kind `k` against `l` with the address
`S k l`: each field must lie inside the fragment (`Fragment.check`), and its value fit it
(`RelocInfo.apply`). -/
def Fragment.resolveWith (S : K → Kraken.Label → Option Int) (pc : Int) (f : Fragment K) :
    Except String (List UInt8) := do
  f.check
  f.fixups.foldlM (init := f.bytes) fun bs x => do
    let n := RelocInfo.bytes x.kind
    let at_ := x.describe
    let new ← match RelocInfo.apply x.kind (← x.valueWith S pc) ((bs.drop x.offset).take n) with
      | .ok b => pure b
      | .error e => throw s!"{at_}: {e}"
    unless new.length = n do
      throw s!"{at_}: the patched field has {new.length} bytes, not {n}"
    return bs.take x.offset ++ new ++ bs.drop (x.offset + n)

/-- Whether a fragment has a fixup of a `viaGot` kind (against a GOT slot). -/
def Fragment.hasGot (f : Fragment K) : Bool := f.fixups.any (RelocInfo.viaGot ·.kind)

/-- Apply every fixup of `f`, placed at `pc`, with symbols at `L`: each field must lie inside
the fragment (`Fragment.check`), and its value fit it (`RelocInfo.apply`). One address per
symbol can't resolve a fixup against a GOT slot (`RelocInfo.viaGot`), so a fragment with one
is refused: it is resolved by `resolveWith (withGot L G)`, with the slots at `G`. -/
def Fragment.resolve (L : Kraken.Label → Option Int) (pc : Int) (f : Fragment K) :
    Except String (List UInt8) := do
  if let some x := f.fixups.find? (RelocInfo.viaGot ·.kind) then
    throw s!"{x.describe}: a fixup against a GOT slot, which Fragment.resolve (one address per \
      symbol) can't resolve: use Fragment.resolveWith (withGot L G), the slots at G"
  f.resolveWith (fun _ => L) pc

/-- On a fragment with no GOT fixup, `resolve L` is `resolveWith` with `L` for every kind (so
also `resolveWith (withGot L G)`, for any `G`). -/
theorem Fragment.resolve_eq_resolveWith (L : Kraken.Label → Option Int) (pc : Int)
    (f : Fragment K) (h : f.hasGot = false) : f.resolve L pc = f.resolveWith (fun _ => L) pc := by
  have : f.fixups.find? (RelocInfo.viaGot ·.kind) = none := by
    simp only [Fragment.hasGot, List.any_eq_false] at h
    simpa [List.find?_eq_none] using h
  simp [Fragment.resolve, this]

/-- A fixup as the ELF relocation the object writer records, for a fragment at offset `base`
of its section. -/
def Fixup.reloc (base : Nat) (f : Fixup K) : Elf.Reloc :=
  { offset := base + f.offset, type := RelocInfo.elfType f.kind, target := .sym f.symbol,
    addend := f.addend }

/-- The ELF relocations of a fragment at offset `base` of its section, in offset order (fixups
at the same offset in their order), as the object writer requires; every fixup's field must lie
inside the fragment (`Fragment.check`). -/
def Fragment.relocs (base : Nat) (f : Fragment K) : Except String (List Elf.Reloc) := do
  f.check
  return (f.fixups.map (·.reloc base)).mergeSort (·.offset ≤ ·.offset)

end

end VerifiedAsm.Encode
