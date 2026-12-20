/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Encode.Basic

/-!
# Encodings of the ordered, exclusive and atomic accesses and the barriers

Milestone 20's forms (step 20.5), by the Arm ARM's A64 encoding index. Every one addresses
`[Xn|SP]` alone (Kraken's `BaseAddrExpr`), so none has a fixup, and the word is the operands'
numbers in fixed fields.

* **"Load/store exclusive register", "Load/store ordered", "Compare and swap", "Load/store
  exclusive pair" and "Compare and swap pair"**, one class: `size 001000 o2 L o1 Rs o0 Rt2 Rn Rt`
  (`exclWord`). `o2 = 0, o1 = 0` are the exclusives `ldxr`/`ldaxr` (`L = 1`) and
  `stxr`/`stlxr` (`L = 0`), `o0` the acquire or release bit; `o2 = 0, o1 = 1` the exclusive pairs
  at `size` 2 (W) and 3 (X), and `casp` at `size` 0 (W) and 1 (X), with `L` acquire and `o0`
  release; `o2 = 1, o1 = 0, o0 = 1` the load-acquire `ldar` (`L = 1`) and store-release `stlr`
  (`L = 0`); `o2 = 1, o1 = 1` `cas`, `L` acquire and `o0` release. An unused register field is
  `11111`, as GNU `as` writes it.
* **"Atomic memory operations"**: `size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt` (`lseWord`): `ldadd`
  (`o3 opc` = `0 000`), `ldclr` (`0 001`), `ldeor` (`0 010`), `ldset` (`0 011`), `swp`
  (`1 000`), `A` acquire and `R` release; and `ldapr` (`A = 1`, `R = 0`, `Rs = 11111`,
  `1 100`).
* **`dmb`**: `0xD50330BF` with the option in `CRm` (`barrierNum`); **`clrex`**: `0xD5033F5F`,
  `CRm = 1111`, the value GNU `as` gives a bare `clrex` and Kraken prints.

**Refused, as CONSTRAINED UNPREDICTABLE** (GNU `as` only warns, and refuses them only under
`--fatal-warnings`):
* a store-exclusive whose status register `Ws` is also a transferred register (`Rt`, or `Rt2`
  in a pair), the zero registers included, or the base `Xn` (`Rn` other than `sp`):
  `EncodeError.statusOverlap`;
* a load-exclusive pair into one register twice (`Rt = Rt2`): `EncodeError.pairOverlap`. A zero
  first destination (`ldxp xzr, x1, [x4]`, atomicsabi64's 128-bit store) is not an overlap.

**Not encodable:** a `casp` whose compare or new registers are not an even-numbered register and
the next one (`x30` and `xzr` are such a pair; GNU `as` refuses the others outright).

**Accepted, as the Arm ARM permits them:** the LSE operand overlaps (`Rs = Rt`, `Rt = Rn`, `Rs`
or `Rt` the base, a `casp` base inside a pair). The `LD<OP>`, `SWP`, `CAS` and `CASP` pages
make none of them CONSTRAINED UNPREDICTABLE: their pseudocode reads the operands, then performs
the access, then writes `Rt`. GNU `as` accepts them silently.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64
open VerifiedAsm.Encode (Fragment)

/-- An ordering's acquire bit. -/
def orderAcq : AtomicOrder → Nat
  | .acquire | .acquireRelease => 1
  | .plain | .release => 0

/-- An ordering's release bit. -/
def orderRel : AtomicOrder → Nat
  | .release | .acquireRelease => 1
  | .plain | .acquire => 0

/-- The exclusive, ordered and compare-and-swap class: `size 001000 o2 L o1 Rs o0 Rt2 Rn Rt`. -/
def exclWord (size o2 l o1 rs o0 rt2 rn rt : Nat) : Nat :=
  size <<< 30 ||| 0x08000000 ||| o2 <<< 23 ||| l <<< 22 ||| o1 <<< 21 ||| rs <<< 16 |||
    o0 <<< 15 ||| rt2 <<< 10 ||| rn <<< 5 ||| rt

/-- "Atomic memory operations": `size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt`. -/
def lseWord (size a r rs o3 opc rn rt : Nat) : Nat :=
  size <<< 30 ||| 0x38200000 ||| a <<< 23 ||| r <<< 22 ||| rs <<< 16 ||| o3 <<< 15 |||
    opc <<< 12 ||| rn <<< 5 ||| rt

/-- An atomic memory operation's `o3` bit. -/
def atomicO3 : AtomicOp → Nat
  | .SWP => 1
  | .ADD | .CLR | .EOR | .SET => 0

/-- An atomic memory operation's `opc`. -/
def atomicOpc : AtomicOp → Nat
  | .ADD | .SWP => 0
  | .CLR => 1
  | .EOR => 2
  | .SET => 3

/-- A `dmb` option's `CRm`. -/
def barrierNum : BarrierOp → Nat
  | .OSHLD => 1 | .OSHST => 2 | .OSH => 3
  | .NSHLD => 5 | .NSHST => 6 | .NSH => 7
  | .ISHLD => 9 | .ISHST => 10 | .ISH => 11
  | .LD => 13 | .ST => 14 | .SY => 15

/-- A load-acquire (`l = 1`) or store-release (`l = 0`) of `2 ^ size` bytes. -/
def ordered (size l rt : Nat) (a : BaseAddrExpr) : Fragment RelocKind :=
  word (exclWord size 1 l 0 31 1 31 (spNum a.base) rt)

/-- A load-acquire RCpc of `2 ^ size` bytes. -/
def ldapr (size rt : Nat) (a : BaseAddrExpr) : Fragment RelocKind :=
  word (lseWord size 1 0 31 1 4 (spNum a.base) rt)

/-- A load-exclusive of `2 ^ size` bytes, acquiring if `o0 = 1`. -/
def loadExcl (size o0 rt : Nat) (a : BaseAddrExpr) : Fragment RelocKind :=
  word (exclWord size 0 1 0 31 o0 31 (spNum a.base) rt)

/-- A store-exclusive of `2 ^ size` bytes, releasing if `o0 = 1`, with status register `rs`:
refused when `rs` is the transferred register or the base (other than `sp`). -/
def storeExcl (mn : String) (size o0 rs rt : Nat) (a : BaseAddrExpr) :
    Except EncodeError (Fragment RelocKind) := do
  require (decide (rs ≠ rt ∧ (rs ≠ spNum a.base ∨ spNum a.base = 31))) (.statusOverlap mn)
  return word (exclWord size 0 0 0 rs o0 31 (spNum a.base) rt)

/-- A load-exclusive pair of `2 ^ size`-byte registers (`size` 2 or 3), acquiring if `o0 = 1`:
refused into one register twice. -/
def loadExclPair (mn : String) (size o0 rt rt2 : Nat) (a : BaseAddrExpr) :
    Except EncodeError (Fragment RelocKind) := do
  require (decide (rt ≠ rt2)) (.pairOverlap mn)
  return word (exclWord size 0 1 1 31 o0 rt2 (spNum a.base) rt)

/-- A store-exclusive pair, releasing if `o0 = 1`: refused when the status register `rs` is
either transferred register or the base (other than `sp`). -/
def storeExclPair (mn : String) (size o0 rs rt rt2 : Nat) (a : BaseAddrExpr) :
    Except EncodeError (Fragment RelocKind) := do
  require (decide (rs ≠ rt ∧ rs ≠ rt2 ∧ (rs ≠ spNum a.base ∨ spNum a.base = 31)))
    (.statusOverlap mn)
  return word (exclWord size 0 0 1 rs o0 rt2 (spNum a.base) rt)

/-- A compare and swap of `2 ^ size` bytes, comparing `rs` and storing `rt`. -/
def cas (size : Nat) (o : AtomicOrder) (rs rt : Nat) (a : BaseAddrExpr) : Fragment RelocKind :=
  word (exclWord size 1 (orderAcq o) 1 rs (orderRel o) 31 (spNum a.base) rt)

/-- A compare and swap pair of W (`sz = 0`) or X (`sz = 1`) registers: `rs`, `rs2` the compare
pair and `rt`, `rt2` the new pair, each an even-numbered register and the next one. -/
def casp (mn : String) (sz : Nat) (o : AtomicOrder) (rs rs2 rt rt2 : Nat) (a : BaseAddrExpr) :
    Except EncodeError (Fragment RelocKind) := do
  require (decide (rs % 2 = 0 ∧ rs2 = rs + 1 ∧ rt % 2 = 0 ∧ rt2 = rt + 1))
    (.invalidOperands s!"{mn}: registers that are not two even-numbered pairs")
  return word (exclWord sz 0 (orderAcq o) 1 rs (orderRel o) 31 (spNum a.base) rt)

/-- An atomic memory operation of `2 ^ size` bytes, with operand `rs` and destination `rt`. -/
def lse (size : Nat) (op : AtomicOp) (o : AtomicOrder) (rs rt : Nat) (a : BaseAddrExpr) :
    Fragment RelocKind :=
  word (lseWord size (orderAcq o) (orderRel o) rs (atomicO3 op) (atomicOpc op) (spNum a.base) rt)

end AArch64Asm.Encode
