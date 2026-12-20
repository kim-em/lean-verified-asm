/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Basic

/-!
# Decoding the ordered, exclusive and atomic accesses and the barriers

The inverses of `AArch64Asm.Encode.Atomic` (milestone 20, step 20.5):

* `exclusive`: "Load/store exclusive register", "Load/store ordered", "Compare and swap",
  "Load/store exclusive pair" and "Compare and swap pair", `size 001000 o2 L o1 Rs o0 Rt2 Rn Rt`,
  read field by field (`exclFields`);
* `atomicMem`: "Atomic memory operations", `size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt`
  (`lseFields`), reached from the load/store class `singleOther` (bit 21 set, bits 11:10 clear);
* `barrierOp`: `dmb`'s `CRm` (the system class reads `dmb` and `clrex`,
  `AArch64Asm.Decode.system`).

Words the encoder never produces decode to `none`: the unused register fields other than
`11111`; `ldlar`/`stllr` (`o2 = 1, o1 = 0, o0 = 0`); a store-exclusive whose status register is
a stored register or the base other than `sp`, and a load-exclusive pair into one register
twice (CONSTRAINED UNPREDICTABLE); `casp` with an odd register; the atomic memory operations
Kraken has no constructor for (`ldsmax`, `ldumin`, …, `st64bv`, `ldaprb` with an operand other
than `11111`, …); the `dmb` options Kraken has no name for (`CRm` 0, 4, 8 and 12); and `clrex`
with a `CRm` other than `1111`.

The decoded instruction is the encoder's input exactly: these forms have no constants and no
choice the encoding loses, so `normalise` leaves them alone.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64

/-- An ordering from its acquire and release bits (`orderAcq`'s and `orderRel`'s inverse). -/
def atomicOrder (acq rel : Nat) : AtomicOrder :=
  if acq = 1 then (if rel = 1 then .acquireRelease else .acquire)
  else if rel = 1 then .release else .plain

/-- The atomic memory operation of `o3` and `opc`, if Kraken has it. -/
def atomicOp (o3 opc : Nat) : Option AtomicOp :=
  match o3, opc with
  | 0, 0 => some .ADD
  | 0, 1 => some .CLR
  | 0, 2 => some .EOR
  | 0, 3 => some .SET
  | 1, 0 => some .SWP
  | _, _ => none

/-- `dmb`'s option of `CRm` (`barrierNum`'s inverse), if it has a name. -/
def barrierOp : Nat → Option BarrierOp
  | 1 => some .OSHLD | 2 => some .OSHST | 3 => some .OSH
  | 5 => some .NSHLD | 6 => some .NSHST | 7 => some .NSH
  | 9 => some .ISHLD | 10 => some .ISHST | 11 => some .ISH
  | 13 => some .LD | 14 => some .ST | 15 => some .SY
  | _ => none

/-- The load-acquire (`l = 1`) or store-release (`l = 0`) of `2 ^ size` bytes. -/
def orderedOp (size l rt : Nat) (a : BaseAddrExpr) : Instr :=
  match size, l with
  | 0, 0 => ⟨.W32, .STLRB (zr .W32 rt) a⟩
  | 0, _ => ⟨.W32, .LDARB (zr .W32 rt) a⟩
  | 1, 0 => ⟨.W32, .STLRH (zr .W32 rt) a⟩
  | 1, _ => ⟨.W32, .LDARH (zr .W32 rt) a⟩
  | 2, 0 => ⟨.W32, .STLR (zr .W32 rt) a⟩
  | 2, _ => ⟨.W32, .LDAR (zr .W32 rt) a⟩
  | _, 0 => ⟨.W64, .STLR (zr .W64 rt) a⟩
  | _, _ => ⟨.W64, .LDAR (zr .W64 rt) a⟩

/-- The load-acquire RCpc of `2 ^ size` bytes. -/
def ldaprOp (size rt : Nat) (a : BaseAddrExpr) : Instr :=
  match size with
  | 0 => ⟨.W32, .LDAPRB (zr .W32 rt) a⟩
  | 1 => ⟨.W32, .LDAPRH (zr .W32 rt) a⟩
  | 2 => ⟨.W32, .LDAPR (zr .W32 rt) a⟩
  | _ => ⟨.W64, .LDAPR (zr .W64 rt) a⟩

/-- The load-exclusive of `2 ^ size` bytes, acquiring if `o0 = 1`. -/
def loadExclOp (size o0 rt : Nat) (a : BaseAddrExpr) : Instr :=
  match size, o0 with
  | 0, 0 => ⟨.W32, .LDXRB (zr .W32 rt) a⟩
  | 0, _ => ⟨.W32, .LDAXRB (zr .W32 rt) a⟩
  | 1, 0 => ⟨.W32, .LDXRH (zr .W32 rt) a⟩
  | 1, _ => ⟨.W32, .LDAXRH (zr .W32 rt) a⟩
  | 2, 0 => ⟨.W32, .LDXR (zr .W32 rt) a⟩
  | 2, _ => ⟨.W32, .LDAXR (zr .W32 rt) a⟩
  | _, 0 => ⟨.W64, .LDXR (zr .W64 rt) a⟩
  | _, _ => ⟨.W64, .LDAXR (zr .W64 rt) a⟩

/-- The store-exclusive of `2 ^ size` bytes with status register `rs`, releasing if `o0 = 1`. -/
def storeExclOp (size o0 rs rt : Nat) (a : BaseAddrExpr) : Instr :=
  let st := zr .W32 rs
  match size, o0 with
  | 0, 0 => ⟨.W32, .STXRB st (zr .W32 rt) a⟩
  | 0, _ => ⟨.W32, .STLXRB st (zr .W32 rt) a⟩
  | 1, 0 => ⟨.W32, .STXRH st (zr .W32 rt) a⟩
  | 1, _ => ⟨.W32, .STLXRH st (zr .W32 rt) a⟩
  | 2, 0 => ⟨.W32, .STXR st (zr .W32 rt) a⟩
  | 2, _ => ⟨.W32, .STLXR st (zr .W32 rt) a⟩
  | _, 0 => ⟨.W64, .STXR st (zr .W64 rt) a⟩
  | _, _ => ⟨.W64, .STLXR st (zr .W64 rt) a⟩

/-- The load-exclusive pair of W (`size` 2) or X (`size` 3) registers, acquiring if `o0 = 1`. -/
def loadExclPairOp (size o0 rt rt2 : Nat) (a : BaseAddrExpr) : Instr :=
  match size, o0 with
  | 2, 0 => ⟨.W32, .LDXP (zr .W32 rt) (zr .W32 rt2) a⟩
  | 2, _ => ⟨.W32, .LDAXP (zr .W32 rt) (zr .W32 rt2) a⟩
  | _, 0 => ⟨.W64, .LDXP (zr .W64 rt) (zr .W64 rt2) a⟩
  | _, _ => ⟨.W64, .LDAXP (zr .W64 rt) (zr .W64 rt2) a⟩

/-- The store-exclusive pair with status register `rs`, releasing if `o0 = 1`. -/
def storeExclPairOp (size o0 rs rt rt2 : Nat) (a : BaseAddrExpr) : Instr :=
  let st := zr .W32 rs
  match size, o0 with
  | 2, 0 => ⟨.W32, .STXP st (zr .W32 rt) (zr .W32 rt2) a⟩
  | 2, _ => ⟨.W32, .STLXP st (zr .W32 rt) (zr .W32 rt2) a⟩
  | _, 0 => ⟨.W64, .STXP st (zr .W64 rt) (zr .W64 rt2) a⟩
  | _, _ => ⟨.W64, .STLXP st (zr .W64 rt) (zr .W64 rt2) a⟩

/-- The compare and swap of `2 ^ size` bytes. -/
def casOp (size : Nat) (o : AtomicOrder) (rs rt : Nat) (a : BaseAddrExpr) : Instr :=
  match size with
  | 0 => ⟨.W32, .CASB o (zr .W32 rs) (zr .W32 rt) a⟩
  | 1 => ⟨.W32, .CASH o (zr .W32 rs) (zr .W32 rt) a⟩
  | 2 => ⟨.W32, .CAS o (zr .W32 rs) (zr .W32 rt) a⟩
  | _ => ⟨.W64, .CAS o (zr .W64 rs) (zr .W64 rt) a⟩

/-- The compare and swap pair of W (`sz = 0`) or X registers, the pairs from `rs` and `rt`. -/
def caspOp (sz : Nat) (o : AtomicOrder) (rs rt : Nat) (a : BaseAddrExpr) : Instr :=
  match sz with
  | 0 => ⟨.W32, .CASP o (zr .W32 rs) (zr .W32 (rs + 1)) (zr .W32 rt) (zr .W32 (rt + 1)) a⟩
  | _ => ⟨.W64, .CASP o (zr .W64 rs) (zr .W64 (rs + 1)) (zr .W64 rt) (zr .W64 (rt + 1)) a⟩

/-- The atomic memory operation of `2 ^ size` bytes. -/
def lseOp (size : Nat) (op : AtomicOp) (o : AtomicOrder) (rs rt : Nat) (a : BaseAddrExpr) :
    Instr :=
  match size with
  | 0 => ⟨.W32, .ATOMICB op o (zr .W32 rs) (zr .W32 rt) a⟩
  | 1 => ⟨.W32, .ATOMICH op o (zr .W32 rs) (zr .W32 rt) a⟩
  | 2 => ⟨.W32, .ATOMIC op o (zr .W32 rs) (zr .W32 rt) a⟩
  | _ => ⟨.W64, .ATOMIC op o (zr .W64 rs) (zr .W64 rt) a⟩

/-- The exclusive, ordered and compare-and-swap class, from its fields
`size o2 L o1 Rs o0 Rt2 Rn Rt` (see the module docstring). -/
def exclFields (size o2 l o1 rs o0 rt2 rn rt : Nat) : Option Instr :=
  let a : BaseAddrExpr := ⟨sp .W64 rn⟩
  if o2 = 0 then
    if o1 = 0 then
      -- `ldxr`, `ldaxr`, `stxr`, `stlxr`.
      if rt2 ≠ 31 then none
      else if l = 1 then (if rs = 31 then some (loadExclOp size o0 rt a) else none)
      else if rs ≠ rt ∧ (rs ≠ rn ∨ rn = 31) then some (storeExclOp size o0 rs rt a) else none
    else if size < 2 then
      -- `casp`.
      if rt2 = 31 ∧ rs % 2 = 0 ∧ rt % 2 = 0 then some (caspOp size (atomicOrder l o0) rs rt a)
      else none
    -- The exclusive pairs.
    else if l = 1 then
      (if rs = 31 ∧ rt ≠ rt2 then some (loadExclPairOp size o0 rt rt2 a) else none)
    else if rs ≠ rt ∧ rs ≠ rt2 ∧ (rs ≠ rn ∨ rn = 31) then
      some (storeExclPairOp size o0 rs rt rt2 a)
    else none
  else if rt2 ≠ 31 then none
  -- `ldar`, `stlr` (`o0 = 0` is `ldlar`/`stllr`, FEAT_LOR).
  else if o1 = 0 then (if rs = 31 ∧ o0 = 1 then some (orderedOp size l rt a) else none)
  -- `cas`.
  else some (casOp size (atomicOrder l o0) rs rt a)

/-- "Load/store exclusive register", …, "Compare and swap pair": `size 001000 o2 L o1 Rs o0 Rt2
Rn Rt`. -/
def exclusive (x : Nat) : Option Instr :=
  exclFields (field x 30 2) (field x 23 1) (field x 22 1) (field x 21 1) (field x 16 5)
    (field x 15 1) (field x 10 5) (field x 5 5) (field x 0 5)

/-- "Atomic memory operations", from its fields `size A R Rs o3 opc Rn Rt`: `ldapr` (`A = 1`,
`R = 0`, `Rs = 11111`, `o3 opc = 1 100`), or an operation Kraken has. -/
def lseFields (size a r rs o3 opc rn rt : Nat) : Option Instr :=
  let b : BaseAddrExpr := ⟨sp .W64 rn⟩
  if o3 = 1 ∧ opc = 4 then (if a = 1 ∧ r = 0 ∧ rs = 31 then some (ldaprOp size rt b) else none)
  else (atomicOp o3 opc).map fun op => lseOp size op (atomicOrder a r) rs rt b

/-- "Atomic memory operations": `size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt`. -/
def atomicMem (x : Nat) : Option Instr :=
  lseFields (field x 30 2) (field x 23 1) (field x 22 1) (field x 16 5) (field x 15 1)
    (field x 12 3) (field x 5 5) (field x 0 5)

end AArch64Asm.Decode
