/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Loop
import A64Directed
import A64AtomicTests

/-!
# The exclusive retry loops' contracts (milestone 20, step 20.17)

Tests of `AArch64Asm.Atomic.Loop`, on the code `inlineBlock` accepts (not a retyped copy):

* **directed runs** of every exclusive loop the contracts cover (`A64Directed.run`), on both
  baseline paths, at every width and order (pair): the exchange and every fetch-op, `fetch_nand`
  on the `lse` paths too, and the strong compare-exchange, equal and not. Each pass ends with
  exactly the contract's postcondition: the object (and the expected slot) hold the predicted
  bytes, between intact canaries; `res` and `obs` hold the predicted full registers, seeded with
  ones in every bit; a run with too few outcomes needs one more (`needsOutcome`). The operands
  carry and borrow past the access width, and the source's high bits are garbage, so a dropped
  truncation shows. Failing store-exclusives are run under both constant choices, so both
  branches of their access check run;
* **the contracts are inhabited**: for one accepted block of each contract, a concrete state at
  a concrete layout meets the whole precondition, and the contract's safety and liveness apply
  there; for the compare-exchange, with equal and with unequal values;
* **the ties** (`*_eq_ok`) applied to blocks the constructor accepts.
-/

namespace A64AtomicLoopTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Atomic VerifiedAsm VerifiedAsm.Atomic
open A64Directed (seed withCanaries canariesIntact readCell run exitsWith needsOutcome)

/-! ## Directed runs -/

/-- The block's code, or no code. -/
def code (p : Path) (s : InlineSpec) : Kraken.AArch64.Program :=
  match inlineBlock p s with
  | .ok b => b.prog
  | .error _ => []

/-- The paths without `lse`, and those with it. -/
def basePaths : List Path := Path.all.filter (!·.lse)
def lsePaths : List Path := Path.all.filter (·.lse)

#guard basePaths.length == 2 && lsePaths.length == 2

/-- Ones in every bit: the seed of every register the code writes. -/
def ones : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- The object, at `0x1000`, and the expected slot, right after it. -/
def objA : Nat := 0x1000
def slotE (w : Width) : Nat := objA + w.bytes

/-- The access width's modulus. -/
def modW (w : Width) : Nat := 2 ^ (8 * w.bytes)

/-- `n`'s low `w` bytes, little-endian. -/
def bytesW (w : Width) (n : Nat) : List UInt8 := Int.toBytes w.bytes (n % modW w : Nat)

#guard bytesW .b2 0x1_2345 == [0x45, 0x23]

/-- The operation, at the access width, written out independently of `RmwOp.apply`. -/
def opNat (w : Width) (op : RmwOp) (x y : Nat) : Nat :=
  let m := modW w
  let x := x % m
  let y := y % m
  match op with
  | .add => (x + y) % m
  | .sub => (x + m - y) % m
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .nand => m - 1 - (x &&& y)

/-- The old values: one that carries past the width when added, one that borrows when the
source is subtracted. -/
def olds (w : Width) : List Nat := [modW w - 0x0E, 0x05]

/-- The source: garbage above every width, `0x34` in its low byte. -/
def srcVal : Nat := 0xDEAD_BEEF_CAFE_F034

/-- `res`, the full register, holds `v` zero-extended. -/
def resIs (s : MachineData) (r : XReg) (v : Nat) : Bool := s.regs.getXReg r == UInt64.ofNat v

/-! ### The exchange -/

/-- The exchange's seed: `x20 = A`, `x2` the source, `x0` (`res`) and `x5` (`st`) ones. -/
def xchgSeed (w : Width) (v : Nat) : MachineData :=
  seed [(.X20, UInt64.ofNat objA), (.X2, UInt64.ofNat srcVal), (.X0, ones), (.X5, ones)]
    (withCanaries [(BitVec.ofNat 64 objA, bytesW w v)])

/-- The exchange's exit: the cell holds the source's low bytes, `res` the old value. -/
def xchgExit (w : Width) (v : Nat) (s : MachineData) : Bool :=
  readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w srcVal) && resIs s .X0 v &&
    canariesIntact [(BitVec.ofNat 64 objA, bytesW w v)] s

-- Every exchange on a baseline path is accepted and is the exclusive loop.
#guard basePaths.all fun p => Width.all.all fun w => Order.all.all fun o =>
  A64AtomicTests.accepted p (A64AtomicTests.exchange w o) &&
    code p (A64AtomicTests.exchange w o) ==
      swapLoop w o .X20 .X2 .X0 .X5 A64AtomicTests.lr

-- One pass, and two failures then a pass, under both constant choices: the contract's exit.
#guard basePaths.all fun p => Width.all.all fun w => Order.all.all fun o => (olds w).all fun v =>
  let c := code p (A64AtomicTests.exchange w o)
  exitsWith (run c (xchgSeed w v) [true]) (xchgExit w v) &&
    [(0 : UInt64), ones].all fun k =>
      exitsWith (run c (xchgSeed w v) [false, false, true] (choose := fun _ => k)) (xchgExit w v)

-- Without a passing outcome the loop cannot end.
#guard basePaths.all fun p => Width.all.all fun w => Order.all.all fun o =>
  let c := code p (A64AtomicTests.exchange w o)
  needsOutcome (run c (xchgSeed w 5) []) && needsOutcome (run c (xchgSeed w 5) [false])

/-! ### The fetch-ops -/

/-- The fetch-op's seed: as the exchange's, with `x8` (`tmp`) ones too. -/
def rmwSeed (w : Width) (v : Nat) : MachineData :=
  seed [(.X20, UInt64.ofNat objA), (.X2, UInt64.ofNat srcVal), (.X0, ones), (.X8, ones),
    (.X5, ones)] (withCanaries [(BitVec.ofNat 64 objA, bytesW w v)])

/-- The fetch-op's exit: the cell holds `op v src`, `res` the old value. -/
def rmwExit (w : Width) (op : RmwOp) (v : Nat) (s : MachineData) : Bool :=
  readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w (opNat w op v srcVal)) &&
    resIs s .X0 v && canariesIntact [(BitVec.ofNat 64 objA, bytesW w v)] s

/-- The paths the loop contract covers for `op`: the baseline, and every path for NAND. -/
def loopPaths (op : RmwOp) : List Path := if op == .nand then Path.all else basePaths

-- On those paths, the fetch-op is accepted and is the exclusive loop; NAND on every path.
#guard RmwOp.all.all fun op => (loopPaths op).all fun p => Width.all.all fun w =>
  Order.all.all fun o =>
    A64AtomicTests.accepted p (A64AtomicTests.fetchOp w op o) &&
      code p (A64AtomicTests.fetchOp w op o) ==
        rmwLoop w op o .X20 .X2 .X0 .X8 .X5 A64AtomicTests.lr
#guard (loopPaths .nand).length == 4 && lsePaths.all fun p => p ∈ loopPaths .nand

-- The adds carry and the subtractions borrow past every width.
#guard Width.all.all fun w =>
  (olds w)[0]! % modW w + srcVal % modW w ≥ modW w && (olds w)[1]! < srcVal % modW w

#guard RmwOp.all.all fun op => (loopPaths op).all fun p => Width.all.all fun w =>
  Order.all.all fun o => (olds w).all fun v =>
    let c := code p (A64AtomicTests.fetchOp w op o)
    exitsWith (run c (rmwSeed w v) [true]) (rmwExit w op v) &&
      [(0 : UInt64), ones].all fun k =>
        exitsWith (run c (rmwSeed w v) [false, false, true] (choose := fun _ => k))
          (rmwExit w op v)

#guard RmwOp.all.all fun op => (loopPaths op).all fun p => Width.all.all fun w =>
  Order.all.all fun o =>
    let c := code p (A64AtomicTests.fetchOp w op o)
    needsOutcome (run c (rmwSeed w 5) []) && needsOutcome (run c (rmwSeed w 5) [false])

/-! ### The strong compare-exchange -/

/-- The desired value: garbage above every width. -/
def desVal : Nat := 0x0123_4567_89AB_CD5A

/-- The compare-exchange's seed: `x20 = A`, `x21 = E`, `x2` the desired value; `x12` (`exp`),
`x10` (`obs`), `x5` (`st`) and `x0` (`res`) ones. The object holds `cur`, the slot `exp`. -/
def casSlots (w : Width) (cur exp : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 objA, bytesW w cur), (BitVec.ofNat 64 (slotE w), bytesW w exp)]

def casSeed (w : Width) (cur exp : Nat) : MachineData :=
  seed [(.X20, UInt64.ofNat objA), (.X21, UInt64.ofNat (slotE w)), (.X2, UInt64.ofNat desVal),
    (.X12, ones), (.X10, ones), (.X5, ones), (.X0, ones)] (withCanaries (casSlots w cur exp))

/-- The compare-exchange's exit (`CasResult`): on equal values the object holds `des` and the
slot `exp`, with `res = 1`; otherwise the object holds `cur` and so does the slot, with
`res = 0`; `obs` holds `cur`. -/
def casExit (w : Width) (cur exp : Nat) (s : MachineData) : Bool :=
  let eq := cur % modW w == exp % modW w
  readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w (if eq then desVal else cur)) &&
    readCell s (BitVec.ofNat 64 (slotE w)) w.bytes == some (bytesW w (if eq then exp else cur)) &&
    resIs s .X0 (if eq then 1 else 0) && resIs s .X10 (cur % modW w) &&
    canariesIntact (casSlots w cur exp) s

-- Every strong compare-exchange on a baseline path is accepted and is the exclusive loop.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  A64AtomicTests.accepted p (A64AtomicTests.cas w false so fo) &&
    code p (A64AtomicTests.cas w false so fo) ==
      casLoop w false so .X20 .X21 .X2 .X12 .X10 .X5 .X0 A64AtomicTests.lr A64AtomicTests.lf
        A64AtomicTests.ld

/-- The values: equal, and unequal in the low byte only. -/
def casEq (w : Width) : Nat := modW w - 0x0E
def casNe (w : Width) : Nat := modW w - 0x0F

-- Equal values: one pass, and two failures then a pass, under both constant choices.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  let c := code p (A64AtomicTests.cas w false so fo)
  let s := casSeed w (casEq w) (casEq w)
  exitsWith (run c s [true]) (casExit w (casEq w) (casEq w)) &&
    [(0 : UInt64), ones].all fun k =>
      exitsWith (run c s [false, false, true] (choose := fun _ => k))
        (casExit w (casEq w) (casEq w))

-- Equal values need a passing outcome.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  let c := code p (A64AtomicTests.cas w false so fo)
  let s := casSeed w (casEq w) (casEq w)
  needsOutcome (run c s []) && needsOutcome (run c s [false])

-- Unequal values: no store-exclusive, so no outcome is consumed; the slot gets `cur`.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  let c := code p (A64AtomicTests.cas w false so fo)
  exitsWith (run c (casSeed w (casEq w) (casNe w)) []) (casExit w (casEq w) (casNe w)) &&
    exitsWith (run c (casSeed w (casNe w) (casEq w)) []) (casExit w (casNe w) (casEq w))

/-! ## The contracts are inhabited

One accepted block per contract, at a concrete layout, from a concrete state meeting the whole
precondition with the empty frame: the contract's safety and liveness apply there, so its
statement is not vacuous. -/

/-- The byte cell at `A` holding `v`, as `dmem`. -/
def cellMem (w : Width) (A : BitVec 64) (v : BitVec w.mem.bits) : DataMem :=
  (Int.toBytes w.bytes v.toInt).At A

/-! ### The exchange -/

def xReq : InlineSpec := A64AtomicTests.exchange .b4 .seqCst
def xProg : Kraken.AArch64.Program := xReq.prog {}

@[instance_reducible]
def xLayout : Kraken.WellFormedLayout xProg where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

theorem xValid : xReq.Valid {} := by decide +kernel

/-- `x20 = 0x2000` holding 7, `x2 = 9`. -/
def xSeed : MachineData :=
  { regs := (({} : Reg64s).setXReg .X20 0x2000#64).setXReg .X2 9#64
    dmem := cellMem .b4 0x2000 7#32 }

def xP : Progressing machine (CellG .W32) :=
  exchangeP {} rfl .b4 .seqCst .X20 .X2 .X0 .X5 A64AtomicTests.lr xValid

theorem x_pre : xP.pre xLayout ⟨7#32, Std.ExtHashMap.emp⟩ xSeed := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro i _; simp [xSeed, cellMem]
  · rw [Std.ExtHashMap.sep_emp]; rfl

/-- Safety from the seed: every prefix keeps the frame, and an end has `9` in the cell and `7`
in `res`. -/
theorem x_safe (R : SymbolResolver) :
    Safe machine (xP.exe xLayout R) (xP.stop xLayout ⟨7#32, Std.ExtHashMap.emp⟩)
      (xP.inv xLayout ⟨7#32, Std.ExtHashMap.emp⟩ xSeed)
      (fun t => ExchangePost .b4 ⟨7#32, Std.ExtHashMap.emp⟩ .X20 .X2 .X0 xSeed t.data ∧
        machine.Agree xP.clobbers xSeed t.data) ⟨xSeed, addrIn xP.prog xLayout 0⟩ :=
  xP.safe (R := R) trivial xLayout _ x_pre

theorem x_live (R : SymbolResolver) :
    Live machine (xP.exe xLayout R) (xP.stop xLayout ⟨7#32, Std.ExtHashMap.emp⟩)
      ⟨xSeed, addrIn xP.prog xLayout 0⟩ :=
  xP.live (R := R) trivial xLayout _ x_pre

/-! ### `fetch_nand`, on the `lse` path -/

def nReq : InlineSpec := A64AtomicTests.fetchOp .b2 .nand .acqRel
def nPath : Path := { lse := true }
def nProg : Kraken.AArch64.Program := nReq.prog nPath

@[instance_reducible]
def nLayout : Kraken.WellFormedLayout nProg where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

theorem nValid : nReq.Valid nPath := by decide +kernel

def nSeed : MachineData :=
  { regs := (({} : Reg64s).setXReg .X20 0x2000#64).setXReg .X2 0xFF0F#64
    dmem := cellMem .b2 0x2000 0x1234#16 }

def nP : Progressing machine (CellG .W16) :=
  fetchOpP nPath .b2 .nand (.inr rfl) .acqRel .X20 .X2 .X0 .X8 .X5 A64AtomicTests.lr nValid

theorem n_pre : nP.pre nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩ nSeed := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro i _; simp [nSeed, cellMem]
  · rw [Std.ExtHashMap.sep_emp]; rfl

theorem n_safe (R : SymbolResolver) :
    Safe machine (nP.exe nLayout R) (nP.stop nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩)
      (nP.inv nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩ nSeed)
      (fun t => FetchOpPost .b2 .nand ⟨0x1234#16, Std.ExtHashMap.emp⟩ .X20 .X2 .X0 nSeed t.data ∧
        machine.Agree nP.clobbers nSeed t.data) ⟨nSeed, addrIn nP.prog nLayout 0⟩ :=
  nP.safe (R := R) trivial nLayout _ n_pre

theorem n_live (R : SymbolResolver) :
    Live machine (nP.exe nLayout R) (nP.stop nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩)
      ⟨nSeed, addrIn nP.prog nLayout 0⟩ :=
  nP.live (R := R) trivial nLayout _ n_pre

/-! ### The strong compare-exchange, equal and unequal -/

def cReq : InlineSpec := A64AtomicTests.cas .b1 false .seqCst .acquire
def cProg : Kraken.AArch64.Program := cReq.prog {}

@[instance_reducible]
def cLayout : Kraken.WellFormedLayout cProg where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

theorem cValid : cReq.Valid {} := by decide +kernel

/-- `x20 = 0x2000` holding `cur`, `x21 = 0x2001` holding `exp`, `x2 = 0x5A`. -/
def cSeed (cur exp : BitVec 8) : MachineData :=
  { regs := ((({} : Reg64s).setXReg .X20 0x2000#64).setXReg .X21 0x2001#64).setXReg .X2 0x5A#64
    dmem := (cellMem .b1 0x2000 cur).union (cellMem .b1 0x2001 exp) }

def cP : Progressing machine (CasG .W8) :=
  compareExchangeP {} rfl .b1 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5 .X0 A64AtomicTests.lr
    A64AtomicTests.lf A64AtomicTests.ld cValid

theorem c_pre (cur exp : BitVec 8) :
    cP.pre cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩ (cSeed cur exp) := by
  have ha : xval (cSeed cur exp) .X20 = 0x2000#64 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; decide
  · intro i _; simp [cSeed, cellMem]
  · rw [Std.ExtHashMap.sep_emp]
    have h := List.disjoint_At_append (Int.toBytes 1 cur.toInt) (Int.toBytes 1 exp.toInt)
      0x2000#64 (by simp [Int.toBytes_length])
    rw [Int.toBytes_length] at h
    exact ⟨_, _, rfl, h, rfl, rfl⟩

theorem c_safe (R : SymbolResolver) (cur exp : BitVec 8) :
    Safe machine (cP.exe cLayout R) (cP.stop cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩)
      (cP.inv cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩ (cSeed cur exp))
      (fun t => CasPost .b1 ⟨cur, exp, Std.ExtHashMap.emp⟩ .X20 .X21 .X2 .X10 .X0 (cSeed cur exp)
          t.data ∧ machine.Agree cP.clobbers (cSeed cur exp) t.data)
      ⟨cSeed cur exp, addrIn cP.prog cLayout 0⟩ :=
  cP.safe (R := R) trivial cLayout _ (c_pre cur exp)

/-- Equal values (`7`, `7`) and unequal (`7`, `8`). -/
theorem c_live_eq (R : SymbolResolver) :
    Live machine (cP.exe cLayout R) (cP.stop cLayout ⟨7#8, 7#8, Std.ExtHashMap.emp⟩)
      ⟨cSeed 7#8 7#8, addrIn cP.prog cLayout 0⟩ :=
  cP.live (R := R) trivial cLayout _ (c_pre _ _)

theorem c_live_ne (R : SymbolResolver) :
    Live machine (cP.exe cLayout R) (cP.stop cLayout ⟨7#8, 8#8, Std.ExtHashMap.emp⟩)
      ⟨cSeed 7#8 8#8, addrIn cP.prog cLayout 0⟩ :=
  cP.live (R := R) trivial cLayout _ (c_pre _ _)

/-! ## The ties

Each contract's fragment is the block `inlineBlock` returns. -/

def xBlock : InlineBlock := ⟨{}, xReq, xValid⟩
def nBlock : InlineBlock := ⟨nPath, nReq, nValid⟩
def cBlock : InlineBlock := ⟨{}, cReq, cValid⟩

theorem x_ok : inlineBlock {} xReq = .ok xBlock := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩
theorem n_ok : inlineBlock nPath nReq = .ok nBlock := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩
theorem c_ok : inlineBlock {} cReq = .ok cBlock := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩

theorem x_tie :
    ∃ h, (exchangeP {} rfl .b4 .seqCst .X20 .X2 .X0 .X5 A64AtomicTests.lr h).toFragment =
      xBlock.toFragment :=
  exchangeP_eq_ok rfl x_ok

theorem n_tie : ∃ h, (fetchOpP nPath .b2 .nand (.inr rfl) .acqRel .X20 .X2 .X0 .X8 .X5
    A64AtomicTests.lr h).toFragment = nBlock.toFragment :=
  fetchOpP_eq_ok (.inr rfl) n_ok

theorem c_tie : ∃ h, (compareExchangeP {} rfl .b1 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5
    .X0 A64AtomicTests.lr A64AtomicTests.lf A64AtomicTests.ld h).toFragment = cBlock.toFragment :=
  compareExchangeP_eq_ok rfl c_ok

end A64AtomicLoopTests
