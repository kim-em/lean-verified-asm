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
  ones in every bit; a run with too few outcomes needs one more (`needsOutcome`). Every value
  comes from one generator (`fx`): at each width a value with the top bit clear and one with it
  set, a carry and a borrow past the width, and the source and desired value with garbage high
  bits, every one with a distinct non-zero byte in every position, so a dropped truncation, a
  lost or repeated byte, or a sign extension shows. The compare-exchange mismatches differ from
  each object value in exactly one byte, at every byte position of the width, both ways round,
  and at 8 bytes one agrees in its low 32 bits (`casMismatches`), so a compare narrower than the
  width shows. Failing store-exclusives are run under both constant choices, so both branches of
  their access check run;
* **mutations**: sign-extending the narrow load-exclusive's register (`ldrsb`/`ldrsh`/`ldrsw`
  reloads, or `sxtb`/`sxth`/`sxtw`) is rejected on the set values and agrees on the clear ones;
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

/-- The number whose little-endian bytes are `bs`. -/
def ofBytes (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

#guard ofBytes [0x45, 0x23] == 0x2345

/-! ### The fixture generator

The only source of the directed tests' values. At each width it gives a value with its top bit
clear and one with it set, one that carries past the width when the source is added and one
that borrows when it is subtracted; every one has a distinct non-zero byte in every position, so
a lost, repeated or misplaced byte shows, and a sign extension shows on the set value. -/

/-- One width's values. -/
structure Fixtures where
  /-- The top bit clear. -/
  clear : Nat
  /-- The top bit set. -/
  set : Nat
  /-- Carries past the width when the source is added. -/
  carry : Nat
  /-- Borrows when the source is subtracted. -/
  borrow : Nat

/-- The generator. -/
def fx : Width → Fixtures
  | .b1 => ⟨ofBytes [0x5A], ofBytes [0xA5], ofBytes [0xE1], ofBytes [0x12]⟩
  | .b2 => ⟨ofBytes [0x11, 0x6C], ofBytes [0x11, 0xA2], ofBytes [0x2D, 0x1F],
      ofBytes [0x1A, 0x2B]⟩
  | .b4 => ⟨ofBytes [0x11, 0x22, 0x33, 0x4D], ofBytes [0x21, 0x43, 0x65, 0x87],
      ofBytes [0x6E, 0x5D, 0x4C, 0x3B], ofBytes [0x4D, 0x3C, 0x2B, 0x1A]⟩
  | .b8 => ⟨ofBytes [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x1E],
      ofBytes [0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xE9],
      ofBytes [0x93, 0x82, 0x71, 0x6F, 0x5E, 0x4D, 0x3C, 0x2B],
      ofBytes [0x82, 0x71, 0x6F, 0x5E, 0x4D, 0x3C, 0x2B, 0x1A]⟩

/-- The source (the exchange's and every fetch-op's): garbage above every width. -/
def srcVal : Nat := ofBytes [0x34, 0xF0, 0xFE, 0xCA, 0xEF, 0xBE, 0xAD, 0xDE]

/-- The compare-exchange's desired value: garbage above every width. -/
def desVal : Nat := ofBytes [0x88, 0x97, 0xA6, 0xB5, 0xC4, 0xD3, 0xE2, 0xF1]

/-- The object values with the top bit clear and set: the compare-exchange's equal values, and
the ones the mismatches are built from. -/
def objVals (w : Width) : List Nat := [(fx w).clear, (fx w).set]

/-- The exchange's and the fetch-ops' old values: both top-bit states, a carry and a borrow. -/
def olds (w : Width) : List Nat := objVals w ++ [(fx w).carry, (fx w).borrow]

/-- `v` with byte `i` (at the width) replaced by a byte it does not contain. -/
def changeByte (w : Width) (v i : Nat) : Nat :=
  let bs := bytesW w v
  let b := ([0xC3, 0x3C, 0x96, 0x69] : List UInt8).find? (!bs.contains ·) |>.getD 0xC3
  ofBytes (bs.set i b)

/-- The one-byte mismatches: each object value against itself with exactly one byte changed, at
every byte position of the width, both ways round. -/
def oneByteMismatches (w : Width) : List (Nat × Nat) :=
  (objVals w).flatMap fun v => (List.range w.bytes).flatMap fun i =>
    [(v, changeByte w v i), (changeByte w v i, v)]

/-- At 8 bytes, the set value's low four bytes under the clear value's high four: it agrees
with the set value in its low 32 bits and differs above them. -/
def lowHalfTwin : Nat :=
  ofBytes ((bytesW .b8 (fx .b8).set).take 4 ++ (bytesW .b8 (fx .b8).clear).drop 4)

/-- **The mismatches**: the one-byte ones, and at 8 bytes the set value against `lowHalfTwin`,
both ways round. A compare narrower than the width, or one that skips a byte, takes one of them
for a match. -/
def casMismatches (w : Width) : List (Nat × Nat) :=
  oneByteMismatches w ++
    (if w == .b8 then [((fx .b8).set, lowHalfTwin), (lowHalfTwin, (fx .b8).set)] else [])

/-- Every value the directed tests use, at a width. -/
def allVals (w : Width) : List Nat :=
  olds w ++ [srcVal, desVal] ++ (casMismatches w).flatMap fun (x, y) => [x, y]

/-- The value's bytes at the width are non-zero and pairwise distinct. -/
def distinctBytes (w : Width) (v : Nat) : Bool :=
  let bs := bytesW w v
  bs.all (· != 0) && bs.eraseDups.length == bs.length

/-- The value's top bit at the width. -/
def topBit (w : Width) (v : Nat) : Bool := v % modW w ≥ modW w / 2

/-- The byte positions where two values differ at the width. -/
def diffBytes (w : Width) (x y : Nat) : List Nat :=
  ((List.range w.bytes).zip ((bytesW w x).zip (bytesW w y))).filterMap fun (i, b, c) =>
    if b != c then some i else none

-- Every value has a distinct non-zero byte in every position of every width.
#guard Width.all.all fun w => (allVals w).all (distinctBytes w)
-- Both top-bit states appear among the object values and among the mismatches' values.
#guard Width.all.all fun w =>
  !topBit w (fx w).clear && topBit w (fx w).set &&
    (casMismatches w).any (fun (x, _) => topBit w x) &&
    (casMismatches w).any (fun (x, _) => !topBit w x)
-- The adds carry and the subtractions borrow past every width.
#guard Width.all.all fun w =>
  (fx w).carry % modW w + srcVal % modW w ≥ modW w && (fx w).borrow % modW w < srcVal % modW w
-- Each one-byte mismatch differs in exactly one byte, and every position of the width is
-- covered for both object values.
#guard Width.all.all fun w =>
  (oneByteMismatches w).all (fun (x, y) => (diffBytes w x y).length == 1) &&
    (objVals w).all fun v => (List.range w.bytes).all fun i =>
      (oneByteMismatches w).any fun (x, y) => (x == v || y == v) && diffBytes w x y == [i]
-- At 8 bytes a mismatch agrees in its low 32 bits, and differs above them.
#guard (casMismatches .b8).any fun (x, y) =>
  x % 2 ^ 32 == y % 2 ^ 32 && x % modW .b8 != y % modW .b8
#guard (casMismatches .b8).length == 34 && (casMismatches .b1).length == 4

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
  needsOutcome (run c (xchgSeed w (fx w).set) []) &&
    needsOutcome (run c (xchgSeed w (fx w).set) [false])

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
    needsOutcome (run c (rmwSeed w (fx w).set) []) &&
      needsOutcome (run c (rmwSeed w (fx w).set) [false])

/-! ### The strong compare-exchange -/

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

-- Equal values: one pass, and two failures then a pass, under both constant choices.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  (objVals w).all fun v =>
    let c := code p (A64AtomicTests.cas w false so fo)
    let s := casSeed w v v
    exitsWith (run c s [true]) (casExit w v v) &&
      [(0 : UInt64), ones].all fun k =>
        exitsWith (run c s [false, false, true] (choose := fun _ => k)) (casExit w v v)

-- Equal values need a passing outcome.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  (objVals w).all fun v =>
    let c := code p (A64AtomicTests.cas w false so fo)
    let s := casSeed w v v
    needsOutcome (run c s []) && needsOutcome (run c s [false])

-- Every mismatch: no store-exclusive, so no outcome is consumed; the object keeps `cur`, the
-- slot gets `cur`, `res` is 0 and `obs` holds `cur`.
#guard basePaths.all fun p => Width.all.all fun w => A64AtomicTests.casPairs.all fun (so, fo) =>
  (casMismatches w).all fun (cur, exp) =>
    let c := code p (A64AtomicTests.cas w false so fo)
    exitsWith (run c (casSeed w cur exp) []) (casExit w cur exp)

/-! ### Mutations

Each mutation sign-extends the register the narrow load-exclusive writes (`res`, or the
compare-exchange's `obs`), where the real code zero-extends it, and the checks above reject it.
The exclusive load itself stays, so the reservation and every other step are unchanged: on the
top-bit-clear value the mutated code agrees with the real code, and the set value is what
catches it. -/

/-- Follow each load-exclusive (either order) of `d`, at the width, from `a`, by `extra`. -/
def afterLoad (w : Width) (d a : XReg) (extra : Directive) (c : Kraken.AArch64.Program) :
    Kraken.AArch64.Program :=
  c.flatMap fun x => if x == ldxW w false d a || x == ldxW w true d a then [x, extra] else [x]

/-- `d` reloaded from `[a]` by the sign-extending plain load (`ldrsb`, `ldrsh`, `ldrsw`) in
place of the load-exclusive's zero-extended value. -/
def ldrsAfter (w : Width) (d a : XReg) (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  match w with
  | .b1 => afterLoad w d a (Emit.ins (.LDRSB (reg .W64 d) (at0 a))) c
  | .b2 => afterLoad w d a (Emit.ins (.LDRSH (reg .W64 d) (at0 a))) c
  | .b4 => afterLoad w d a (Emit.ins (.LDRSW (reg .W64 d) (.addr (at0 a)))) c
  | .b8 => c

/-- `d` sign-extended in place after the load-exclusive (`sxtb`, `sxth`, `sxtw`: `sbfm`). -/
def sxtAfter (w : Width) (d a : XReg) (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  if w == .b8 then c
  else afterLoad w d a (Emit.ins (.SBFM (reg .W64 d) (reg .W64 d) 0 (8 * w.bytes - 1))) c

/-- The mutations, by name. -/
def signMutants : List (Width → XReg → XReg → Kraken.AArch64.Program → Kraken.AArch64.Program) :=
  [ldrsAfter, sxtAfter]

/-- The narrow widths, where a sign extension can differ. -/
def narrow : List Width := [.b1, .b2, .b4]

-- Each mutation changes every narrow exclusive loop (it is not the identity).
#guard signMutants.all fun m => basePaths.all fun p => narrow.all fun w =>
  let x := code p (A64AtomicTests.exchange w .seqCst)
  let f := code p (A64AtomicTests.fetchOp w .add .seqCst)
  let c := code p (A64AtomicTests.cas w false .seqCst .seqCst)
  m w .X0 .X20 x != x && m w .X0 .X20 f != f && m w .X10 .X20 c != c

-- The exchange: `res` is wrong on the set value, and right on the clear one.
#guard signMutants.all fun m => basePaths.all fun p => narrow.all fun w =>
  let c := m w .X0 .X20 (code p (A64AtomicTests.exchange w .seqCst))
  !exitsWith (run c (xchgSeed w (fx w).set) [true]) (xchgExit w (fx w).set) &&
    exitsWith (run c (xchgSeed w (fx w).clear) [true]) (xchgExit w (fx w).clear)

-- Every fetch-op: likewise.
#guard signMutants.all fun m => RmwOp.all.all fun op => basePaths.all fun p => narrow.all fun w =>
  let c := m w .X0 .X20 (code p (A64AtomicTests.fetchOp w op .seqCst))
  !exitsWith (run c (rmwSeed w (fx w).set) [true]) (rmwExit w op (fx w).set) &&
    exitsWith (run c (rmwSeed w (fx w).clear) [true]) (rmwExit w op (fx w).clear)

-- The compare-exchange: `obs` (and, below 4 bytes, the compare) is wrong on equal set values,
-- and on a mismatch whose `cur` is set; both are right on the clear value.
#guard signMutants.all fun m => basePaths.all fun p => narrow.all fun w =>
  let c := m w .X10 .X20 (code p (A64AtomicTests.cas w false .seqCst .seqCst))
  let s := (fx w).set
  let k := (fx w).clear
  !exitsWith (run c (casSeed w s s) [true]) (casExit w s s) &&
    !(casMismatches w).all (fun (cur, exp) =>
      exitsWith (run c (casSeed w cur exp) []) (casExit w cur exp)) &&
    exitsWith (run c (casSeed w k k) [true]) (casExit w k k)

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
