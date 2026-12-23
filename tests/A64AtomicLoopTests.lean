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
  width shows. Every run is under two register-and-label assignments with nothing in common
  (`rolesAll`), at two aligned object addresses; the compare-exchange's expected slot, whose
  alignment the contract leaves open, is at aligned and misaligned positions (odd, and by the
  width less one), before and after the object, near and far, and in a different upper half
  (`casLayouts`); a fetch-op also keeps the seeded flags, all clear or all set. Failing
  store-exclusives are run under both constant choices, so both branches of their access check
  run;
* **mutations**: sign-extending the narrow load-exclusive's register (`ldrsb`/`ldrsh`/`ldrsw`
  reloads, or `sxtb`/`sxth`/`sxtw`) is rejected on the set values and agrees on the clear ones;
  a load-exclusive for the expected-slot load passes on an aligned slot and is rejected on a
  misaligned one;
* **the contracts are inhabited**: for one accepted block of each contract, a concrete state at
  a concrete layout meets the whole precondition, and the contract's safety and liveness apply
  there; for the compare-exchange, with equal and with unequal values, at a misaligned slot, and
  at the slot-span boundary (accepted with the slot's last byte at `2 ^ 56 - 1`, refused one
  byte higher);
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

/-- The set value with its top bit cleared: it differs from the set value in that bit alone. -/
def signTwin (w : Width) : Nat := (fx w).set ^^^ modW w / 2

/-- **The mismatches**: the one-byte ones; the set value against `signTwin`, both ways round;
and at 8 bytes the set value against `lowHalfTwin`, both ways round. A compare narrower than the
width, one that skips a byte, or one that drops the sign bit takes one of them for a match. -/
def casMismatches (w : Width) : List (Nat × Nat) :=
  oneByteMismatches w ++ [((fx w).set, signTwin w), (signTwin w, (fx w).set)] ++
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
-- At every width a mismatch differs in the top bit alone.
#guard Width.all.all fun w => (casMismatches w).any fun (x, y) =>
  (x % modW w) ^^^ (y % modW w) == modW w / 2
#guard (casMismatches .b8).length == 36 && (casMismatches .b1).length == 6

/-- `r`, the full register, holds `v` zero-extended. -/
def resIs (s : MachineData) (r : XReg) (v : Nat) : Bool := s.regs.getXReg r == UInt64.ofNat v

/-! ### Registers and addresses

The contracts leave the register assignment open (beyond distinctness) and, for the
compare-exchange, the expected slot's address and alignment: so every run is under two
assignments with no register or label in common, at two object addresses, and the compare-exchange's
slot sits at aligned and misaligned positions, before and after the object, near and far. -/

/-- An assignment: one register per register field of the requests, and their labels. -/
structure Roles where
  a : XReg
  e : XReg
  src : XReg
  exp : XReg
  obs : XReg
  st : XReg
  res : XReg
  tmp : XReg
  /-- The loop head, the mismatch and the end. -/
  lr : Kraken.Label
  lf : Kraken.Label
  ld : Kraken.Label

/-- The assignments: `A64AtomicTests`'s, and one with no register or label in common with it. -/
def roles1 : Roles := ⟨.X20, .X21, .X2, .X12, .X10, .X5, .X0, .X8, A64AtomicTests.lr,
  A64AtomicTests.lf, A64AtomicTests.ld⟩
def roles2 : Roles := ⟨.X19, .X22, .X3, .X13, .X11, .X6, .X1, .X9, ".Lb_head", ".Lb_miss",
  ".Lb_end"⟩
def rolesAll : List Roles := [roles1, roles2]

def Roles.regs (r : Roles) : List XReg := [r.a, r.e, r.src, r.exp, r.obs, r.st, r.res, r.tmp]

#guard rolesAll.all fun r => r.regs.Nodup
#guard roles1.regs.all fun x => !roles2.regs.contains x
#guard rolesAll.all fun r => [r.lr, r.lf, r.ld].Nodup
#guard [roles1.lr, roles1.lf, roles1.ld].all fun l => ![roles2.lr, roles2.lf, roles2.ld].contains l

/-- The requests, under an assignment. -/
def exchangeR (r : Roles) (w : Width) (o : Order) : InlineSpec :=
  .exchange w o r.a r.src r.res r.st r.lr
def fetchOpR (r : Roles) (w : Width) (op : RmwOp) (o : Order) : InlineSpec :=
  .fetchOp w op o r.a r.src r.res r.tmp r.st r.lr
def casR (r : Roles) (w : Width) (so fo : Order) : InlineSpec :=
  .compareExchange w false so fo r.a r.e r.src r.exp r.obs r.st r.res r.lr r.lf r.ld

#guard Width.all.all fun w => Order.all.all fun o =>
  exchangeR roles1 w o == A64AtomicTests.exchange w o &&
    RmwOp.all.all (fun op => fetchOpR roles1 w op o == A64AtomicTests.fetchOp w op o) &&
    A64AtomicTests.casPairs.all fun (so, fo) =>
      casR roles1 w so fo == A64AtomicTests.cas w false so fo

/-- The object addresses: aligned at every width, as the contracts require; one page-aligned,
one only 8-aligned, and one above 4 GiB (so an address truncated to 32 bits shows), all well
below the tag byte. -/
def objAddrs : List Nat := [0x1000, 0x2FF8, 0x12_3456_7000]

/-- The expected slot's offsets from the object, at a width: right after it (aligned), after it
misaligned by one and by the width less one, before it misaligned, and far after it at both
misalignments. -/
def slotOffs (w : Width) : List Int :=
  let n : Int := w.bytes
  [n, n + 1, 2 * n - 1, -(n + 1), 0x101, 0x100 + n - 1].eraseDups

/-- Layouts whose object and slot differ in their upper 32 bits, one each way round, with the
slot misaligned (odd). -/
def crossLayouts : List (Nat × Nat) := [(0x1000, 0x1_0000_2003), (0x12_3456_7000, 0x2003)]

/-- The compare-exchange's layouts: every object address with every slot offset, and the
`crossLayouts`. -/
def casLayouts (w : Width) : List (Nat × Nat) :=
  (objAddrs.flatMap fun (A : Nat) => (slotOffs w).map fun o => (A, ((A : Int) + o).toNat)) ++
    crossLayouts

-- Every object is aligned at every width; the slot never overlaps it.
#guard Width.all.all fun w => (casLayouts w).all fun (A, E) =>
  A % w.bytes == 0 && (E + w.bytes ≤ A || A + w.bytes ≤ E)
-- At every width the slot is aligned at some layout, and misaligned by one and by the width less
-- one at others, before and after the object.
#guard Width.all.all fun w => objAddrs.all fun A =>
  [0, 1 % w.bytes, w.bytes - 1].all fun k =>
    (casLayouts w).any (fun (A', E) => A' == A && E % w.bytes == k && E > A) &&
      (casLayouts w).any fun (A', E) => A' == A && E < A && E % w.bytes == w.bytes - 1
-- Some layout is above 4 GiB, and every slot's span is untagged (`SlotUntagged`).
#guard Width.all.all fun w => (casLayouts w).any (fun (A, E) => A ≥ 2 ^ 32 && E ≥ 2 ^ 32) &&
  (casLayouts w).all fun (_, E) => decide (SlotUntagged (BitVec.ofNat 64 E) w.bytes) && E < 2 ^ 64
-- Some layouts have the object and the slot in different upper halves, each way round.
#guard Width.all.all fun w =>
  (casLayouts w).any (fun (A, E) => A / 2 ^ 32 < E / 2 ^ 32) &&
    (casLayouts w).any fun (A, E) => E / 2 ^ 32 < A / 2 ^ 32
#guard (casLayouts .b8).length == 20 && (casLayouts .b2).length == 14

/-! ### The exchange -/

/-- The exchange's seed: `a = A`, `src` the source, `res` and `st` ones. -/
def xchgSeed (r : Roles) (w : Width) (A v : Nat) : MachineData :=
  seed [(r.a, UInt64.ofNat A), (r.src, UInt64.ofNat srcVal), (r.res, ones), (r.st, ones)]
    (withCanaries [(BitVec.ofNat 64 A, bytesW w v)])

/-- The exchange's exit: the cell holds the source's low bytes, `res` the old value. -/
def xchgExit (r : Roles) (w : Width) (A v : Nat) (s : MachineData) : Bool :=
  readCell s (BitVec.ofNat 64 A) w.bytes == some (bytesW w srcVal) && resIs s r.res v &&
    canariesIntact [(BitVec.ofNat 64 A, bytesW w v)] s

-- Every exchange on a baseline path is accepted and is the exclusive loop.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w => Order.all.all fun o =>
  A64AtomicTests.accepted p (exchangeR r w o) &&
    code p (exchangeR r w o) == swapLoop w o r.a r.src r.res r.st r.lr

-- One pass, and two failures then a pass, under both constant choices: the contract's exit.
#guard basePaths.all fun p => rolesAll.all fun r => objAddrs.all fun A => Width.all.all fun w =>
  Order.all.all fun o => (olds w).all fun v =>
    let c := code p (exchangeR r w o)
    exitsWith (run c (xchgSeed r w A v) [true]) (xchgExit r w A v) &&
      [(0 : UInt64), ones].all fun k =>
        exitsWith (run c (xchgSeed r w A v) [false, false, true] (choose := fun _ => k))
          (xchgExit r w A v)

-- Without a passing outcome the loop cannot end.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w => Order.all.all fun o =>
  let c := code p (exchangeR r w o)
  let s := xchgSeed r w 0x1000 (fx w).set
  needsOutcome (run c s []) && needsOutcome (run c s [false])

/-! ### The fetch-ops -/

/-- The incoming flags: all clear, and all set (the carry among them). -/
def flagsClear : StatusFlags := ⟨false, false, false, false⟩
def flagsSet : StatusFlags := ⟨true, true, true, true⟩
def flagStates : List StatusFlags := [flagsClear, flagsSet]

/-- The fetch-op's seed: as the exchange's, with `tmp` ones too, and the incoming flags `f`. -/
def rmwSeed (r : Roles) (w : Width) (A v : Nat) (f : StatusFlags := flagsClear) :
    MachineData :=
  { seed [(r.a, UInt64.ofNat A), (r.src, UInt64.ofNat srcVal), (r.res, ones), (r.tmp, ones),
      (r.st, ones)] (withCanaries [(BitVec.ofNat 64 A, bytesW w v)]) with status := f }

/-- The fetch-op's result: the cell holds `op v src`, `res` the old value. -/
def rmwResult (r : Roles) (w : Width) (op : RmwOp) (A v : Nat) (s : MachineData) : Bool :=
  readCell s (BitVec.ofNat 64 A) w.bytes == some (bytesW w (opNat w op v srcVal)) &&
    resIs s r.res v && canariesIntact [(BitVec.ofNat 64 A, bytesW w v)] s

/-- The fetch-op's exit: its result, with the seeded flags `f` kept (the contract's clobbers do
not include NZCV). -/
def rmwExit (r : Roles) (w : Width) (op : RmwOp) (A v : Nat) (f : StatusFlags)
    (s : MachineData) : Bool :=
  rmwResult r w op A v s && s.status == f

/-- The paths the loop contract covers for `op`: the baseline, and every path for NAND. -/
def loopPaths (op : RmwOp) : List Path := if op == .nand then Path.all else basePaths

-- On those paths, the fetch-op is accepted and is the exclusive loop; NAND on every path.
#guard RmwOp.all.all fun op => (loopPaths op).all fun p => rolesAll.all fun r =>
  Width.all.all fun w => Order.all.all fun o =>
    A64AtomicTests.accepted p (fetchOpR r w op o) &&
      code p (fetchOpR r w op o) == rmwLoop w op o r.a r.src r.res r.tmp r.st r.lr
#guard (loopPaths .nand).length == 4 && lsePaths.all fun p => p ∈ loopPaths .nand

-- Under both incoming flag states (so a carry-in shows).
#guard RmwOp.all.all fun op => (loopPaths op).all fun p => rolesAll.all fun r =>
  objAddrs.all fun A => Width.all.all fun w => Order.all.all fun o => (olds w).all fun v =>
    flagStates.all fun f =>
      let c := code p (fetchOpR r w op o)
      exitsWith (run c (rmwSeed r w A v f) [true]) (rmwExit r w op A v f) &&
        [(0 : UInt64), ones].all fun k =>
          exitsWith (run c (rmwSeed r w A v f) [false, false, true] (choose := fun _ => k))
            (rmwExit r w op A v f)

#guard RmwOp.all.all fun op => (loopPaths op).all fun p => rolesAll.all fun r =>
  Width.all.all fun w => Order.all.all fun o =>
    let c := code p (fetchOpR r w op o)
    let s := rmwSeed r w 0x1000 (fx w).set
    needsOutcome (run c s []) && needsOutcome (run c s [false])

/-! ### The strong compare-exchange -/

/-- The compare-exchange's cells: the object at `A` holds `cur`, the slot at `E` `exp`. -/
def casSlots (w : Width) (A E cur exp : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 A, bytesW w cur), (BitVec.ofNat 64 E, bytesW w exp)]

/-- The compare-exchange's seed: `a = A`, `e = E`, `src` the desired value; `exp`, `obs`, `st`
and `res` ones. -/
def casSeed (r : Roles) (w : Width) (A E cur exp : Nat) : MachineData :=
  seed [(r.a, UInt64.ofNat A), (r.e, UInt64.ofNat E), (r.src, UInt64.ofNat desVal),
    (r.exp, ones), (r.obs, ones), (r.st, ones), (r.res, ones)]
    (withCanaries (casSlots w A E cur exp))

/-- The compare-exchange's exit (`CasResult`): on equal values the object holds `des` and the
slot `exp`, with `res = 1`; otherwise the object holds `cur` and so does the slot, with
`res = 0`; `obs` holds `cur`. -/
def casExit (r : Roles) (w : Width) (A E cur exp : Nat) (s : MachineData) : Bool :=
  let eq := cur % modW w == exp % modW w
  readCell s (BitVec.ofNat 64 A) w.bytes == some (bytesW w (if eq then desVal else cur)) &&
    readCell s (BitVec.ofNat 64 E) w.bytes == some (bytesW w (if eq then exp else cur)) &&
    resIs s r.res (if eq then 1 else 0) && resIs s r.obs (cur % modW w) &&
    canariesIntact (casSlots w A E cur exp) s

-- Every strong compare-exchange on a baseline path is accepted and is the exclusive loop.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  A64AtomicTests.casPairs.all fun (so, fo) =>
    A64AtomicTests.accepted p (casR r w so fo) &&
      code p (casR r w so fo) ==
        casLoop w false so r.a r.e r.src r.exp r.obs r.st r.res r.lr r.lf r.ld

/-- The compare-exchange's directed checks on code `c` at a width, assignment and layout: equal
values pass once, and after two failures under both constant choices, and need a passing
outcome; every mismatch of `ms` (by default all of them) consumes no outcome and gives the
mismatch's exit. -/
def casChecks (c : Kraken.AArch64.Program) (r : Roles) (w : Width) (A E : Nat)
    (ms : List (Nat × Nat) := casMismatches w) : Bool :=
  (objVals w).all (fun v =>
    let s := casSeed r w A E v v
    exitsWith (run c s [true]) (casExit r w A E v v) &&
      ([(0 : UInt64), ones].all fun k =>
        exitsWith (run c s [false, false, true] (choose := fun _ => k)) (casExit r w A E v v)) &&
      needsOutcome (run c s []) && needsOutcome (run c s [false])) &&
  ms.all fun (cur, exp) =>
    exitsWith (run c (casSeed r w A E cur exp) []) (casExit r w A E cur exp)

-- Every order pair, under both assignments, at every layout: aligned and misaligned slots.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  A64AtomicTests.casPairs.all fun (so, fo) => (casLayouts w).all fun (A, E) =>
    casChecks (code p (casR r w so fo)) r w A E

/-! ### Mutations

Each mutation changes the real code, and the checks above reject it. -/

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

/-- The sign-extending mutations of the narrow load-exclusive's register. -/
def signMutants : List (Width → XReg → XReg → Kraken.AArch64.Program → Kraken.AArch64.Program) :=
  [ldrsAfter, sxtAfter]

/-- The narrow widths, where a sign extension can differ. -/
def narrow : List Width := [.b1, .b2, .b4]

-- Each sign mutation changes every narrow exclusive loop (it is not the identity).
#guard signMutants.all fun m => basePaths.all fun p => rolesAll.all fun r => narrow.all fun w =>
  let x := code p (exchangeR r w .seqCst)
  let f := code p (fetchOpR r w .add .seqCst)
  let c := code p (casR r w .seqCst .seqCst)
  m w r.res r.a x != x && m w r.res r.a f != f && m w r.obs r.a c != c

-- The exchange: `res` is wrong on the set value, and right on the clear one. The exclusive load
-- stays, so the reservation and every other step are unchanged: the set value is what catches
-- the mutation.
#guard signMutants.all fun m => basePaths.all fun p => rolesAll.all fun r => narrow.all fun w =>
  let c := m w r.res r.a (code p (exchangeR r w .seqCst))
  !exitsWith (run c (xchgSeed r w 0x1000 (fx w).set) [true]) (xchgExit r w 0x1000 (fx w).set) &&
    exitsWith (run c (xchgSeed r w 0x1000 (fx w).clear) [true]) (xchgExit r w 0x1000 (fx w).clear)

-- Every fetch-op: likewise.
#guard signMutants.all fun m => RmwOp.all.all fun op => basePaths.all fun p =>
  rolesAll.all fun r => narrow.all fun w =>
    let c := m w r.res r.a (code p (fetchOpR r w op .seqCst))
    let set := (fx w).set
    let clr := (fx w).clear
    !exitsWith (run c (rmwSeed r w 0x1000 set) [true]) (rmwExit r w op 0x1000 set flagsClear) &&
      exitsWith (run c (rmwSeed r w 0x1000 clr) [true]) (rmwExit r w op 0x1000 clr flagsClear)

-- The compare-exchange: `obs` (and, below 4 bytes, the compare) is wrong on equal set values
-- and on some mismatch, and both are right on the clear value.
#guard signMutants.all fun m => basePaths.all fun p => rolesAll.all fun r => narrow.all fun w =>
  let c := m w r.obs r.a (code p (casR r w .seqCst .seqCst))
  let E := 0x1000 + w.bytes
  let set := (fx w).set
  let clr := (fx w).clear
  !exitsWith (run c (casSeed r w 0x1000 E set set) [true]) (casExit r w 0x1000 E set set) &&
    !(casMismatches w).all (fun (cur, exp) =>
      exitsWith (run c (casSeed r w 0x1000 E cur exp) []) (casExit r w 0x1000 E cur exp)) &&
    exitsWith (run c (casSeed r w 0x1000 E clr clr) [true]) (casExit r w 0x1000 E clr clr)

/-- The expected-slot load made a load-exclusive (`ldxr{b,h}`), which needs an aligned
address. -/
def slotLdx (w : Width) (exp e : XReg) (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  c.map fun x => if x == ldrW w exp e then ldxW w false exp e else x

-- It changes every compare-exchange loop.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  let c := code p (casR r w .seqCst .seqCst)
  slotLdx w r.exp r.e c != c

-- On an aligned slot it passes every check (so the aligned layouts alone would miss it); at
-- 2, 4 and 8 bytes a misaligned slot rejects it.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  let c := slotLdx w r.exp r.e (code p (casR r w .seqCst .seqCst))
  casChecks c r w 0x1000 (0x1000 + w.bytes)
#guard basePaths.all fun p => rolesAll.all fun r => [Width.b2, .b4, .b8].all fun w =>
  let c := slotLdx w r.exp r.e (code p (casR r w .seqCst .seqCst))
  (casLayouts w).any fun (A, E) => !casChecks c r w A E

/-- The expected-slot pointer copied through its `W` register (`mov we, we`) before the slot
load, zeroing its upper half. -/
def slotPtr32 (w : Width) (exp e : XReg) (c : Kraken.AArch64.Program) :
    Kraken.AArch64.Program :=
  c.flatMap fun x => if x == ldrW w exp e then [movR .W32 e e, x] else [x]

-- It changes every compare-exchange loop, passes every check at every layout below 4 GiB, and
-- is rejected above it.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  let real := code p (casR r w .seqCst .seqCst)
  let c := slotPtr32 w r.exp r.e real
  c != real &&
    ((casLayouts w).filter (·.2 < 2 ^ 32)).all (fun (A, E) => casChecks c r w A E) &&
    ((casLayouts w).filter (·.2 ≥ 2 ^ 32)).any fun (A, E) => !casChecks c r w A E

/-- The 4-byte compare made a 31-bit one: `eor tmp, obs, exp`, then `cmp wzr, tmp, lsl #1`
(`tmp` is free in the compare-exchange). -/
def cmp31 (r : Roles) (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  c.flatMap fun x =>
    if x == cmpW .b4 r.obs r.exp then
      [Emit.ins (.EOR_s (reg .W32 r.tmp) (reg .W32 r.obs) (sh (w := .W32) r.exp)),
        Emit.ins (.SUBS_s (zr .W32) (zr .W32) ⟨reg .W32 r.tmp, 1, .LSL⟩)]
    else [x]

-- It changes the 4-byte loop, passes every check but the sign-bit mismatches, and is rejected by
-- those.
#guard basePaths.all fun p => rolesAll.all fun r =>
  let real := code p (casR r .b4 .seqCst .seqCst)
  let c := cmp31 r real
  let noSign := (casMismatches .b4).filter fun (x, y) => x ^^^ y != modW .b4 / 2
  c != real && noSign.length + 2 == (casMismatches .b4).length &&
    (casLayouts .b4).all (fun (A, E) => casChecks c r .b4 A E noSign) &&
    (casLayouts .b4).all fun (A, E) => !casChecks c r .b4 A E

/-- The fetch-add's `add` made an `adc`, which adds the incoming carry. -/
def adcAdd (w : Width) (r : Roles) (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  c.map fun x =>
    if x == Emit.ins (.ADD_s (reg w.reg r.tmp) (reg w.reg r.res) (sh r.src)) then
      Emit.ins (.ADC (reg w.reg r.tmp) (reg w.reg r.res) (reg w.reg r.src))
    else x

-- It changes every fetch-add loop, passes with the carry clear, and is rejected with it set.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  let real := code p (fetchOpR r w .add .seqCst)
  let c := adcAdd w r real
  c != real && (olds w).all (fun v =>
    exitsWith (run c (rmwSeed r w 0x1000 v flagsClear) [true])
      (rmwExit r w .add 0x1000 v flagsClear)) &&
    (olds w).all fun v =>
      !exitsWith (run c (rmwSeed r w 0x1000 v flagsSet) [true]) (rmwResult r w .add 0x1000 v)

/-- The slot address's upper half taken from the object address before the slot load:
`mov we, we`, `lsr tmp, a, #32`, `orr e, e, tmp, lsl #32` (`tmp` is free in the
compare-exchange). -/
def slotHiFromObj (w : Width) (r : Roles) (c : Kraken.AArch64.Program) :
    Kraken.AArch64.Program :=
  c.flatMap fun x =>
    if x == ldrW w r.exp r.e then
      [movR .W32 r.e r.e, Emit.ins (.ORR_s (reg .W64 r.tmp) (zr .W64) ⟨reg .W64 r.a, 32, .LSR⟩),
        Emit.ins (.ORR_s (reg .W64 r.e) (reg .W64 r.e) ⟨reg .W64 r.tmp, 32, .LSL⟩), x]
    else [x]

-- It changes every compare-exchange loop, passes every layout whose object and slot share their
-- upper half, and is rejected by some layout where they differ.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  let real := code p (casR r w .seqCst .seqCst)
  let c := slotHiFromObj w r real
  let same := (casLayouts w).filter fun (A, E) => A / 2 ^ 32 == E / 2 ^ 32
  c != real && same.length + 2 == (casLayouts w).length &&
    same.all (fun (A, E) => casChecks c r w A E) &&
    (casLayouts w).any fun (A, E) => !casChecks c r w A E

/-- The fetch-add's `add` made an `adds`, which sets NZCV. -/
def addsAdd (w : Width) (r : Roles) (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  c.map fun x =>
    if x == Emit.ins (.ADD_s (reg w.reg r.tmp) (reg w.reg r.res) (sh r.src)) then
      Emit.ins (.ADDS_s (reg w.reg r.tmp) (reg w.reg r.res) (sh r.src))
    else x

-- It changes every fetch-add loop and leaves the result right, under either incoming flags; only
-- the exit's flag check rejects it, with the flags seeded set.
#guard basePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
  let real := code p (fetchOpR r w .add .seqCst)
  let c := addsAdd w r real
  c != real && (olds w).all (fun v => flagStates.all fun f =>
    exitsWith (run c (rmwSeed r w 0x1000 v f) [true]) (rmwResult r w .add 0x1000 v)) &&
    (olds w).all fun v =>
      !exitsWith (run c (rmwSeed r w 0x1000 v flagsSet) [true])
        (rmwExit r w .add 0x1000 v flagsSet)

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

def xP [PACFunction] : Progressing machine (CellG .W32) :=
  exchangeP {} rfl .b4 .seqCst .X20 .X2 .X0 .X5 A64AtomicTests.lr xValid

theorem x_pre [PACFunction] : xP.pre xLayout ⟨7#32, Std.ExtHashMap.emp⟩ xSeed := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro i _; simp [xSeed, cellMem]
  · rw [Std.ExtHashMap.sep_emp]; rfl

/-- Safety from the seed: every prefix keeps the frame, and an end has `9` in the cell and `7`
in `res`. -/
theorem x_safe [PACFunction] (R : SymbolResolver) :
    Safe machine R (xP.exe xLayout) (xP.stop xLayout ⟨7#32, Std.ExtHashMap.emp⟩)
      (xP.inv xLayout ⟨7#32, Std.ExtHashMap.emp⟩ xSeed)
      (fun t => ExchangePost .b4 ⟨7#32, Std.ExtHashMap.emp⟩ .X20 .X2 .X0 xSeed t.data ∧
        machine.Agree xP.clobbers xSeed t.data) ⟨xSeed, addrIn xP.prog xLayout 0⟩ :=
  xP.safe (R := R) trivial xLayout _ x_pre

theorem x_live [PACFunction] (R : SymbolResolver) :
    Live machine R (xP.exe xLayout) (xP.stop xLayout ⟨7#32, Std.ExtHashMap.emp⟩)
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

def nP [PACFunction] : Progressing machine (CellG .W16) :=
  fetchOpP nPath .b2 .nand (.inr rfl) .acqRel .X20 .X2 .X0 .X8 .X5 A64AtomicTests.lr nValid

theorem n_pre [PACFunction] : nP.pre nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩ nSeed := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro i _; simp [nSeed, cellMem]
  · rw [Std.ExtHashMap.sep_emp]; rfl

theorem n_safe [PACFunction] (R : SymbolResolver) :
    Safe machine R (nP.exe nLayout) (nP.stop nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩)
      (nP.inv nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩ nSeed)
      (fun t => FetchOpPost .b2 .nand ⟨0x1234#16, Std.ExtHashMap.emp⟩ .X20 .X2 .X0 nSeed t.data ∧
        machine.Agree nP.clobbers nSeed t.data) ⟨nSeed, addrIn nP.prog nLayout 0⟩ :=
  nP.safe (R := R) trivial nLayout _ n_pre

theorem n_live [PACFunction] (R : SymbolResolver) :
    Live machine R (nP.exe nLayout) (nP.stop nLayout ⟨0x1234#16, Std.ExtHashMap.emp⟩)
      ⟨nSeed, addrIn nP.prog nLayout 0⟩ :=
  nP.live (R := R) trivial nLayout _ n_pre

/-! ### The strong compare-exchange, equal and unequal, at a misaligned slot

The contract requires the object to be aligned, not the expected slot: the slot here is at an
odd address, misaligned by the width less one. -/

def cReq : InlineSpec := A64AtomicTests.cas .b4 false .seqCst .acquire
def cProg : Kraken.AArch64.Program := cReq.prog {}

@[instance_reducible]
def cLayout : Kraken.WellFormedLayout cProg where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

theorem cValid : cReq.Valid {} := by decide +kernel

/-- The slot's address: odd, and misaligned by three at 4 bytes. -/
def cE : BitVec 64 := 0x2007#64

#guard cE.toNat % 2 == 1 && cE.toNat % 4 == 3

/-- `x20 = 0x2000` holding `cur`, `x21 = E` holding `exp`, `x2` the desired value. -/
def cSeedAt (E : BitVec 64) (cur exp : BitVec 32) : MachineData :=
  { regs := ((({} : Reg64s).setXReg .X20 0x2000#64).setXReg .X21 E).setXReg .X2
      (BitVec.ofNat 64 desVal)
    dmem := (cellMem .b4 0x2000 cur).union (cellMem .b4 E exp) }

/-- The seed with the slot at `cE`. -/
def cSeed (cur exp : BitVec 32) : MachineData := cSeedAt cE cur exp

def cP [PACFunction] : Progressing machine (CasG .W32) :=
  compareExchangeP {} rfl .b4 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5 .X0 A64AtomicTests.lr
    A64AtomicTests.lf A64AtomicTests.ld cValid

/-- The cells are disjoint when the slot is above the object and does not wrap. -/
theorem c_cells_disjoint {E : BitVec 64} (h1 : 0x2004 ≤ E.toNat) (h2 : E.toNat + 4 ≤ 2 ^ 64)
    (cur exp : BitVec 32) : (cellMem .b4 0x2000 cur).inter (cellMem .b4 E exp) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 hk.1
  obtain ⟨j, hj, h⟩ := (mem_At_iff _ _ _).1 hk.2
  simp only [Int.toBytes_length, Width.bytes] at hi hj
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at this
  omega

/-- The precondition at a slot `E` above the object whose span is untagged. -/
theorem c_preAt [PACFunction] {E : BitVec 64} (h1 : 0x2004 ≤ E.toNat) (hE : SlotUntagged E 4)
    (cur exp : BitVec 32) : cP.pre cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩ (cSeedAt E cur exp) := by
  have ha : xval (cSeedAt E cur exp) .X20 = 0x2000#64 := rfl
  have he : xval (cSeedAt E cur exp) .X21 = E := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; decide
  · intro i _; simp [cSeedAt, cellMem]
  · rw [he]; exact hE
  · rw [Std.ExtHashMap.sep_emp, ha, he]
    exact ⟨_, _, rfl, c_cells_disjoint h1 (by unfold SlotUntagged at hE; omega) cur exp, rfl,
      rfl⟩

theorem c_pre [PACFunction] (cur exp : BitVec 32) :
    cP.pre cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩ (cSeed cur exp) :=
  c_preAt (by decide) (by decide) cur exp

/-- **The slot-span boundary**: the precondition holds with the slot's last byte at
`2 ^ 56 - 1`, and fails one byte higher, where the slot's start is still untagged but its span
is not. -/
theorem c_pre_top [PACFunction] (cur exp : BitVec 32) :
    cP.pre cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩
      (cSeedAt (BitVec.ofNat 64 (2 ^ 56 - 4)) cur exp) :=
  c_preAt (by decide) (by decide) cur exp

theorem c_pre_over [PACFunction] (cur exp : BitVec 32) :
    ¬ cP.pre cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩
      (cSeedAt (BitVec.ofNat 64 (2 ^ 56 - 3)) cur exp) := by
  intro h
  have hu : SlotUntagged (BitVec.ofNat 64 (2 ^ 56 - 3)) 4 := h.2.1
  exact absurd hu (by decide)

-- The start of that slot is untagged: only the span check rejects it.
#guard !tagged (BitVec.ofNat 64 (2 ^ 56 - 3)) && tagged (BitVec.ofNat 64 (2 ^ 56))

theorem c_safe [PACFunction] (R : SymbolResolver) (cur exp : BitVec 32) :
    Safe machine R (cP.exe cLayout) (cP.stop cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩)
      (cP.inv cLayout ⟨cur, exp, Std.ExtHashMap.emp⟩ (cSeed cur exp))
      (fun t => CasPost .b4 ⟨cur, exp, Std.ExtHashMap.emp⟩ .X20 .X21 .X2 .X10 .X0 (cSeed cur exp)
          t.data ∧ machine.Agree cP.clobbers (cSeed cur exp) t.data)
      ⟨cSeed cur exp, addrIn cP.prog cLayout 0⟩ :=
  cP.safe (R := R) trivial cLayout _ (c_pre cur exp)

/-- The generator's values: the set value. -/
def cSet : BitVec 32 := BitVec.ofNat 32 (fx .b4).set
/-- The generator's values: the clear value. -/
def cClear : BitVec 32 := BitVec.ofNat 32 (fx .b4).clear

/-- Equal values (both the set one) and unequal (the set one against the clear one). -/
theorem c_live_eq [PACFunction] (R : SymbolResolver) :
    Live machine R (cP.exe cLayout) (cP.stop cLayout ⟨cSet, cSet, Std.ExtHashMap.emp⟩)
      ⟨cSeed cSet cSet, addrIn cP.prog cLayout 0⟩ :=
  cP.live (R := R) trivial cLayout _ (c_pre _ _)

theorem c_live_ne [PACFunction] (R : SymbolResolver) :
    Live machine R (cP.exe cLayout) (cP.stop cLayout ⟨cSet, cClear, Std.ExtHashMap.emp⟩)
      ⟨cSeed cSet cClear, addrIn cP.prog cLayout 0⟩ :=
  cP.live (R := R) trivial cLayout _ (c_pre _ _)

/-! ## The ties

Each contract's fragment is the block `inlineBlock` returns. -/

def xBlock : InlineBlock := ⟨{}, xReq, xValid⟩
def nBlock : InlineBlock := ⟨nPath, nReq, nValid⟩
def cBlock : InlineBlock := ⟨{}, cReq, cValid⟩

theorem x_ok : inlineBlock {} xReq = .ok xBlock := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩
theorem n_ok : inlineBlock nPath nReq = .ok nBlock := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩
theorem c_ok : inlineBlock {} cReq = .ok cBlock := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩

section

variable [PACFunction]

theorem x_tie :
    ∃ h, (exchangeP {} rfl .b4 .seqCst .X20 .X2 .X0 .X5 A64AtomicTests.lr h).toFragment =
      xBlock.toFragment :=
  exchangeP_eq_ok rfl x_ok

theorem n_tie : ∃ h, (fetchOpP nPath .b2 .nand (.inr rfl) .acqRel .X20 .X2 .X0 .X8 .X5
    A64AtomicTests.lr h).toFragment = nBlock.toFragment :=
  fetchOpP_eq_ok (.inr rfl) n_ok

theorem c_tie : ∃ h, (compareExchangeP {} rfl .b4 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5
    .X0 A64AtomicTests.lr A64AtomicTests.lf A64AtomicTests.ld h).toFragment = cBlock.toFragment :=
  compareExchangeP_eq_ok rfl c_ok

end

end A64AtomicLoopTests
