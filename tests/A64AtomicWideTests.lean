/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Wide
import A64Directed
import A64AtomicTests

/-!
# The 16-byte atomic blocks' contracts (milestone 20, step 20.18)

Tests of `AArch64Asm.Atomic.Wide`, on the code `inlineBlock` accepts (not a retyped copy):

* **the code is the contracts'**: every 16-byte request on every path and order is the program
  its contract is about (`load16Loop`, ..., `cas16Casp`), which pins every opcode, so an access
  of the wrong size is caught here;
* **directed runs** of every row (`A64Directed.run`), on both baseline and both `lse` paths, at
  every order (pair) and fetch-op. Each ends with exactly the contract's postcondition: the
  object (and the expected slot) hold the predicted 16 bytes between intact canaries, and the
  result pairs hold the predicted halves, every written register seeded with ones. The old
  value's low half carries when the source is added and borrows when it is subtracted, and the
  halves differ, so a dropped carry or a swapped half shows. On the baseline paths, two failing
  store-exclusives then a pass run under both constant choices (both branches of the failing
  access check), and a run with too few outcomes needs one more (`needsOutcome`); on `lse`, no
  outcome is consumed and the run has the fuel of one pass through the program, so a `casp`
  retry fails. Every row runs at two addresses, one below 4 GiB and one above it (the slot at
  the top of the untagged address space). An old value and the source share set bits above bit
  31 of each half. The load, store, exchange and fetch-op rows start from two NZCV values in
  which each flag is clear in one and set in the other (so the incoming carry is both), and a
  row that does not set the flags must leave them as it found them. Every `lse` row also runs
  from a seeded reservation and must keep the monitor (the model's guarantee), and every
  completed baseline run must leave it open. The `lse` load runs with `dst` holding the object's
  value (the `casp` matches and writes it back) and another value, under both choices of the
  failed write-back. The compare-exchange runs equal, unequal in the low half only, in the high
  half only, in both, and only in bit 63 or bit 127, with the expected slot unaligned and
  disjoint from the object;
* **mutations**: a 32-bit fetch-and, a 32-bit `lse` guess, a compare blind to bit 63, an `adcs`
  for the low `adds`, an `ands` for the baseline fetch-and's low `and`, a `clrex` after the
  `lse` load, an `ldxp` after the baseline load, and the address registers cut to 32 bits each
  change the code and are rejected, and each passes without the fixture that catches it;
* **the contracts are inhabited**: for one accepted block of each value, a concrete state meets
  the whole precondition with the empty frame, and the contract applies there (`spec` for the
  `lse` values, `safe` and `live` at a concrete layout for the baseline ones); the
  compare-exchange with equal and unequal values. Both compare-exchange preconditions
  (`casP.pre`, `casV.pre`) accept a slot at `2 ^ 56 - 16` and reject a tagged slot and one at
  `2 ^ 56 - 15`, seeds otherwise valid;
* **the ties** (`*_eq_ok`) applied to blocks the constructor accepts.
-/

namespace A64AtomicWideTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Atomic VerifiedAsm VerifiedAsm.Atomic
open A64Directed (seed withCanaries canariesIntact readCell run exitsWith needsOutcome)
open A64AtomicTests (p0 p2 p6 p8 p14 lr ld casPairs)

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

/-- The 16-byte modulus, and a value's 16 bytes, little-endian. -/
def M : Nat := 2 ^ 128
def bytes16 (n : Nat) : List UInt8 := Int.toBytes 16 (n % M : Nat)

/-- A 128-bit value's halves. -/
def loN (n : Nat) : UInt64 := UInt64.ofNat (n % 2 ^ 64)
def hiN (n : Nat) : UInt64 := UInt64.ofNat (n % M / 2 ^ 64)

/-- The pair holds `n`: its low half `n`'s low 64 bits, its high half the next 64. -/
def pairIs (s : MachineData) (q : Pair) (n : Nat) : Bool :=
  s.regs.getXReg q.lo == loN n && s.regs.getXReg q.hi == hiN n

/-- Seeding a pair with `n`, or with ones. -/
def setPair (q : Pair) (n : Nat) : List (XReg × UInt64) := [(q.lo, loN n), (q.hi, hiN n)]
def onesPair (q : Pair) : List (XReg × UInt64) := [(q.lo, ones), (q.hi, ones)]

/-- The addresses: an object, 16-byte aligned, and the compare-exchange's expected slot,
unaligned and disjoint from the object and its canaries. One pair is below 4 GiB; the other is
above it, the slot at the top of the untagged address space (`SlotUntagged`), so a pointer cut
to 32 bits shows. -/
structure Addrs where
  obj : Nat
  slot : Nat
  deriving Inhabited

def addrs : List Addrs := [⟨0x1000, 0x1043⟩, ⟨0x7F_1234_5000, 2 ^ 56 - 0x19⟩]

#guard addrs.all fun L => L.obj % 16 == 0 && L.slot % 8 != 0 && L.obj + 16 + 8 < L.slot - 8 &&
  L.slot + 16 + 8 ≤ 2 ^ 56
#guard addrs.any fun L => L.obj ≥ 2 ^ 32 && L.slot ≥ 2 ^ 32

/-- The operation at 128 bits, written out independently of `RmwOp.apply`. -/
def opNat (op : RmwOp) (x y : Nat) : Nat :=
  let x := x % M
  let y := y % M
  match op with
  | .add => (x + y) % M
  | .sub => (x + M - y) % M
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .nand => M - 1 - (x &&& y)

/-- The old values: low halves that carry when the source is added and borrow when it is
subtracted, under distinct high halves. -/
def olds : List Nat :=
  [0x1111_2222_3333_4444 * 2 ^ 64 + (2 ^ 64 - 0x0E), 0x0FED_CBA9_8765_4321 * 2 ^ 64 + 0x05]

/-- The source, its halves distinct from each other and from the old values', with bits set in
both 32-bit words of each half. -/
def srcVal : Nat := 0xA5A5_0000_1234_5678 * 2 ^ 64 + 0x5A5A_0F0F_0000_0034

-- The adds carry into the high half, the subtractions borrow from it.
#guard olds[0]! % 2 ^ 64 + srcVal % 2 ^ 64 ≥ 2 ^ 64 && olds[1]! % 2 ^ 64 < srcVal % 2 ^ 64

-- An old value and the source share a set bit in bits 32–63 of the low half, and of the high
-- half, so an `and` (or any logical operation) cut to 32 bits shows.
#guard olds.any fun v => (v % 2 ^ 64 &&& srcVal % 2 ^ 64) >>> 32 != 0 &&
  ((v / 2 ^ 64) &&& (srcVal / 2 ^ 64)) >>> 32 != 0

/-- The object as a slot. -/
def objSlot (L : Addrs) (v : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 L.obj, bytes16 v)]

/-- The object holds `n`, between intact canaries (laid around its entry value `v`). -/
def objIs (L : Addrs) (s : MachineData) (v n : Nat) : Bool :=
  readCell s (BitVec.ofNat 64 L.obj) 16 == some (bytes16 n) && canariesIntact (objSlot L v) s

/-- A baseline row's runs: one pass, and two failures then a pass, under both constant
choices, each with `exit` and (unless `monitor` is false) the monitor open, as every completed
baseline row leaves it (its last exclusive is the passing store-exclusive); and without a
passing outcome the loop cannot end. -/
def baseRuns (c : Kraken.AArch64.Program) (s : MachineData) (exit : MachineData → Bool)
    (monitor : Bool := true) : Bool :=
  let exit' := fun s' => exit s' && (!monitor || s'.excl == .openAccess)
  exitsWith (run c s [true]) exit' &&
    ([(0 : UInt64), ones].all fun k =>
      exitsWith (run c s [false, false, true] (choose := fun _ => k)) exit') &&
    needsOutcome (run c s []) && needsOutcome (run c s [false])

/-- The program's instructions (its directives other than labels): the steps of one pass
through it. -/
def insns (c : Kraken.AArch64.Program) : Nat :=
  c.countP fun | .label _ => false | _ => true

/-- A reservation to seed: a 16-byte pair at the low object. -/
def resv : Reservation := ⟨BitVec.ofNat 64 0x1000, 16, true, true⟩

/-- An `lse` row's runs: no outcome consumed, under both constant choices, within one pass
through the program (`insns`), so a second `casp` (a guess that missed) fails. Every `lse` row
leaves the monitor out of its clobbers, so (unless `monitor` is false) each runs from the open
monitor and from a seeded reservation (`resv`), and must leave the monitor as it found it: the
model's guarantee, not a hardware one. -/
def lseRuns (c : Kraken.AArch64.Program) (s : MachineData) (exit : MachineData → Bool)
    (monitor : Bool := true) : Bool :=
  (if monitor then [s, { s with excl := .exclusiveAccess resv }] else [s]).all fun s =>
    [(0 : UInt64), ones].all fun k =>
      exitsWith (run c s [] (choose := fun _ => k) (fuel := insns c)) fun s' =>
        exit s' && (!monitor || s'.excl == s.excl)

/-- The entry flags: each of N, Z, C and V clear in one and set in the other. -/
def nzcvs : List StatusFlags := [⟨true, false, true, true⟩, ⟨false, true, false, false⟩]

/-- The flags with all four clear. -/
def noFlags : StatusFlags := ⟨false, false, false, false⟩

/-- A request whose code does not set the flags (`InlineSpec.setsFlags`, so its clobbers
leave NZCV out) leaves them as it found them. -/
def flagsOk (r : InlineSpec) (p : Path) (f : StatusFlags) (s : MachineData) : Bool :=
  InlineSpec.setsFlags p r || s.status == f

/-! ### The load -/

/-- The load's seed: `x20 = A`, `dst` (`x0`, `x1`) holding `d`, `x5` (`st`) ones, the flags
`f`. -/
def loadSeed (L : Addrs) (v d : Nat) (f : StatusFlags := noFlags) : MachineData :=
  { seed ([(.X20, UInt64.ofNat L.obj), (.X5, ones)] ++ setPair p0 d)
      (withCanaries (objSlot L v)) with status := f }

/-- The load's exit: `dst` holds the object's value, memory is unchanged. -/
def loadExit (L : Addrs) (v d : Nat) (s : MachineData) : Bool :=
  pairIs s p0 v && s.dmem == (loadSeed L v d).dmem &&
    s.unknownMem == (loadSeed L v d).unknownMem

#guard Order.all.all fun o => Order.loadOk o → (Path.all.all fun p =>
  A64AtomicTests.accepted p (A64AtomicTests.load16 o) &&
    code p (A64AtomicTests.load16 o) ==
      if p.lse then load16Casp o .X20 p0 else load16Loop o .X20 p0 .X5 lr)

#guard addrs.all fun L => basePaths.all fun p => (Order.all.filter Order.loadOk).all fun o =>
  olds.all fun v => nzcvs.all fun f =>
    baseRuns (code p (A64AtomicTests.load16 o)) (loadSeed L v (M - 1) f) fun s =>
      loadExit L v (M - 1) s && flagsOk (A64AtomicTests.load16 o) p f s

-- On `lse`, with `dst` holding the object's value (a match, written back) and another one.
#guard addrs.all fun L => lsePaths.all fun p => (Order.all.filter Order.loadOk).all fun o =>
  olds.all fun v => [v, srcVal].all fun d => nzcvs.all fun f =>
    lseRuns (code p (A64AtomicTests.load16 o)) (loadSeed L v d f) fun s =>
      loadExit L v d s && flagsOk (A64AtomicTests.load16 o) p f s

/-! ### The store -/

/-- The store's (and exchange's and fetch-op's) seed: `x20 = A`, `src` (`x2`, `x3`) the source,
the outputs ones, and the flags `f`. -/
def swapSeed (L : Addrs) (v : Nat) (f : StatusFlags := noFlags) : MachineData :=
  { seed ([(.X20, UInt64.ofNat L.obj), (.X5, ones)] ++ setPair p2 srcVal ++
      onesPair p0 ++ onesPair p6 ++ onesPair p8) (withCanaries (objSlot L v)) with status := f }

#guard Order.all.all fun o => Order.storeOk o → (Path.all.all fun p =>
  A64AtomicTests.accepted p (A64AtomicTests.store16 o) &&
    code p (A64AtomicTests.store16 o) ==
      if p.lse then swap16Casp o .X20 p2 p0 p6 lr else store16Loop o .X20 p2 .X1 .X5 lr)

-- The object holds the source; on the baseline the discarded low half (`xzr`) writes nothing.
#guard addrs.all fun L => basePaths.all fun p => (Order.all.filter Order.storeOk).all fun o =>
  olds.all fun v => nzcvs.all fun f =>
    baseRuns (code p (A64AtomicTests.store16 o)) (swapSeed L v f) fun s =>
      objIs L s v srcVal && s.regs.getXReg .X0 == ones && flagsOk (A64AtomicTests.store16 o) p f s

#guard addrs.all fun L => lsePaths.all fun p => (Order.all.filter Order.storeOk).all fun o =>
  olds.all fun v =>
    lseRuns (code p (A64AtomicTests.store16 o)) (swapSeed L v) fun s => objIs L s v srcVal

/-! ### The exchange -/

#guard Order.all.all fun o => Path.all.all fun p =>
  A64AtomicTests.accepted p (A64AtomicTests.exchange16 o) &&
    code p (A64AtomicTests.exchange16 o) ==
      if p.lse then swap16Casp o .X20 p2 p0 p6 lr else swap16Loop o .X20 p2 p0 .X5 lr

#guard addrs.all fun L => basePaths.all fun p => Order.all.all fun o => olds.all fun v =>
  nzcvs.all fun f => baseRuns (code p (A64AtomicTests.exchange16 o)) (swapSeed L v f) fun s =>
    objIs L s v srcVal && pairIs s p0 v && flagsOk (A64AtomicTests.exchange16 o) p f s

#guard addrs.all fun L => lsePaths.all fun p => Order.all.all fun o => olds.all fun v =>
  lseRuns (code p (A64AtomicTests.exchange16 o)) (swapSeed L v) fun s =>
    objIs L s v srcVal && pairIs s p0 v

/-! ### The fetch-ops

Every row runs under both entry flags (`nzcvs`), so with the incoming carry clear and set: the
result must not depend on it. A row that does not set the flags (a logical operation on the
baseline) must leave them as it found them. -/

#guard RmwOp.all.all fun op => Order.all.all fun o => Path.all.all fun p =>
  A64AtomicTests.accepted p (A64AtomicTests.fetchOp16 op o) &&
    code p (A64AtomicTests.fetchOp16 op o) ==
      if p.lse then rmw16Casp op o .X20 p2 p0 p8 p6 lr else rmw16Loop op o .X20 p2 p0 p8 .X5 lr

/-- A fetch-op row's exit: the object holds `op v src`, `res` (`x0`, `x1`) the old value. -/
def rmwExit (L : Addrs) (op : RmwOp) (v : Nat) (s : MachineData) : Bool :=
  objIs L s v (opNat op v srcVal) && pairIs s p0 v

/-- A fetch-op row's checks on a path: every address, old value and entry flags, and (unless
`flags` is false) the flags kept by a row that does not set them. -/
def rmwChecks (p : Path) (op : RmwOp) (c : Kraken.AArch64.Program) (flags : Bool := true) :
    Bool :=
  addrs.all fun L => olds.all fun v => nzcvs.all fun f =>
    (if p.lse then lseRuns else baseRuns) c (swapSeed L v f) fun s =>
      rmwExit L op v s && (!flags || flagsOk (A64AtomicTests.fetchOp16 op .relaxed) p f s)

#guard RmwOp.all.all fun op => Path.all.all fun p => Order.all.all fun o =>
  rmwChecks p op (code p (A64AtomicTests.fetchOp16 op o))

/-! ### The compare-exchange -/

/-- The desired value. -/
def desVal : Nat := 0x0123_4567_89AB_CDEF * 2 ^ 64 + 0x5A5A_0000_FFFF_1357

/-- The object holds `cur`, the expected slot `exp`. -/
def casSlots (L : Addrs) (cur exp : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 L.obj, bytes16 cur), (BitVec.ofNat 64 L.slot, bytes16 exp)]

/-- The seed: `x20 = A`, `x21 = E`, `des` (`x2`, `x3`) the desired value, the outputs ones. -/
def casSeed (L : Addrs) (cur exp : Nat) : MachineData :=
  seed ([(.X20, UInt64.ofNat L.obj), (.X21, UInt64.ofNat L.slot), (.X5, ones), (.X12, ones)] ++
    setPair p2 desVal ++ onesPair p14 ++ onesPair p0 ++ onesPair p8)
    (withCanaries (casSlots L cur exp))

/-- The exit (`CasResult`): equal, the object holds `des` and the slot `exp`, `res = 1`;
otherwise both hold `cur`, `res = 0`; `obs` holds `cur`. -/
def casExit (L : Addrs) (cur exp : Nat) (s : MachineData) : Bool :=
  let eq := cur % M == exp % M
  readCell s (BitVec.ofNat 64 L.obj) 16 == some (bytes16 (if eq then desVal else cur)) &&
    readCell s (BitVec.ofNat 64 L.slot) 16 == some (bytes16 (if eq then exp else cur)) &&
    s.regs.getXReg .X12 == (if eq then 1 else 0) && pairIs s p0 cur &&
    canariesIntact (casSlots L cur exp) s

/-- The expected values for `cur`: equal; unequal in the low half only, in the high half only,
and in both; and unequal only in a half's top bit (bit 63, bit 127). -/
def exps (cur : Nat) : List Nat :=
  [cur, cur ^^^ 1, cur ^^^ 2 ^ 64, cur ^^^ (2 ^ 64 + 1), cur ^^^ 2 ^ 63, cur ^^^ 2 ^ 127]

#guard olds.all fun cur => (exps cur).all fun x => x < M &&
  ((x == cur) || (x % 2 ^ 64 != cur % 2 ^ 64) || (x / 2 ^ 64 != cur / 2 ^ 64))

/-- A compare-exchange's checks on a path: every address, old value and expected value. -/
def casChecks (p : Path) (c : Kraken.AArch64.Program) : Bool :=
  addrs.all fun L => olds.all fun cur => (exps cur).all fun x =>
    (if p.lse then lseRuns else baseRuns) c (casSeed L cur x) (casExit L cur x)

#guard [false, true].all fun weak => casPairs.all fun (so, fo) => Path.all.all fun p =>
  A64AtomicTests.accepted p (A64AtomicTests.cas16 weak so fo) &&
    code p (A64AtomicTests.cas16 weak so fo) ==
      if p.lse then cas16Casp so .X20 .X21 p2 p14 p0 .X12 ld
      else cas16Loop so .X20 .X21 p2 p14 p0 p8 .X5 .X12 lr ld

-- Baseline: equal or not, the store-exclusive runs (a mismatch stores `cur` back), so every
-- row consumes an outcome and retries on a failure. `lse`: one pass, no outcome.
#guard [false, true].all fun weak => casPairs.all fun (so, fo) => Path.all.all fun p =>
  casChecks p (code p (A64AtomicTests.cas16 weak so fo))

-- The expected slot must be untagged: each slot is, and its tagged twin (which names the same
-- bytes under Top Byte Ignore) is not, nor is a slot crossing into the tagged space.
#guard addrs.all fun L => decide (SlotUntagged (BitVec.ofNat 64 L.slot) 16) &&
  !decide (SlotUntagged (BitVec.ofNat 64 (L.slot + 2 ^ 56)) 16)
#guard decide (SlotUntagged (BitVec.ofNat 64 (2 ^ 56 - 16)) 16) &&
  !decide (SlotUntagged (BitVec.ofNat 64 (2 ^ 56 - 15)) 16)

/-! ### Mutations

Each mutation changes the real code, the checks above reject it, and it passes the checks
without the fixture that catches it. -/

/-- Replace every directive `x` by `ys`. -/
def subst (x : Directive) (ys : List Directive) (c : Kraken.AArch64.Program) :
    Kraken.AArch64.Program :=
  c.flatMap fun d => if d == x then ys else [d]

/-- The fetch-and's low-half `and x8, x0, x2` cut to `and w8, w0, w2`. -/
def andW (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  subst (Emit.ins (.AND_s (reg .W64 .X8) (reg .W64 .X0) (sh .X2)))
    [Emit.ins (.AND_s (reg .W32 .X8) (reg .W32 .X0) (sh .X2))] c

/-- The `lse` guess `ldp x0, x1, [x20]` cut to `ldp w0, w1, [x20]`: the first `casp` misses
and the second repairs it. -/
def ldpW (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  subst (Emit.ins (.LDP (reg .W64 .X0) (reg .W64 .X1) (at0 .X20)))
    [Emit.ins (.LDP (reg .W32 .X0) (reg .W32 .X1) (at0 .X20))] c

/-- The low halves' compare `cmp x0, x14` made blind to bit 63: `eor x8, x0, x14` then
`cmp xzr, x8, lsl #1` (`x8` is `new.lo` on the baseline, unused on `lse`). -/
def cmpLo63 (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  subst (Interp.cmpLo p0 p14)
    [Emit.ins (.EOR_s (reg .W64 .X8) (reg .W64 .X0) (sh .X14)),
     Emit.ins (.SUBS_s (zr .W64) (zr .W64) ⟨reg .W64 .X8, 1, .LSL⟩)] c

/-- The fetch-add's low-half `adds` made `adcs`: it adds the incoming carry. -/
def addsAdcs (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  subst (Emit.ins (.ADDS_s (reg .W64 .X8) (reg .W64 .X0) (sh .X2)))
    [Emit.ins (.ADCS (reg .W64 .X8) (reg .W64 .X0) (reg .W64 .X2))] c

/-- The fetch-and's low-half `and x8, x0, x2` made `ands`: it sets NZCV, outside the
baseline's clobbers. -/
def andS (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  subst (Emit.ins (.AND_s (reg .W64 .X8) (reg .W64 .X0) (sh .X2)))
    [Emit.ins (.ANDS_s (reg .W64 .X8) (reg .W64 .X0) (sh .X2))] c

/-- A `clrex` at the end: it opens the monitor. -/
def clrexEnd (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  c ++ [.instr ⟨.W64, .CLREX⟩]

/-- An `ldxp x0, x1, [x20]` at the end: it rereads the pair and leaves a reservation. -/
def ldxpEnd (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  c ++ [ldxp false (reg .W64 .X0) .X1 .X20]

/-- The address registers cut to 32 bits first (`mov w20, w20`, `mov w21, w21`). -/
def addr32 (c : Kraken.AArch64.Program) : Kraken.AArch64.Program :=
  Emit.ins (.ORR_s (reg .W32 .X20) (zr .W32) (sh .X20)) ::
    Emit.ins (.ORR_s (reg .W32 .X21) (zr .W32) (sh .X21)) :: c

/-- The fetch-op checks with the original source (no set bit above bit 31 of its low half). -/
def rmwChecksOld (p : Path) (op : RmwOp) (c : Kraken.AArch64.Program) : Bool :=
  let src := 0xA5A5_0000_1234_5678 * 2 ^ 64 + 0x34
  addrs.all fun L => olds.all fun v =>
    let s := seed ([(.X20, UInt64.ofNat L.obj), (.X5, ones)] ++ setPair p2 src ++
      onesPair p0 ++ onesPair p6 ++ onesPair p8) (withCanaries (objSlot L v))
    (if p.lse then lseRuns else baseRuns) c s fun s' =>
      objIs L s' v (opNat op v src) && pairIs s' p0 v

-- `andW`: caught by the shared bits above bit 31, missed without them.
#guard Path.all.all fun p => Order.all.all fun o =>
  let c := code p (A64AtomicTests.fetchOp16 .and o)
  andW c != c && !rmwChecks p .and (andW c) && rmwChecksOld p .and (andW c)

-- `ldpW`: on `lse` the fetch-ops' guess misses; one pass rejects it, unbounded fuel does not.
#guard lsePaths.all fun p => RmwOp.all.all fun op => Order.all.all fun o =>
  let c := code p (A64AtomicTests.fetchOp16 op o)
  ldpW c != c && !rmwChecks p op (ldpW c) &&
    (addrs.all fun L => olds.all fun v => [(0 : UInt64), ones].all fun k =>
      exitsWith (run (ldpW c) (swapSeed L v) [] (choose := fun _ => k)) (rmwExit L op v))

-- `cmpLo63`: caught by the bit-63 mismatch, missed by the others.
#guard [false, true].all fun weak => casPairs.all fun (so, fo) => Path.all.all fun p =>
  let c := code p (A64AtomicTests.cas16 weak so fo)
  cmpLo63 c != c && !casChecks p (cmpLo63 c) &&
    (addrs.all fun L => olds.all fun cur => ((exps cur).filter (· != cur ^^^ 2 ^ 63)).all
      fun x => (if p.lse then lseRuns else baseRuns) (cmpLo63 c) (casSeed L cur x)
        (casExit L cur x))

-- `addsAdcs`: caught with the carry set, and missed with it clear in one pass (on `lse`, and
-- the baseline's first iteration; a baseline retry also starts with the carry the failed
-- iteration left).
#guard Path.all.all fun p => Order.all.all fun o =>
  let c := code p (A64AtomicTests.fetchOp16 .add o)
  addsAdcs c != c && !rmwChecks p .add (addsAdcs c) &&
    (addrs.all fun L => olds.all fun v =>
      if p.lse then lseRuns (addsAdcs c) (swapSeed L v) (rmwExit L .add v)
      else exitsWith (run (addsAdcs c) (swapSeed L v) [true]) (rmwExit L .add v))

-- `andS`: on the baseline, caught by the kept flags, missed without that check.
#guard basePaths.all fun p => Order.all.all fun o =>
  let c := code p (A64AtomicTests.fetchOp16 .and o)
  andS c != c && !rmwChecks p .and (andS c) && rmwChecks p .and (andS c) (flags := false)

-- `clrexEnd`: on `lse`, caught by the seeded reservation; missed without the monitor check, and
-- by the open-monitor sample alone (it ends open, as it began). Here the `lse` load; every `lse`
-- row runs the check.
#guard lsePaths.all fun p => (Order.all.filter Order.loadOk).all fun o =>
  let c := clrexEnd (code p (A64AtomicTests.load16 o))
  addrs.all fun L => olds.all fun v => [v, srcVal].all fun d =>
    !lseRuns c (loadSeed L v d) (loadExit L v d) &&
      lseRuns c (loadSeed L v d) (loadExit L v d) (monitor := false) &&
      lseRuns c (loadSeed L v d) (monitor := false) fun s' =>
        loadExit L v d s' && s'.excl == .openAccess

-- `ldxpEnd`: on the baseline load, caught by the open-monitor exit check, missed without it.
#guard basePaths.all fun p => (Order.all.filter Order.loadOk).all fun o =>
  let c := ldxpEnd (code p (A64AtomicTests.load16 o))
  addrs.all fun L => olds.all fun v =>
    !baseRuns c (loadSeed L v (M - 1)) (loadExit L v (M - 1)) &&
      baseRuns c (loadSeed L v (M - 1)) (loadExit L v (M - 1)) (monitor := false)

-- `addr32`: caught above 4 GiB, missed below it (the compare-exchange cuts both `a` and `e`).
#guard [false, true].all fun weak => Path.all.all fun p =>
  let c := code p (A64AtomicTests.cas16 weak .seqCst .seqCst)
  !casChecks p (addr32 c) && (olds.all fun cur => (exps cur).all fun x =>
    (if p.lse then lseRuns else baseRuns) (addr32 c) (casSeed addrs[0]! cur x)
      (casExit addrs[0]! cur x))

/-! ## The contracts are inhabited

One accepted block per value, from a concrete state meeting the whole precondition with the
empty frame (the object's cell, and for the compare-exchange the slot's, and nothing else): the
`lse` value's `spec` applies there at every layout, and the baseline value's safety and liveness
at a concrete layout, so no statement is vacuous. -/

def base : Path := {}
def lse : Path := { lse := true }

/-- The 16-byte cell at `A` holding `v`, as `dmem`. -/
def cell16 (A : BitVec 64) (v : BitVec 128) : DataMem := (Int.toBytes 16 v.toInt).At A

/-- The object at `0x2000`, the slot at `0x2013` (unaligned, disjoint). -/
def objW : BitVec 64 := 0x2000#64
def slotW : BitVec 64 := 0x2013#64

def vA : BitVec 128 := 0x1111_2222_3333_4444_FFFF_FFFF_FFFF_FFF2#128
def vS : BitVec 128 := 0xA5A5_0000_1234_5678_0000_0000_0000_0034#128

/-- `x20 = A`, `x21 = E`, `src`/`des` (`x2`, `x3`) holding `vS`. -/
def regsE (E : BitVec 64) : Reg64s :=
  (((({} : Reg64s).setXReg .X20 objW).setXReg .X21 E).setXReg .X2 (lo vS)).setXReg .X3 (hi vS)

def regs0 : Reg64s := regsE slotW

def seed1 : MachineData := { regs := regs0, dmem := cell16 objW vA }

/-- The compare-exchange's seed, with the slot at `E`. -/
def seedE (cur exp : BitVec 128) (E : BitVec 64) : MachineData :=
  { regs := regsE E, dmem := (cell16 objW cur).union (cell16 E exp) }

def seed2 (cur exp : BitVec 128) : MachineData := seedE cur exp slotW

def g1 : CellG .W128 := ⟨vA, Std.ExtHashMap.emp⟩
def g2 (cur exp : BitVec 128) : CasG .W128 := ⟨cur, exp, Std.ExtHashMap.emp⟩

theorem objOk_seed (s : MachineData) (this : xval s .X20 = objW) (hu : s.unknownMem = ∅) :
    ObjOk .W128 (xval s .X20) s := by
  refine ⟨by rw [this]; decide, by rw [this]; decide, fun i _ => ?_⟩
  simp [hu]

theorem holdsX_seed1 : g1.HoldsX (xval seed1 .X20) seed1 :=
  ⟨objOk_seed seed1 rfl rfl, by rw [g1, Std.ExtHashMap.sep_emp]; rfl⟩

/-- The object's cell and a slot's at `E`, after the object and not wrapping, are disjoint. -/
theorem cells_disjoint (cur exp : BitVec 128) {E : BitVec 64} (h1 : 0x2000 + 16 ≤ E.toNat)
    (h2 : E.toNat + 16 ≤ 2 ^ 64) : (cell16 objW cur).inter (cell16 E exp) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 hk.1
  obtain ⟨j, hj, h⟩ := (mem_At_iff _ _ _).1 hk.2
  simp only [Int.toBytes_length] at hi hj
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, objW] at this
  omega

/-- At every slot `E` after the object, not wrapping, the compare-exchange's precondition holds
but for `SlotUntagged`: the object is fine and both cells are framed. -/
theorem cells_seedE (cur exp : BitVec 128) {E : BitVec 64} (h1 : 0x2000 + 16 ≤ E.toNat)
    (h2 : E.toNat + 16 ≤ 2 ^ 64) :
    ObjOk .W128 (xval (seedE cur exp E) .X20) (seedE cur exp E) ∧
      ((seedE cur exp E).dmem =⋆ Cell .W128 (xval (seedE cur exp E) .X20) cur ⋆
        Cell .W128 (xval (seedE cur exp E) .X21) exp ⋆ (g2 cur exp).F) :=
  ⟨objOk_seed _ rfl rfl, by
    rw [g2, Std.ExtHashMap.sep_emp]
    exact ⟨_, _, rfl, cells_disjoint cur exp h1 h2, rfl, rfl⟩⟩

theorem holds_seedE (cur exp : BitVec 128) {E : BitVec 64} (h1 : 0x2000 + 16 ≤ E.toNat)
    (hu : SlotUntagged E 16) :
    (g2 cur exp).Holds (xval (seedE cur exp E) .X20) (xval (seedE cur exp E) .X21)
      (seedE cur exp E) :=
  have h := cells_seedE cur exp h1 (by unfold SlotUntagged at hu; omega)
  ⟨h.1, hu, h.2⟩

theorem holds_seed2 (cur exp : BitVec 128) :
    (g2 cur exp).Holds (xval (seed2 cur exp) .X20) (xval (seed2 cur exp) .X21) (seed2 cur exp) :=
  holds_seedE cur exp (by decide) (by decide)

/-! ### The `lse` values -/

section

variable [PACFunction]

abbrev Runs {G : Type} (f : AArch64Asm.Verified G) (l : Kraken.WellFormedLayout f.prog) (g : G)
    (s : MachineData) : Prop :=
  Eventually (machine.step f.prog.toExecutable)
    (fun st => st.pc = f.prog.toExecutable.addrOf f.prog.length ∧ f.post l g s st.data ∧
      machine.Agree f.clobbers s st.data)
    ⟨s, l.start⟩

def loadV := load16V lse rfl .acquire .X20 p0 .X5 lr (by decide +kernel)
def storeV := store16V lse rfl .release .X20 p2 p0 p6 .X5 lr (by decide +kernel)
def exchangeV := exchange16V lse rfl .seqCst .X20 p2 p0 p6 .X5 lr (by decide +kernel)
def fetchOpV := fetchOp16V lse rfl .nand .acqRel .X20 p2 p0 p8 p6 .X5 lr (by decide +kernel)
def casV := compareExchange16V lse rfl false .seqCst .acquire .X20 .X21 p2 p14 p0 p8 .X5 .X12 lr
  ld (by decide +kernel)

theorem load_seed (l) : Runs loadV l g1 seed1 := loadV.spec l g1 seed1 holdsX_seed1
theorem store_seed (l) : Runs storeV l g1 seed1 := storeV.spec l g1 seed1 holdsX_seed1
theorem exchange_seed (l) : Runs exchangeV l g1 seed1 := exchangeV.spec l g1 seed1 holdsX_seed1
theorem fetchOp_seed (l) : Runs fetchOpV l g1 seed1 := fetchOpV.spec l g1 seed1 holdsX_seed1
theorem cas_seed_eq (l) : Runs casV l (g2 vA vA) (seed2 vA vA) :=
  casV.spec l _ _ (holds_seed2 vA vA)
theorem cas_seed_ne (l) : Runs casV l (g2 vA vS) (seed2 vA vS) :=
  casV.spec l _ _ (holds_seed2 vA vS)

end

/-! ### The baseline values, at a concrete layout -/

/-- A layout at `0x1000`, four bytes per instruction. -/
@[instance_reducible]
def lay (prog : Kraken.AArch64.Program) (hl : (Kraken.Program.labels prog).Nodup)
    (hov : @Kraken.Program.size _ _ prog ⟨0x1000, fun _ => 4, fun _ => by decide⟩ < 2 ^ 64) :
    Kraken.WellFormedLayout prog where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := hov
  unique_labels := hl

/-- The layouts, of the requests' programs (the values' `prog`s). -/
@[instance_reducible] def lL := lay ((A64AtomicTests.load16 .acquire).prog base) (by decide)
  (by decide)
@[instance_reducible] def sL := lay ((A64AtomicTests.store16 .seqCst).prog base) (by decide)
  (by decide)
@[instance_reducible] def xL := lay ((A64AtomicTests.exchange16 .acqRel).prog base) (by decide)
  (by decide)
@[instance_reducible] def fL := lay ((A64AtomicTests.fetchOp16 .add .relaxed).prog base)
  (by decide) (by decide)
@[instance_reducible] def cL := lay ((A64AtomicTests.cas16 true .acqRel .acquire).prog base)
  (by decide) (by decide)

section

variable [PACFunction]

def loadP := load16P base rfl .acquire .X20 p0 .X5 lr (by decide +kernel)
def storeP := store16P base rfl .seqCst .X20 p2 p0 p6 .X5 lr (by decide +kernel)
def exchangeP := exchange16P base rfl .acqRel .X20 p2 p0 p6 .X5 lr (by decide +kernel)
def fetchOpP := fetchOp16P base rfl .add .relaxed .X20 p2 p0 p8 p6 .X5 lr (by decide +kernel)
def casP := compareExchange16P base rfl true .acqRel .acquire .X20 .X21 p2 p14 p0 p8 .X5 .X12
  lr ld (by decide +kernel)


theorem loadP_safe (R : SymbolResolver) :
    Safe machine R (loadP.exe lL) (loadP.stop lL g1) (loadP.inv lL g1 seed1)
      (fun t => Load16Post g1 p0 seed1 t.data ∧ machine.Agree loadP.clobbers seed1 t.data)
      ⟨seed1, addrIn loadP.prog lL 0⟩ :=
  loadP.safe (R := R) trivial lL _ holdsX_seed1
theorem loadP_live (R : SymbolResolver) :
    Live machine R (loadP.exe lL) (loadP.stop lL g1) ⟨seed1, addrIn loadP.prog lL 0⟩ :=
  loadP.live (R := R) trivial lL _ holdsX_seed1

theorem storeP_safe (R : SymbolResolver) :
    Safe machine R (storeP.exe sL) (storeP.stop sL g1) (storeP.inv sL g1 seed1)
      (fun t => Store16Post g1 .X20 p2 seed1 t.data ∧ machine.Agree storeP.clobbers seed1 t.data)
      ⟨seed1, addrIn storeP.prog sL 0⟩ :=
  storeP.safe (R := R) trivial sL _ holdsX_seed1
theorem storeP_live (R : SymbolResolver) :
    Live machine R (storeP.exe sL) (storeP.stop sL g1) ⟨seed1, addrIn storeP.prog sL 0⟩ :=
  storeP.live (R := R) trivial sL _ holdsX_seed1

theorem exchangeP_safe (R : SymbolResolver) :
    Safe machine R (exchangeP.exe xL) (exchangeP.stop xL g1) (exchangeP.inv xL g1 seed1)
      (fun t => Exchange16Post g1 .X20 p2 p0 seed1 t.data ∧
        machine.Agree exchangeP.clobbers seed1 t.data) ⟨seed1, addrIn exchangeP.prog xL 0⟩ :=
  exchangeP.safe (R := R) trivial xL _ holdsX_seed1
theorem exchangeP_live (R : SymbolResolver) :
    Live machine R (exchangeP.exe xL) (exchangeP.stop xL g1) ⟨seed1, addrIn exchangeP.prog xL 0⟩ :=
  exchangeP.live (R := R) trivial xL _ holdsX_seed1

theorem fetchOpP_safe (R : SymbolResolver) :
    Safe machine R (fetchOpP.exe fL) (fetchOpP.stop fL g1) (fetchOpP.inv fL g1 seed1)
      (fun t => FetchOp16Post .add g1 .X20 p2 p0 seed1 t.data ∧
        machine.Agree fetchOpP.clobbers seed1 t.data) ⟨seed1, addrIn fetchOpP.prog fL 0⟩ :=
  fetchOpP.safe (R := R) trivial fL _ holdsX_seed1
theorem fetchOpP_live (R : SymbolResolver) :
    Live machine R (fetchOpP.exe fL) (fetchOpP.stop fL g1) ⟨seed1, addrIn fetchOpP.prog fL 0⟩ :=
  fetchOpP.live (R := R) trivial fL _ holdsX_seed1

theorem casP_safe (R : SymbolResolver) (cur exp : BitVec 128) :
    Safe machine R (casP.exe cL) (casP.stop cL (g2 cur exp))
      (casP.inv cL (g2 cur exp) (seed2 cur exp))
      (fun t => Cas16Post (g2 cur exp) .X20 .X21 p2 p0 .X12 (seed2 cur exp) t.data ∧
        machine.Agree casP.clobbers (seed2 cur exp) t.data)
      ⟨seed2 cur exp, addrIn casP.prog cL 0⟩ :=
  casP.safe (R := R) trivial cL _ (holds_seed2 cur exp)

/-- Equal values and unequal ones. -/
theorem casP_live_eq (R : SymbolResolver) :
    Live machine R (casP.exe cL) (casP.stop cL (g2 vA vA)) ⟨seed2 vA vA, addrIn casP.prog cL 0⟩ :=
  casP.live (R := R) trivial cL _ (holds_seed2 vA vA)
theorem casP_live_ne (R : SymbolResolver) :
    Live machine R (casP.exe cL) (casP.stop cL (g2 vA vS)) ⟨seed2 vA vS, addrIn casP.prog cL 0⟩ :=
  casP.live (R := R) trivial cL _ (holds_seed2 vA vS)

end

/-! ### The untagged slot, through both values' preconditions

A slot at the top of the untagged address space (`2 ^ 56 - 16`) is accepted by `casP.pre` and
`casV.pre`; a tagged slot (`slotW`'s tagged twin, which names its bytes under Top Byte Ignore)
and one crossing into the tagged space (`2 ^ 56 - 15`) are rejected, though the object is fine
and both cells are framed (`cells_seedE`). -/

def slotTop : BitVec 64 := BitVec.ofNat 64 (2 ^ 56 - 16)
def slotCross : BitVec 64 := BitVec.ofNat 64 (2 ^ 56 - 15)
def slotTagged : BitVec 64 := slotW + BitVec.ofNat 64 (2 ^ 56)

theorem casP_pre_top [PACFunction] : casP.pre cL (g2 vA vS) (seedE vA vS slotTop) :=
  holds_seedE vA vS (by decide) (by decide)
theorem casV_pre_top [PACFunction] (l) : casV.pre l (g2 vA vS) (seedE vA vS slotTop) :=
  holds_seedE vA vS (by decide) (by decide)

/-- `CasG.Holds` at a slot that is not untagged fails. -/
theorem not_holds {E : BitVec 64} (hE : ¬ SlotUntagged E 16) :
    ¬ (g2 vA vS).Holds (xval (seedE vA vS E) .X20) (xval (seedE vA vS E) .X21)
      (seedE vA vS E) :=
  fun h => hE h.2.1

-- Both rejected seeds are otherwise valid.
example := cells_seedE vA vS (E := slotTagged) (by decide) (by decide)
example := cells_seedE vA vS (E := slotCross) (by decide) (by decide)

theorem casP_pre_tagged [PACFunction] : ¬ casP.pre cL (g2 vA vS) (seedE vA vS slotTagged) :=
  not_holds (by decide)
theorem casV_pre_tagged [PACFunction] (l) : ¬ casV.pre l (g2 vA vS) (seedE vA vS slotTagged) :=
  not_holds (by decide)
theorem casP_pre_cross [PACFunction] : ¬ casP.pre cL (g2 vA vS) (seedE vA vS slotCross) :=
  not_holds (by decide)
theorem casV_pre_cross [PACFunction] (l) : ¬ casV.pre l (g2 vA vS) (seedE vA vS slotCross) :=
  not_holds (by decide)

/-! ## The ties

Each value's fragment is the block `inlineBlock` returns. -/

/-- The block `inlineBlock` returns for an accepted request. -/
def blk (p : Path) (s : InlineSpec) (h : s.Valid p) : InlineBlock := ⟨p, s, h⟩

theorem ok {p : Path} {s : InlineSpec} (h : s.Valid p) : inlineBlock p s = .ok (blk p s h) :=
  inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩

section

variable [PACFunction]

example := load16V_eq_ok rfl (ok (p := lse) (s := A64AtomicTests.load16 .acquire)
  (by decide +kernel))
example := load16P_eq_ok rfl (ok (p := base) (s := A64AtomicTests.load16 .acquire)
  (by decide +kernel))
example := store16V_eq_ok rfl (ok (p := lse) (s := A64AtomicTests.store16 .release)
  (by decide +kernel))
example := store16P_eq_ok rfl (ok (p := base) (s := A64AtomicTests.store16 .seqCst)
  (by decide +kernel))
example := exchange16V_eq_ok rfl (ok (p := lse) (s := A64AtomicTests.exchange16 .seqCst)
  (by decide +kernel))
example := exchange16P_eq_ok rfl (ok (p := base) (s := A64AtomicTests.exchange16 .acqRel)
  (by decide +kernel))
example := fetchOp16V_eq_ok rfl (ok (p := lse) (s := A64AtomicTests.fetchOp16 .nand .acqRel)
  (by decide +kernel))
example := fetchOp16P_eq_ok rfl (ok (p := base) (s := A64AtomicTests.fetchOp16 .add .relaxed)
  (by decide +kernel))
example := compareExchange16V_eq_ok rfl
  (ok (p := lse) (s := A64AtomicTests.cas16 false .seqCst .acquire) (by decide +kernel))
example := compareExchange16P_eq_ok rfl
  (ok (p := base) (s := A64AtomicTests.cas16 true .acqRel .acquire) (by decide +kernel))

end

end A64AtomicWideTests
