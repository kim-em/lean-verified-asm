/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Spec
import A64Directed

/-!
# Tests of the AArch64 premise-free atomic contracts (milestone 20, step 20.16)

`AArch64Asm.Atomic.Spec`'s contracts, checked two ways:

* **directed runs** (`#guard`, through `A64Directed.run`) of the blocks `inlineBlock` returns,
  from seeded states, on every path a contract covers, each expected value computed from the
  contract's reading of the seed (the `CasResultWeak` row it falls in, `FetchOpPost`'s
  `op v src`, and so on):
  - **values**: every value the blocks read (the object, the expected value, the desired value,
    the source, the old values) has a distinct non-zero byte at every position of the width
    (`pat`, `desVal`, `srcVal`), and every register the block writes is seeded with ones, so a
    narrowed or widened access, or a lost truncation, changes a checked byte. The
    compare-exchange mismatches differ from the expected value in exactly one byte, at every
    position of the width, both ways round, so most of them agree in the low byte
    (`casMismatches`);
  - **registers**: every block runs under two register assignments (`roles1`, `roles2`), the
    second renaming every role, with the pointers seeded there, so a hard-coded register fails;
  - the weak baseline compare-exchange: mismatches (which run no store-exclusive, so an
    outcome offered is left unused), a spurious store-exclusive failure under both choices of
    the failing store-exclusive's permission check, and a success; `casLse` (strong and weak
    requests): mismatches under both write-back choices of the failed `cas`, and a success;
  - the expected slot with the bytes past it unmapped, so that a widened load or store of it
    faults (with a control that does fault: the slot one byte short);
  - loads, stores, fences, `swp` and every `ld<op>`;
  each checks the object and the expected slot, the full 64-bit result registers, and the
  canaries around the slots (`withCanaries`), the expected slot being adjacent to the object;
* **mutations**: the same checks reject a narrowed expected-slot load and store, a hard-coded
  expected-slot base `x21`, and a 32-bit `ldclr` in the 8-byte fetch-and;
* **the contracts are inhabited**: for one accepted request per contract shape (load, store,
  fence, exchange, fetch-op, compare-exchange, weak compare-exchange), a concrete state meets
  the complete public precondition, and the contract applied to it gives a run to the end
  with the postcondition (`*_seed`);
* **the ties** to `inlineBlock` (`*_eq_ok`) at those requests.
-/

namespace A64AtomicSpecTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Atomic VerifiedAsm A64Directed
open VerifiedAsm.Atomic

/-! ## Directed runs -/

def base : Path := {}
def lse : Path := { lse := true }

/-- The paths with `lse`. -/
def lsePaths : List Path := Path.all.filter (·.lse)

#guard Path.all.length == 4 && lsePaths.length == 2

def lr : Kraken.Label := ".La_retry"
def lf : Kraken.Label := ".La_fail"
def ld : Kraken.Label := ".La_done"

/-- **A register assignment**: the object's base, the expected slot's, the source or desired
value, and the registers the blocks write (the expected value, the observed value, the
store-exclusive's status, the result, the fetch-op's scratch). -/
structure Roles where
  a : XReg
  e : XReg
  src : XReg
  exp : XReg
  obs : XReg
  st : XReg
  res : XReg
  tmp : XReg

/-- The first assignment. -/
def roles1 : Roles := ⟨.X20, .X21, .X2, .X12, .X10, .X5, .X0, .X8⟩

/-- The second: every role renamed, none to a register of the first. -/
def roles2 : Roles := ⟨.X19, .X22, .X3, .X13, .X11, .X6, .X1, .X9⟩

def rolesAll : List Roles := [roles1, roles2]

/-- The registers of an assignment. -/
def Roles.regs (r : Roles) : List XReg := [r.a, r.e, r.src, r.exp, r.obs, r.st, r.res, r.tmp]

#guard rolesAll.all fun r => r.regs.Nodup
#guard roles1.regs.all fun x => !roles2.regs.contains x

/-- The requests, at an assignment. -/
def loadR (r : Roles) (w : Width) (o : Order) : InlineSpec := .load w o r.a r.res
def storeR (r : Roles) (w : Width) (o : Order) : InlineSpec := .store w o r.a r.src
def exchangeR (r : Roles) (w : Width) (o : Order) : InlineSpec :=
  .exchange w o r.a r.src r.res r.st lr
def fetchOpR (r : Roles) (w : Width) (op : RmwOp) (o : Order) : InlineSpec :=
  .fetchOp w op o r.a r.src r.res r.tmp r.st lr
def casR (r : Roles) (w : Width) (weak : Bool) (s f : Order) : InlineSpec :=
  .compareExchange w weak s f r.a r.e r.src r.exp r.obs r.st r.res lr lf ld

/-- How a test gets a block's code: from `inlineBlock`, or a mutation of it. -/
abbrev Coder := Path → InlineSpec → Kraken.AArch64.Program

/-- The code `inlineBlock` returns (no code if it refuses, which every check below then
rejects). -/
def real : Coder := fun p s =>
  match inlineBlock p s with
  | .ok b => b.prog
  | .error _ => []

/-- Ones in every bit: the seed of every register the blocks write. -/
def ones : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- The object, and the expected slot right after it. -/
def objA : Nat := 0x1000
def slotE (w : Width) : Nat := objA + w.bytes

/-- The expected slot apart, with nothing mapped around it. -/
def slotFar : Nat := 0x2000

/-- The access width's modulus. -/
def modW (w : Width) : Nat := 2 ^ (8 * w.bytes)

/-- `n`'s low `w` bytes, little-endian. -/
def bytesW (w : Width) (n : Nat) : List UInt8 := Int.toBytes w.bytes (n % modW w : Nat)

/-- The value's bytes at the width are non-zero and pairwise distinct. -/
def distinctBytes (w : Width) (v : Nat) : Bool :=
  let bs := bytesW w v
  bs.all (· != 0) && bs.eraseDups.length == bs.length

/-- A value with a distinct non-zero byte at every position of the width. -/
def pat (w : Width) : Nat := 0x8877_6655_4433_2211 % modW w

/-- The source of a store, exchange or fetch-op: distinct non-zero bytes, garbage above every
width but 8 bytes, every byte different from `pat`'s. -/
def srcVal : Nat := 0xDEAD_BEEF_CAFE_F034

/-- A compare-exchange's desired value: likewise. -/
def desVal : Nat := 0xF1E2_D3C4_B5A6_9788

#guard Width.all.all fun w => distinctBytes w (pat w) && distinctBytes w srcVal &&
  distinctBytes w desVal &&
  (List.range w.bytes).all fun i =>
    (bytesW w (pat w))[i]! != (bytesW w srcVal)[i]! &&
      (bytesW w (pat w))[i]! != (bytesW w desVal)[i]!

/-- The register holds `v`, in full. -/
def regIs (s : MachineData) (r : XReg) (v : Nat) : Bool := s.regs.getXReg r == UInt64.ofNat v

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

/-- The unlabelled choices: both branches of each. -/
def choices : List UInt64 := [0, ones]

/-- The orders of the directed runs: plain and acquire-release. -/
def orders : List Order := [.relaxed, .seqCst]

/-- The object alone, in canaries, holding `v`. -/
def objSlots (w : Width) (v : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 objA, bytesW w v)]

/-- A one-object seed: the base `a` at the object, the source `src`, ones in the written
registers. -/
def objSeed (r : Roles) (w : Width) (v : Nat) : MachineData :=
  seed [(r.a, UInt64.ofNat objA), (r.src, UInt64.ofNat srcVal), (r.exp, ones), (r.obs, ones),
    (r.st, ones), (r.res, ones), (r.tmp, ones)] (withCanaries (objSlots w v))

/-! ### Loads, stores and fences, on every path -/

/-- The load's exit: `dst` holds the object's value, memory is as it was. -/
def loadSuite (c : Coder) : Bool :=
  Path.all.all fun p => rolesAll.all fun r => Width.all.all fun w =>
    (Order.all.filter Order.loadOk).all fun o =>
      let s₀ := objSeed r w (pat w)
      exitsWith (run (c p (loadR r w o)) s₀ []) fun s =>
        regIs s r.res (pat w) && s.dmem == s₀.dmem

/-- The store's exit: the object holds the source's low bytes. -/
def storeSuite (c : Coder) : Bool :=
  Path.all.all fun p => rolesAll.all fun r => Width.all.all fun w =>
    (Order.all.filter Order.storeOk).all fun o =>
      exitsWith (run (c p (storeR r w o)) (objSeed r w (pat w)) []) fun s =>
        readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w srcVal) &&
          canariesIntact (objSlots w (pat w)) s

#guard loadSuite real
#guard storeSuite real

-- A fence changes nothing.
#guard Path.all.all fun p => Order.all.all fun o =>
  let s₀ := objSeed roles1 .b4 (pat .b4)
  exitsWith (run (real p (.fence o)) s₀ []) fun s => s.dmem == s₀.dmem && s.regs == s₀.regs

/-! ### `swp` and `ld<op>`, on the `lse` paths -/

/-- The exchange's exit: the object holds the source's low bytes, `res` the old value. -/
def exchangeSuite (c : Coder) : Bool :=
  lsePaths.all fun p => rolesAll.all fun r => Width.all.all fun w => Order.all.all fun o =>
    exitsWith (run (c p (exchangeR r w o)) (objSeed r w (pat w)) []) fun s =>
      readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w srcVal) &&
        regIs s r.res (pat w) && canariesIntact (objSlots w (pat w)) s

/-- The old values of the fetch-ops: `pat`, and one with ones above its low byte. -/
def olds (w : Width) : List Nat := [pat w, modW w - 0x0E]

/-- The fetch-op's exit: the object holds `op v src`, `res` the old value. -/
def fetchOpSuite (c : Coder) : Bool :=
  lsePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
    [RmwOp.add, .sub, .and, .or, .xor].all fun op => orders.all fun o => (olds w).all fun v =>
      exitsWith (run (c p (fetchOpR r w op o)) (objSeed r w v) []) fun s =>
        readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w (opNat w op v srcVal)) &&
          regIs s r.res v && canariesIntact (objSlots w v) s

#guard exchangeSuite real
#guard fetchOpSuite real

/-! ### The compare-exchanges -/

/-- `v` with byte `i` changed (xor `0xA5`). -/
def flipByte (v i : Nat) : Nat := v ^^^ (0xA5 <<< (8 * i))

/-- **The mismatches**: `pat` against `pat` with exactly one byte changed, at every byte
position of the width, both ways round. Every one but those at byte 0 agrees in the low
byte. -/
def casMismatches (w : Width) : List (Nat × Nat) :=
  (List.range w.bytes).flatMap fun i =>
    [(pat w, flipByte (pat w) i), (flipByte (pat w) i, pat w)]

/-- The byte positions where two values differ at the width. -/
def diffBytes (w : Width) (x y : Nat) : List Nat :=
  ((List.range w.bytes).zip ((bytesW w x).zip (bytesW w y))).filterMap fun (i, b, c) =>
    if b != c then some i else none

#guard Width.all.all fun w =>
  (casMismatches w).all (fun (x, y) => (diffBytes w x y).length == 1) &&
    (List.range w.bytes).all fun i => (casMismatches w).any fun (x, y) => diffBytes w x y == [i]
#guard (casMismatches .b8).length == 16 &&
  (casMismatches .b8).any fun (x, y) => x % 256 == y % 256

/-- A compare-exchange's slots: the object holding `cur` and the slot at `E` holding `exp`. -/
def casSlots (w : Width) (E : Nat) (cur exp : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 objA, bytesW w cur), (BitVec.ofNat 64 E, bytesW w exp)]

/-- A compare-exchange's seed: `a` and `e` at the slots, `des` the desired value, ones in the
written registers. -/
def casRegs (r : Roles) (E : Nat) : List (XReg × UInt64) :=
  [(r.a, UInt64.ofNat objA), (r.e, UInt64.ofNat E), (r.src, UInt64.ofNat desVal),
    (r.exp, ones), (r.obs, ones), (r.st, ones), (r.res, ones)]

/-- The seed with the slot adjacent, both slots in canaries. -/
def casSeed (r : Roles) (w : Width) (cur exp : Nat) : MachineData :=
  seed (casRegs r (slotE w)) (withCanaries (casSlots w (slotE w) cur exp))

/-- The exit a `CasResultWeak` row gives (`ok`, the flag): on success the object holds `des`'s
low bytes and the slot `exp`; otherwise both hold `cur`. `res` is the full flag and `obs` the
full zero-extended `cur`. -/
def casPost (r : Roles) (w : Width) (E : Nat) (cur exp : Nat) (ok : Bool) (s : MachineData) :
    Bool :=
  readCell s (BitVec.ofNat 64 objA) w.bytes == some (bytesW w (if ok then desVal else cur)) &&
    readCell s (BitVec.ofNat 64 E) w.bytes == some (bytesW w (if ok then exp else cur)) &&
    regIs s r.res (if ok then 1 else 0) && regIs s r.obs (cur % modW w)

/-- `casPost` with the slot adjacent and the canaries intact. -/
def casCheck (r : Roles) (w : Width) (cur exp : Nat) (ok : Bool) (s : MachineData) : Bool :=
  casPost r w (slotE w) cur exp ok s && canariesIntact (casSlots w (slotE w) cur exp) s

/-- The weak baseline `casLoop`, at both assignments, every width, both order pairs:
  * every mismatch, with no outcome (none is needed) and with one, which is left unused;
  * equal values and a failing store-exclusive, under both choices of its permission check:
    the spurious failure, the status 1;
  * equal values and a passing one: the success, the status 0. -/
def casWeakBaseSuite (c : Coder) : Bool :=
  (Path.all.filter (!·.lse)).all fun p => rolesAll.all fun r => Width.all.all fun w =>
    orders.all fun o =>
      let code := c p (casR r w true o o)
      ((casMismatches w).all fun (cur, exp) =>
        choices.all (fun h =>
          exitsWith (run code (casSeed r w cur exp) [] (choose := fun _ => h))
            (casCheck r w cur exp false)) &&
        match run code (casSeed r w cur exp) [true] with
        | .ok (t, [true]) => casCheck r w cur exp false t
        | _ => false) &&
      choices.all fun h =>
        exitsWith (run code (casSeed r w (pat w) (pat w)) [false] (choose := fun _ => h))
            (fun t => casCheck r w (pat w) (pat w) false t && regIs t r.st 1) &&
          exitsWith (run code (casSeed r w (pat w) (pat w)) [true] (choose := fun _ => h))
            (fun t => casCheck r w (pat w) (pat w) true t && regIs t r.st 0)

/-- `casLse`, strong and weak requests, at both assignments, every width, both order pairs:
every mismatch and the success, under both write-back choices of the failed `cas`. -/
def casLseSuite (c : Coder) : Bool :=
  lsePaths.all fun p => rolesAll.all fun r => Width.all.all fun w => orders.all fun o =>
    [false, true].all fun weak => choices.all fun h =>
      let code := c p (casR r w weak o o)
      ((casMismatches w).all fun (cur, exp) =>
        exitsWith (run code (casSeed r w cur exp) [] (choose := fun _ => h))
          (casCheck r w cur exp false)) &&
      exitsWith (run code (casSeed r w (pat w) (pat w)) [] (choose := fun _ => h))
        (casCheck r w (pat w) (pat w) true)

/-- The slot apart, with `k` of its bytes mapped and nothing around it. -/
def farSeed (r : Roles) (w : Width) (cur exp k : Nat) : MachineData :=
  seed (casRegs r slotFar)
    (withCanaries (objSlots w cur) ++ [(BitVec.ofNat 64 slotFar, (bytesW w exp).take k)])

/-- With the slot apart and only its own bytes mapped: a mismatch (which loads and stores the
slot) and a success (which loads it), on every path. -/
def casFarSuite (c : Coder) : Bool :=
  Path.all.all fun p => rolesAll.all fun r => Width.all.all fun w =>
    let code := c p (casR r w true .seqCst .seqCst)
    let (cur, exp) := (casMismatches w).getLast!
    exitsWith (run code (farSeed r w cur exp w.bytes) []) (casPost r w slotFar cur exp false) &&
      exitsWith (run code (farSeed r w (pat w) (pat w) w.bytes) (if p.lse then [] else [true]))
        (casPost r w slotFar (pat w) (pat w) true)

#guard casWeakBaseSuite real
#guard casLseSuite real
#guard casFarSuite real

-- The control: with the slot one byte short, the run faults instead.
#guard [Width.b2, .b4, .b8].all fun w => Path.all.all fun p =>
  match run (real p (casR roles1 w true .seqCst .seqCst)) (farSeed roles1 w 7 9 (w.bytes - 1))
    [] with
  | .error e => e != Kraken.Effects.noOutcomeLeft && e != "out of fuel"
  | .ok _ => false

/-! ## Mutations

Each mutation changes one directive of the real blocks, and the checks above reject it. -/

/-- Replace each directive `d` of the real code by `f s d`. -/
def mutate (f : InlineSpec → Directive → Directive) : Coder := fun p s => (real p s).map (f s)

/-- The expected-slot load at one byte. -/
def narrowSlotLoad : Coder := mutate fun
  | .compareExchange w _ _ _ _ e _ exp .., d => if d == ldrW w exp e then ldrW .b1 exp e else d
  | _, d => d

/-- The expected-slot store (of a mismatch's observed value) at one byte. -/
def narrowSlotStore : Coder := mutate fun
  | .compareExchange w _ _ _ _ e _ _ obs .., d => if d == strW w obs e then strW .b1 obs e else d
  | _, d => d

/-- The expected-slot load through `x21`, whatever `e` is. -/
def hardX21 : Coder := mutate fun
  | .compareExchange w _ _ _ _ e _ exp .., d => if d == ldrW w exp e then ldrW w exp .X21 else d
  | _, d => d

/-- The 8-byte fetch-and's `ldclr` at 4 bytes. -/
def fetchAnd32 : Coder := mutate fun
  | .fetchOp .b8 .and o a _ res tmp .., d =>
    let sfx := lseOrder (acq o) (rel o)
    if d == lseW .b8 .CLR sfx tmp res a then lseW .b4 .CLR sfx tmp res a else d
  | _, d => d

-- Each mutation changes some block (it is not the identity).
#guard narrowSlotLoad base (casR roles1 .b4 true .seqCst .seqCst) !=
  real base (casR roles1 .b4 true .seqCst .seqCst)
#guard narrowSlotStore lse (casR roles1 .b4 false .seqCst .seqCst) !=
  real lse (casR roles1 .b4 false .seqCst .seqCst)
#guard hardX21 base (casR roles2 .b4 true .seqCst .seqCst) !=
  real base (casR roles2 .b4 true .seqCst .seqCst)
#guard fetchAnd32 lse (fetchOpR roles1 .b8 .and .seqCst) !=
  real lse (fetchOpR roles1 .b8 .and .seqCst)

-- And the checks reject each, on both paths.
#guard !casWeakBaseSuite narrowSlotLoad && !casLseSuite narrowSlotLoad
#guard !casWeakBaseSuite narrowSlotStore && !casLseSuite narrowSlotStore
#guard !casWeakBaseSuite hardX21 && !casLseSuite hardX21 && !casFarSuite hardX21
#guard !fetchOpSuite fetchAnd32

-- The hard-coded `x21` passes under the first assignment (whose `e` is `x21`): only the
-- second catches it.
#guard (Width.all.all fun w => (casMismatches w).all fun (cur, exp) =>
  exitsWith (run (hardX21 base (casR roles1 w true .seqCst .seqCst)) (casSeed roles1 w cur exp) [])
    (casCheck roles1 w cur exp false))

/-! ## The contracts are inhabited

For each contract shape, a concrete state meets the complete public precondition, and the
contract applied to it gives a run to the block's end with the postcondition. The requests use
`x20` for `a`, `x21` for `e`; the object is at `0x1000` and the expected slot at `0x1004`. -/

/-- Registers: `a = 0x1000`, `e = 0x1004`, `src`/`des = 5`. -/
def regs0 : Reg64s :=
  ((({} : Reg64s).setXReg .X20 0x1000#64).setXReg .X21 0x1004#64).setXReg .X2 5#64

/-- The object, a 4-byte cell holding 7. -/
def cellA : DataMem := (Int.toBytes 4 (7#32).toInt).At (0x1000#64)

/-- The expected slot, a 4-byte cell holding 9. -/
def cellE : DataMem := (Int.toBytes 4 (9#32).toInt).At (0x1004#64)

/-- A one-object seed. -/
def seed1 : MachineData := { regs := regs0, dmem := cellA }

/-- A compare-exchange seed. -/
def seed2 : MachineData := { regs := regs0, dmem := cellA.union cellE }

theorem cells_disjoint : cellA.inter cellE = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 hk.1
  obtain ⟨j, hj, h⟩ := (mem_At_iff _ _ _).1 hk.2
  simp only [Int.toBytes_length] at hi hj
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- The object's ghost: it holds 7, nothing else is framed. -/
def g1 : CellG .W32 := ⟨7#32, Std.ExtHashMap.emp⟩

/-- The compare-exchange's ghost: the object holds 7, the slot 9. -/
def g2 : CasG .W32 := ⟨7#32, 9#32, Std.ExtHashMap.emp⟩

theorem holds_seed1 : g1.Holds (xval seed1 .X20) seed1 :=
  ⟨by decide, by rw [g1, Std.ExtHashMap.sep_emp]; rfl⟩

theorem objOk_seed (s : MachineData) (hs : s.regs = regs0) (hu : s.unknownMem = ∅) :
    ObjOk .W32 (xval s .X20) s := by
  have : xval s .X20 = 0x1000#64 := by rw [xval, hs]; rfl
  refine ⟨by rw [this]; decide, by rw [this]; decide, fun i _ => ?_⟩
  simp [hu]

theorem holdsX_seed1 : g1.HoldsX (xval seed1 .X20) seed1 :=
  ⟨objOk_seed seed1 rfl rfl, holds_seed1.2⟩

theorem holds_seed2 : g2.Holds (xval seed2 .X20) (xval seed2 .X21) seed2 :=
  ⟨objOk_seed seed2 rfl rfl, by
    rw [g2, Std.ExtHashMap.sep_emp]
    exact ⟨cellA, cellE, rfl, cells_disjoint, rfl, rfl⟩⟩

/-! ### One accepted request per shape, and its contract applied to the seed -/

def loadB := loadV base .b4 .acquire .X20 .X0 (by decide +kernel)
def storeB := storeV base .b4 .release .X20 .X2 (by decide +kernel)
def fenceB := fenceV base .seqCst (by decide +kernel)
def exchangeB := exchangeV lse rfl .b4 .seqCst .X20 .X2 .X0 .X5 lr (by decide +kernel)
def fetchOpB := fetchOpV lse rfl .b4 .sub (by decide) .seqCst .X20 .X2 .X0 .X8 .X5 lr
  (by decide +kernel)
def casB := casV lse rfl .b4 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
  (by decide +kernel)
def casWeakB := casWeakV base .b4 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
  (by decide +kernel)

/-- The contract `f` applied at `s`: a run from the start to the end, with the postcondition
and the clobbers' agreement. -/
abbrev Runs {G : Type} (f : AArch64Asm.Verified G) (l : Kraken.WellFormedLayout f.prog) (g : G)
    (s : MachineData) : Prop :=
  Eventually (machine.step f.prog.toExecutable)
    (fun st => st.pc = f.prog.toExecutable.addrOf f.prog.length ∧ f.post l g s st.data ∧
      machine.Agree f.clobbers s st.data)
    ⟨s, l.start⟩

theorem load_seed (l) : Runs loadB l g1 seed1 := loadB.spec l g1 seed1 holds_seed1
theorem store_seed (l) : Runs storeB l g1 seed1 := storeB.spec l g1 seed1 holds_seed1
theorem fence_seed (l) : Runs fenceB l () seed1 := fenceB.spec l () seed1 trivial
theorem exchange_seed (l) : Runs exchangeB l g1 seed1 := exchangeB.spec l g1 seed1 holdsX_seed1
theorem fetchOp_seed (l) : Runs fetchOpB l g1 seed1 := fetchOpB.spec l g1 seed1 holdsX_seed1
theorem cas_seed (l) : Runs casB l g2 seed2 := casB.spec l g2 seed2 holds_seed2
theorem casWeak_seed (l) : Runs casWeakB l g2 seed2 := casWeakB.spec l g2 seed2 holds_seed2

-- The postconditions are the shared ones.
example (l g s s') : loadB.post l g s s' = LoadPost .b4 g .X0 s s' := rfl
example (l g s s') : storeB.post l g s s' = StorePost .b4 g .X20 .X2 s s' := rfl
example (l g s s') : exchangeB.post l g s s' = ExchangePost .b4 g .X20 .X2 .X0 s s' := rfl
example (l g s s') : fetchOpB.post l g s s' = FetchOpPost .b4 .sub g .X20 .X2 .X0 s s' := rfl
example (l g s s') : casB.post l g s s' = CasPost .b4 g .X20 .X21 .X2 .X10 .X0 s s' := rfl
example (l g s s') : casWeakB.post l g s s' = CasWeakPost .b4 g .X20 .X21 .X2 .X10 .X0 s s' :=
  rfl

/-! ## The ties to `inlineBlock` -/

example {b : InlineBlock} (hb : inlineBlock base (.load .b4 .acquire .X20 .X0) = .ok b) :
    ∃ h, (loadV base .b4 .acquire .X20 .X0 h).toFragment = b.toFragment :=
  loadV_eq_ok hb

example {b : InlineBlock}
    (hb : inlineBlock base (casR roles1 .b4 true .seqCst .acquire) = .ok b) :
    ∃ h, (casWeakV base .b4 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
      h).toFragment = b.toFragment :=
  casWeakV_eq_ok hb

-- The checked constructor accepts the requests (so the ties apply).
#guard (inlineBlock base (casR roles1 .b4 true .seqCst .acquire)).toBool
#guard (inlineBlock lse (casR roles1 .b4 false .seqCst .acquire)).toBool
#guard (inlineBlock lse (.fetchOp .b4 .sub .seqCst .X20 .X2 .X0 .X8 .X5 lr)).toBool

end A64AtomicSpecTests
