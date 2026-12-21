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
  from seeded states, each expected value computed from the contract's reading of the seed (the
  `CasResultWeak` row it falls in, `FetchOpPost`'s `op v src`):
  - the weak baseline compare-exchange (`casLoop`) at every width, relaxed and seq_cst: a
    mismatch (which runs no store-exclusive, so an outcome offered to it is left unused), a
    spurious store-exclusive failure under both choices of the failing store-exclusive's
    permission check, and a success;
  - `casLse` (strong and weak requests) at every width: a mismatch under both write-back
    choices of the failed `cas`, and a success;
  - the expected slot with the bytes past it unmapped, so that a width-wrong load or store of
    it faults (with a control that does fault: the slot one byte short);
  - `swp` and `ld<op>` on `lse`, with garbage above the access width in the source register;
  each checks the object and the expected slot, the full 64-bit `res` and `obs` registers,
  and the canaries around the slots (`withCanaries`), the expected slot being adjacent to the
  object;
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

def lr : Kraken.Label := ".La_retry"
def lf : Kraken.Label := ".La_fail"
def ld : Kraken.Label := ".La_done"

/-- A compare-exchange: `a = x20`, `e = x21`, `des = x2`, `exp = x12`, `obs = x10`, `st = x5`,
`res = x0`. -/
def cas (w : Width) (weak : Bool) (s f : Order) : InlineSpec :=
  .compareExchange w weak s f .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld

/-- The object. -/
def A : BitVec 64 := 0x1000

/-- The expected slot, adjacent to the object. -/
def Eadj (w : Width) : BitVec 64 := A + BitVec.ofNat 64 w.bytes

/-- The expected slot, apart, with nothing mapped around it. -/
def Efar : BitVec 64 := 0x2000

/-- Garbage, seeded in every register the block writes. -/
def junk : UInt64 := 0x5A5A5A5A5A5A5A5A

/-- The desired value: garbage above every access width but 8 bytes. -/
def desVal : UInt64 := 0xFEDCBA98ABCDEF12

/-- The low `w` bytes of `x`. -/
def lowN (w : Width) (x : UInt64) : Nat := x.toNat % 2 ^ (8 * w.bytes)

/-- A `w`-byte cell holding `v`. -/
def cellBytes (w : Width) (v : Nat) : List UInt8 := Int.toBytes w.bytes v

/-- The registers of a compare-exchange's seed. -/
def casRegs (E : BitVec 64) : List (XReg × UInt64) :=
  [(.X20, A.toNat.toUInt64), (.X21, E.toNat.toUInt64), (.X2, desVal), (.X12, junk),
    (.X10, junk), (.X5, junk), (.X0, junk)]

/-- The object and the adjacent expected slot. -/
def casSlots (w : Width) (cur exp : Nat) : List (BitVec 64 × List UInt8) :=
  [(A, cellBytes w cur), (Eadj w, cellBytes w exp)]

/-- The seed with the expected slot adjacent, both slots in canaries. -/
def casSeed (w : Width) (cur exp : Nat) : MachineData :=
  seed (casRegs (Eadj w)) (withCanaries (casSlots w cur exp))

/-- Run the block `inlineBlock` returns for `r` on `p`, every unlabelled choice `h`. -/
def runReq (p : Path) (r : InlineSpec) (s : MachineData) (outs : List Bool) (h : UInt64) :
    Except String (MachineData × List Bool) :=
  match inlineBlock p r with
  | .ok b => run b.prog s outs (choose := fun _ => h)
  | .error e => .error e

/-- The final state a `CasResultWeak` row gives, from the seed's `cur` and `exp`: on success
(`ok`) the object holds `des`'s low bits and the slot `exp`; otherwise both hold `cur`. `res`
is the full flag, `obs` the full zero-extended `cur`. -/
def casPost (w : Width) (E : BitVec 64) (cur exp : Nat) (ok : Bool) (s : MachineData) : Bool :=
  readCell s A w.bytes == some (cellBytes w (if ok then lowN w desVal else cur)) &&
  readCell s E w.bytes == some (cellBytes w (if ok then exp else cur)) &&
  s.regs.getXReg .X0 == (if ok then 1 else 0) &&
  s.regs.getXReg .X10 == cur.toUInt64

/-- `casPost`, with the canaries intact. -/
def casCheck (w : Width) (cur exp : Nat) (ok : Bool) (s : MachineData) : Bool :=
  casPost w (Eadj w) cur exp ok s && canariesIntact (casSlots w cur exp) s

/-- The orders of the directed runs: plain and acquire-release exclusives. -/
def orders : List (Order × Order) := [(.relaxed, .relaxed), (.seqCst, .seqCst)]

/-- The unlabelled choices: both branches of each. -/
def choices : List UInt64 := [0, -1]

/-! ### The weak baseline `casLoop` -/

-- A mismatch (`cur = 7`, `exp = 9`): no store-exclusive runs, the slot gets `cur`, `res = 0`.
#guard Width.all.all fun w => orders.all fun (s, f) => choices.all fun h =>
  exitsWith (runReq base (cas w true s f) (casSeed w 7 9) [] h) (casCheck w 7 9 false)

-- An outcome offered to the mismatch is left unused.
#guard Width.all.all fun w => orders.all fun (s, f) =>
  match runReq base (cas w true s f) (casSeed w 7 9) [true] 0 with
  | .ok (t, [true]) => casCheck w 7 9 false t
  | _ => false

-- A spurious failure (`cur = exp = 7`, the store-exclusive fails), under both choices of its
-- permission check: the object keeps `cur`, the slot is rewritten with `cur`, `res = 0`, and
-- the status is 1, every outcome consumed.
#guard Width.all.all fun w => orders.all fun (s, f) => choices.all fun h =>
  exitsWith (runReq base (cas w true s f) (casSeed w 7 7) [false] h) fun t =>
    casCheck w 7 7 false t && t.regs.getXReg .X5 == 1

-- A success (`cur = exp = 7`, the store-exclusive passes): the object gets `des`'s low bits, the
-- slot keeps `exp`, `res = 1`, the status is 0.
#guard Width.all.all fun w => orders.all fun (s, f) => choices.all fun h =>
  exitsWith (runReq base (cas w true s f) (casSeed w 7 7) [true] h) fun t =>
    casCheck w 7 7 true t && t.regs.getXReg .X5 == 0

/-! ### `casLse` -/

-- A mismatch, under both write-back choices of the failed `cas`, for strong and weak requests:
-- no outcome is consumed.
#guard Width.all.all fun w => orders.all fun (s, f) => [false, true].all fun weak =>
  choices.all fun h =>
    exitsWith (runReq lse (cas w weak s f) (casSeed w 7 9) [] h) (casCheck w 7 9 false)

-- A success, for strong and weak requests.
#guard Width.all.all fun w => orders.all fun (s, f) => [false, true].all fun weak =>
  choices.all fun h =>
    exitsWith (runReq lse (cas w weak s f) (casSeed w 7 7) [] h) (casCheck w 7 7 true)

/-! ### The expected slot with nothing past it

The slot is at `Efar` with exactly `w` bytes mapped, so a load or store of it at a wider access
faults. -/

/-- The seed with the expected slot apart and `k` of its bytes mapped. -/
def farSeed (w : Width) (cur exp k : Nat) : MachineData :=
  seed (casRegs Efar) (withCanaries [(A, cellBytes w cur)] ++ [(Efar, (cellBytes w exp).take k)])

-- A mismatch (which reads and writes the slot) and a success (which reads it), on both paths
-- (a store-exclusive, and so an outcome, on the baseline only).
#guard Width.all.all fun w => [base, lse].all fun p => choices.all fun h =>
  exitsWith (runReq p (cas w true .seqCst .seqCst) (farSeed w 7 9 w.bytes) [] h)
      (casPost w Efar 7 9 false) &&
    exitsWith (runReq p (cas w true .seqCst .seqCst) (farSeed w 7 7 w.bytes)
      (if p.lse then [] else [true]) h) (casPost w Efar 7 7 true)

-- The control: with the slot one byte short, the run faults instead.
#guard [Width.b2, .b4, .b8].all fun w => [base, lse].all fun p =>
  match runReq p (cas w true .seqCst .seqCst) (farSeed w 7 9 (w.bytes - 1)) [] 0 with
  | .error e => e != Kraken.Effects.noOutcomeLeft && e != "out of fuel"
  | .ok _ => false

/-! ### `swp` and `ld<op>` on `lse` -/

/-- `src` with garbage above every access width but 8 bytes. -/
def srcVal : UInt64 := 0x123456789ABCDE05

/-- An exchange or fetch-op seed: `a = x20`, `src = x2`, `res = x0`, `tmp = x8`, `st = x5`; the
object holds 0x6C. -/
def rmwSeed (w : Width) : MachineData :=
  seed [(.X20, 0x1000), (.X2, srcVal), (.X0, junk), (.X8, junk), (.X5, junk)]
    (withCanaries [(A, cellBytes w 0x6C)])

/-- The object holds `new`, `res` the old value 0x6C, zero-extended, the canaries intact. -/
def rmwCheck (w : Width) (new : Nat) (s : MachineData) : Bool :=
  readCell s A w.bytes == some (cellBytes w new) && s.regs.getXReg .X0 == 0x6C &&
    canariesIntact [(A, cellBytes w 0x6C)] s

/-- `RmwOp.apply` on the low `w` bytes. -/
def applyN (w : Width) (op : RmwOp) (v x : Nat) : Nat :=
  let n := 8 * w.bytes
  (op.apply (BitVec.ofNat n v) (BitVec.ofNat n x)).toNat

-- `swp`: the object gets `src`'s low bits.
#guard Width.all.all fun w => (Order.all).all fun o =>
  exitsWith (runReq lse (.exchange w o .X20 .X2 .X0 .X5 lr) (rmwSeed w) [] 0)
    (rmwCheck w (lowN w srcVal))

-- `ld<op>`, every operation with an LSE form: the object gets `op v src` at the access width.
#guard Width.all.all fun w => [RmwOp.add, .sub, .and, .or, .xor].all fun op =>
  [Order.relaxed, .seqCst].all fun o =>
    exitsWith (runReq lse (.fetchOp w op o .X20 .X2 .X0 .X8 .X5 lr) (rmwSeed w) [] 0)
      (rmwCheck w (applyN w op 0x6C (lowN w srcVal)))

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
    (hb : inlineBlock base (cas .b4 true .seqCst .acquire) = .ok b) :
    ∃ h, (casWeakV base .b4 .seqCst .acquire .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
      h).toFragment = b.toFragment :=
  casWeakV_eq_ok hb

-- The checked constructor accepts the requests (so the ties apply).
#guard (inlineBlock base (cas .b4 true .seqCst .acquire)).toBool
#guard (inlineBlock lse (cas .b4 false .seqCst .acquire)).toBool
#guard (inlineBlock lse (.fetchOp .b4 .sub .seqCst .X20 .X2 .X0 .X8 .X5 lr)).toBool

end A64AtomicSpecTests
