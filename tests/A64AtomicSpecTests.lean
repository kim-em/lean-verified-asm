/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Spec
import A64Directed
import A64AgreeParts

/-!
# Tests of the AArch64 premise-free atomic contracts (milestone 20, step 20.16)

`AArch64Asm.Atomic.Spec`'s contracts, checked two ways:

* **directed runs** (`#guard`, through `A64Directed.run`) of the blocks `inlineBlock` returns,
  from seeded states, on every path a contract covers, each expected value computed from the
  contract's reading of the seed (the `CasResultWeak` row it falls in, `FetchOpPost`'s
  `op v src`, and so on):
  - **values**: every value comes from one generator (`fx`, with `srcVal`, `desVal` and the
    mismatches built from them), and every one has a distinct non-zero byte at every position of
    its width. Each width has an object value with its top bit clear and one with it set, so a
    sign-extending load or a lost zero-extension shows, and a fetch-op old value that carries and
    one that borrows; and two sources and two desired values, the top bit each way round. A
    narrowed or widened access, or a lost truncation, changes a checked byte. The compare-exchange
    mismatches differ from an object value in exactly one byte, at every position of the width,
    both ways round, so most of them agree in the low byte (`byteChanges`), or in exactly one
    bit, the top bit of a byte, so the top bit of the width among them (`bitFlips`);
  - **addresses**: every address comes from one generator. The object (whose alignment the
    contracts require) is at two aligned places (`objAddrs`). The expected slot (whose
    alignment they do not) is, at each width, aligned, odd and `width - 1` past an aligned
    position, both right after the object (`adjLays`) and apart from it (`farLays`), every
    one untagged, as the contracts require (`SlotUntagged`). The one-object blocks run with the
    object in canaries, with it mapped exactly, nothing after it, so a widened access faults,
    and with a live reservation of it, which a block that does not clobber the monitor must
    keep (`modes`). Tagged slots (`taggedLays`) are outside the contracts and only show why;
  - **registers**: every block runs under two assignments (`roles1`, `roles2`), the second
    renaming every role and label, with the pointers seeded there and the written registers
    seeded with a different value (all ones, then `fill2`), so a hard-coded register or label,
    or a dependence on a written register's old value, fails;
  - **orders**: loads, stores and exchanges at every order, fetch-ops and the compare-exchanges
    at every order (pair) on one assignment, the full product at plain and acquire-release;
  - the weak baseline compare-exchange: mismatches (which run no store-exclusive, so an
    outcome offered is left unused), a spurious store-exclusive failure under both choices of
    the failing store-exclusive's permission check, and a success; `casLse` (strong and weak
    requests): mismatches under both write-back choices of the failed `cas`, and a success;
  - the expected slot with the bytes past it unmapped, so that a widened load or store of it
    faults (with a control: the same runs, with the slot one byte short, do fault);
  - loads, stores, fences, `swp` and every `ld<op>`;
  each checks the object and the expected slot, the full 64-bit result registers, the
  canaries around the slots (`withCanaries`), and that nothing outside the request's declared
  clobbers changed (`exitsAs`); the far-slot checks run the weak request on every path and the
  strong one on `lse`, at plain and acquire-release;
* **mutations**: the same checks reject a narrowed expected-slot load and store, a hard-coded
  expected-slot base `x21`, the expected-slot load as a load-exclusive (which requires the
  alignment the contract does not, and at one byte an untagged address), a 4-byte comparison
  ignoring bit 31, a 32-bit `ldclr` in the 8-byte fetch-and, the narrow loads sign-extending
  (`ldrsb`, `ldrsh`, `ldrsw`), the 4-byte load widened to 8 bytes and truncated, the 4-byte
  load and store post-indexed, the strong byte slot load as `ldrh` then `uxtb` (at every order
  pair, and at the relaxed pair alone), and a `clrex` before each load; most of
  them are also shown to pass without the fixture that catches them;
* **the contracts are inhabited**: for one accepted request per contract shape (load, store,
  fence, exchange, fetch-op, compare-exchange, weak compare-exchange), a concrete state (its
  expected slot misaligned) meets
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

/-- Ones in every bit: the first assignment's seed of every register the blocks write. -/
def ones : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- The second assignment's seed of the registers the blocks write: distinct bytes, neither
all ones nor zero. -/
def fill2 : UInt64 := 0x5C4B_3A29_1807_F6E5

/-- **A register assignment**: the object's base, the expected slot's, the source or desired
value, the registers the blocks write (the expected value, the observed value, the
store-exclusive's status, the result, the fetch-op's scratch), the labels, and the value the
written registers are seeded with. -/
structure Roles where
  a : XReg
  e : XReg
  src : XReg
  exp : XReg
  obs : XReg
  st : XReg
  res : XReg
  tmp : XReg
  retry : Kraken.Label
  fail : Kraken.Label
  done : Kraken.Label
  fill : UInt64

/-- The first assignment. -/
def roles1 : Roles := ⟨.X20, .X21, .X2, .X12, .X10, .X5, .X0, .X8, lr, lf, ld, ones⟩

/-- The second: every role and label renamed, none to one of the first's, and another seed. -/
def roles2 : Roles :=
  ⟨.X19, .X22, .X3, .X13, .X11, .X6, .X1, .X9, ".Lb_again", ".Lb_out", ".Lb_end", fill2⟩

def rolesAll : List Roles := [roles1, roles2]

/-- The registers of an assignment. -/
def Roles.regs (r : Roles) : List XReg := [r.a, r.e, r.src, r.exp, r.obs, r.st, r.res, r.tmp]

#guard rolesAll.all fun r => r.regs.Nodup
#guard roles1.regs.all fun x => !roles2.regs.contains x
#guard [roles1.retry, roles1.fail, roles1.done].all fun l =>
  ![roles2.retry, roles2.fail, roles2.done].contains l
#guard roles1.fill != roles2.fill

/-- The requests, at an assignment. -/
def loadR (r : Roles) (w : Width) (o : Order) : InlineSpec := .load w o r.a r.res
def storeR (r : Roles) (w : Width) (o : Order) : InlineSpec := .store w o r.a r.src
def exchangeR (r : Roles) (w : Width) (o : Order) : InlineSpec :=
  .exchange w o r.a r.src r.res r.st r.retry
def fetchOpR (r : Roles) (w : Width) (op : RmwOp) (o : Order) : InlineSpec :=
  .fetchOp w op o r.a r.src r.res r.tmp r.st r.retry
def casR (r : Roles) (w : Width) (weak : Bool) (s f : Order) : InlineSpec :=
  .compareExchange w weak s f r.a r.e r.src r.exp r.obs r.st r.res r.retry r.fail r.done

/-- How a test gets a block's code: from `inlineBlock`, or a mutation of it. -/
abbrev Coder := Path → InlineSpec → Kraken.AArch64.Program

/-- The code `inlineBlock` returns (no code if it refuses, which every check below then
rejects). -/
def real : Coder := fun p s =>
  match inlineBlock p s with
  | .ok b => b.prog
  | .error _ => []

/-- The access width's modulus. -/
def modW (w : Width) : Nat := 2 ^ (8 * w.bytes)

/-- `n`'s low `w` bytes, little-endian. -/
def bytesW (w : Width) (n : Nat) : List UInt8 := Int.toBytes w.bytes (n % modW w : Nat)

/-! ### The fixture generator

The only source of the directed tests' values. For each width: a distinct-byte value with the
top bit clear and one with it set (so a sign-extending load or a lost zero-extension shows), a
fetch-op old value that carries when the source is added and one that borrows when it is
subtracted, the one-byte mismatches of the compare-exchange, and the source and desired
values. Every byte of every value, at its width, is non-zero and distinct from the value's
other bytes. -/

/-- The value of little-endian bytes. -/
def ofBytes (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A width's fixtures. -/
structure Fixtures where
  /-- Distinct bytes, the top bit clear. -/
  clear : Nat
  /-- Distinct bytes, the top bit set. -/
  set : Nat
  /-- An old value that carries out of the width when the source is added. -/
  carry : Nat
  /-- An old value below the source, so that subtracting it borrows. -/
  borrow : Nat

/-- **The generator.** -/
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

/-- The source of a store, exchange or fetch-op: distinct bytes over all 64 bits, so garbage
above every narrower width. -/
def srcVal : Nat := ofBytes [0x34, 0xF0, 0xFE, 0xCA, 0xEF, 0xBE, 0xAD, 0xDE]

/-- A compare-exchange's desired value: likewise. -/
def desVal : Nat := ofBytes [0x88, 0x97, 0xA6, 0xB5, 0xC4, 0xD3, 0xE2, 0xF1]

/-- Second source and desired values, with the top bit of every width the other way round
from the first's. -/
def srcVal2 : Nat := ofBytes [0xB7, 0x6A, 0x5C, 0x4E, 0x3F, 0x2D, 0x1B, 0x79]
def desVal2 : Nat := ofBytes [0x4B, 0x58, 0x67, 0x71, 0x13, 0x25, 0x37, 0x49]

/-- The sources and the desired values. -/
def srcVals : List Nat := [srcVal, srcVal2]
def desVals : List Nat := [desVal, desVal2]

/-- The object's values: both top-bit states. -/
def objVals (w : Width) : List Nat := [(fx w).clear, (fx w).set]

/-- The fetch-ops' old values: both top-bit states, the carry and the borrow. -/
def olds (w : Width) : List Nat := objVals w ++ [(fx w).carry, (fx w).borrow]

/-- `v` with byte `i` replaced by a non-zero byte none of its bytes at the width has. -/
def changeByte (w : Width) (v i : Nat) : Nat :=
  let bs := bytesW w v
  let b := ([0xC3, 0x3C, 0x96, 0x69] : List UInt8).find? (!bs.contains ·) |>.getD 0xC3
  ofBytes (bs.set i b)

/-- The byte changes: each object value against itself with exactly one byte changed, at
every byte position of the width, both ways round. Every one but those at byte 0 agrees in the
low byte. -/
def byteChanges (w : Width) : List (Nat × Nat) :=
  (objVals w).flatMap fun v => (List.range w.bytes).flatMap fun i =>
    [(v, changeByte w v i), (changeByte w v i, v)]

/-- Each object value against itself with exactly one bit flipped: the top bit of each byte,
so the top bit of the width and of every narrower width, both ways round. -/
def bitFlips (w : Width) : List (Nat × Nat) :=
  (objVals w).flatMap fun v => (List.range w.bytes).flatMap fun i =>
    let f := v ^^^ 2 ^ (8 * i + 7)
    [(v, f), (f, v)]

/-- **The mismatches**: the byte changes and the bit flips. -/
def casMismatches (w : Width) : List (Nat × Nat) := byteChanges w ++ bitFlips w

/-- Every value the directed tests use, at the width. -/
def allVals (w : Width) : List Nat :=
  olds w ++ srcVals ++ desVals ++ (casMismatches w).flatMap fun (x, y) => [x, y]

/-- The value's bytes at the width are non-zero and pairwise distinct. -/
def distinctBytes (w : Width) (v : Nat) : Bool :=
  let bs := bytesW w v
  bs.all (· != 0) && bs.eraseDups.length == bs.length

/-- The top bit at the width. -/
def topBit (w : Width) (v : Nat) : Bool := (v % modW w) ≥ modW w / 2

/-- The byte positions where two values differ at the width. -/
def diffBytes (w : Width) (x y : Nat) : List Nat :=
  ((List.range w.bytes).zip ((bytesW w x).zip (bytesW w y))).filterMap fun (i, b, c) =>
    if b != c then some i else none

-- Every fixture has distinct non-zero bytes.
#guard Width.all.all fun w => (allVals w).all (distinctBytes w)
-- Both top-bit states appear at every width (the narrow ones above all), in the object values
-- and among the mismatches.
#guard Width.all.all fun w => !topBit w (fx w).clear && topBit w (fx w).set &&
  (casMismatches w).any (fun (x, _) => topBit w x) &&
  (casMismatches w).any (fun (x, _) => !topBit w x)
-- The carry carries and the borrow borrows.
#guard Width.all.all fun w =>
  (fx w).carry % modW w + srcVal % modW w ≥ modW w && (fx w).borrow < srcVal % modW w
-- The source and desired values differ from every object value in every byte, so a store or a
-- success shows in each byte.
#guard Width.all.all fun w => (olds w).all fun v =>
  (srcVals ++ desVals).all fun x => (diffBytes w v x).length == w.bytes
-- Each source and desired value has its top bit both ways round across the two.
#guard Width.all.all fun w => [srcVals, desVals].all fun vs =>
  vs.any (topBit w) && vs.any (!topBit w ·)
-- Each mismatch differs in exactly one byte, every position is covered, most agree in the low
-- byte.
#guard Width.all.all fun w =>
  (casMismatches w).all (fun (x, y) => (diffBytes w x y).length == 1) &&
    (List.range w.bytes).all fun i => (casMismatches w).any fun (x, y) => diffBytes w x y == [i]
#guard (casMismatches .b8).length == 64 &&
  (casMismatches .b8).any fun (x, y) => x % 256 == y % 256
-- At every width some mismatch differs in the width's top bit alone, and some in each byte's
-- top bit alone.
#guard Width.all.all fun w => (List.range w.bytes).all fun i =>
  (casMismatches w).any fun (x, y) => x ^^^ y == 2 ^ (8 * i + 7)
#guard Width.all.all fun w =>
  (casMismatches w).any fun (x, y) => x ^^^ y == modW w / 2

/-! ### The address generator

The contracts require the object naturally aligned and nothing of the expected slot's address,
so the generator gives the object at two aligned places, and the expected slot, at each width,
at an aligned, an odd and a `width - 1` offset past an aligned position: right after the
object (`adjLays`, the canaries around both), or apart from it with nothing mapped around it
(`farLays`). -/

/-- The objects' addresses: 16-byte aligned, so aligned at every width. -/
def objAddrs : List Nat := [0x1000, 0x5_3A40]

/-- The expected slot's offsets past an aligned position. -/
def slotOffsets (w : Width) : List Nat := [0, 1, w.bytes - 1].eraseDups

/-- A layout: the object's address and the expected slot's. -/
structure Lay where
  obj : Nat
  slot : Nat
  deriving Inhabited

/-- The slot right after the object. -/
def adjLays (w : Width) : List Lay :=
  objAddrs.flatMap fun A => (slotOffsets w).map fun o => ⟨A, A + w.bytes + o⟩

/-- The slot apart from the object, with nothing mapped around it. -/
def farLays (w : Width) : List Lay :=
  objAddrs.flatMap fun A => (slotOffsets w).map fun o => ⟨A, A + 0x1000 + o⟩

/-- A non-zero top byte, as a tagged pointer carries. -/
def slotTag : Nat := 0x5A * 2 ^ 56

/-- **Outside the contracts**: the far slots tagged, and a tagged slot naming, under Top Byte
Ignore, the object's own bytes. The contracts require the slot untagged (`SlotUntagged`); these
only show why (below). -/
def taggedLays (w : Width) : List Lay :=
  (farLays w).map (fun l => ⟨l.obj, slotTag + l.slot⟩) ++
    objAddrs.map fun A => ⟨A, slotTag + A⟩

-- The objects are aligned; above one byte, the slots are aligned and misaligned, at an odd
-- address too; a far slot is clear of the object and its canaries.
#guard objAddrs.all fun A => A % 16 == 0 && A < 2 ^ 56
#guard Width.all.all fun w => [adjLays w, farLays w].all fun ls =>
  ls.all (fun l => l.obj % w.bytes == 0) &&
    ls.any (fun l => l.slot % w.bytes == 0) &&
    (w.bytes == 1 || ls.any (fun l => l.slot % w.bytes != 0) && ls.any (fun l => l.slot % 2 == 1))
#guard Width.all.all fun w => (farLays w).all fun l => l.slot ≥ l.obj + w.bytes + 16
-- Every slot the checks use meets the contracts' `SlotUntagged`; every tagged one fails it.
#guard Width.all.all fun w => (adjLays w ++ farLays w).all fun l =>
  decide (SlotUntagged (BitVec.ofNat 64 l.slot) w.bytes)
#guard Width.all.all fun w => (taggedLays w).all fun l =>
  l.slot < 2 ^ 64 && !decide (SlotUntagged (BitVec.ofNat 64 l.slot) w.bytes)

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

/-- The object alone, at `A`, in canaries, holding `v`. -/
def objSlots (A : Nat) (w : Width) (v : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 A, bytesW w v)]

/-- How a one-object seed maps the object and sets the monitor. -/
structure Mode where
  /-- The object mapped alone, exactly its own bytes, so that any access past it faults
  (otherwise in canaries). -/
  exact : Bool := false
  /-- The monitor in Exclusive Access, marked at the object (otherwise Open), so that a block
  that does not clobber it must keep a live reservation. -/
  live : Bool := false

/-- The modes the one-object suites run: in canaries, exact, and with a live monitor. -/
def modes : List Mode := [{}, { exact := true }, { live := true }]

/-- A one-object seed: the base `a` at the object, the source `x`, the assignment's fill in the
written registers, in the mode `m`. -/
def objSeed (r : Roles) (A : Nat) (w : Width) (v x : Nat) (m : Mode := {}) : MachineData :=
  let s := seed [(r.a, UInt64.ofNat A), (r.src, UInt64.ofNat x), (r.exp, r.fill), (r.obs, r.fill),
    (r.st, r.fill), (r.res, r.fill), (r.tmp, r.fill)]
    (if m.exact then objSlots A w v else withCanaries (objSlots A w v))
  if m.live then { s with excl := .exclusiveAccess ⟨BitVec.ofNat 64 A, w.bytes, false, true⟩ }
  else s

/-- The canaries are intact, if there are any (not `exact`). -/
def objIntact (ex : Mode) (A : Nat) (w : Width) (v : Nat) (s : MachineData) : Bool :=
  ex.exact || canariesIntact (objSlots A w v) s

/-- Every one-object case: mode (every one of `modes` unless `exs` says otherwise), assignment,
object address, width, old value and source. -/
def objCases (vals : Width → List Nat) (k : Mode → Roles → Nat → Width → Nat → Nat → Bool)
    (exs : List Mode := modes) : Bool :=
  exs.all fun ex => rolesAll.all fun r => objAddrs.all fun A => Width.all.all fun w =>
    (vals w).all fun v => srcVals.all fun x => k ex r A w v x

/-- **A directed exit**: the run ends, the state passes `check`, and it agrees with the seed `s₀`
outside the request's declared clobbers (`A64AgreeParts.agrees`): every other register, `sp`,
the flags, the monitor and the UNKNOWN bytes unchanged. -/
def exitsAs (p : Path) (q : InlineSpec) (s₀ : MachineData)
    (res : Except String (MachineData × List Bool)) (check : MachineData → Bool) : Bool :=
  exitsWith res fun s => A64AgreeParts.agrees (q.clobbers p) s₀ s && check s

/-! ### Loads, stores and fences, on every path -/

/-- The load's exit: `dst` holds the object's value, memory is as it was. -/
def loadSuite (c : Coder) (exs : List Mode := modes) : Bool :=
  Path.all.all fun p => objCases (exs := exs) objVals fun ex r A w v x =>
    (Order.all.filter Order.loadOk).all fun o =>
      let s₀ := objSeed r A w v x ex
      exitsAs p (loadR r w o) s₀ (run (c p (loadR r w o)) s₀ []) fun s =>
        regIs s r.res v && s.dmem == s₀.dmem

/-- The store's exit: the object holds the source's low bytes. -/
def storeSuite (c : Coder) : Bool :=
  Path.all.all fun p => objCases objVals fun ex r A w v x =>
    (Order.all.filter Order.storeOk).all fun o =>
      let s₀ := objSeed r A w v x ex
      exitsAs p (storeR r w o) s₀ (run (c p (storeR r w o)) s₀ []) fun s =>
        readCell s (BitVec.ofNat 64 A) w.bytes == some (bytesW w x) && objIntact ex A w v s

#guard loadSuite real
#guard storeSuite real

-- A fence changes nothing.
#guard Path.all.all fun p => Order.all.all fun o =>
  let s₀ := objSeed roles1 objAddrs.head! .b4 (fx .b4).set srcVal
  exitsAs p (.fence o) s₀ (run (real p (.fence o)) s₀ []) fun s =>
    s.dmem == s₀.dmem && s.regs == s₀.regs

/-! ### `swp` and `ld<op>`, on the `lse` paths -/

/-- The exchange's exit: the object holds the source's low bytes, `res` the old value. -/
def exchangeSuite (c : Coder) : Bool :=
  lsePaths.all fun p => objCases objVals fun ex r A w v x => Order.all.all fun o =>
    let s₀ := objSeed r A w v x ex
    exitsAs p (exchangeR r w o) s₀ (run (c p (exchangeR r w o)) s₀ []) fun s =>
      readCell s (BitVec.ofNat 64 A) w.bytes == some (bytesW w x) &&
        regIs s r.res v && objIntact ex A w v s

/-- The fetch-ops with an LSE form. -/
def lseOps : List RmwOp := [.add, .sub, .and, .or, .xor]

/-- The fetch-op's run and exit: the object holds `op v src`, `res` the old value. -/
def fetchOpExit (c : Coder) (p : Path) (ex : Mode) (r : Roles) (A : Nat) (w : Width)
    (op : RmwOp) (o : Order) (v x : Nat) : Bool :=
  let s₀ := objSeed r A w v x ex
  exitsAs p (fetchOpR r w op o) s₀ (run (c p (fetchOpR r w op o)) s₀ []) fun s =>
    readCell s (BitVec.ofNat 64 A) w.bytes == some (bytesW w (opNat w op v x)) &&
      regIs s r.res v && objIntact ex A w v s

/-- Every fetch-op, both orders of `orders`, every case. -/
def fetchOpSuite (c : Coder) : Bool :=
  lsePaths.all fun p => objCases olds fun ex r A w v x => lseOps.all fun op =>
    orders.all fun o =>
      fetchOpExit c p ex r A w op o v x

#guard exchangeSuite real
#guard fetchOpSuite real

-- Every order, on one assignment and value.
#guard lsePaths.all fun p => Width.all.all fun w => lseOps.all fun op => Order.all.all fun o =>
  let A := objAddrs.head!
  fetchOpExit real p {} roles1 A w op o (fx w).set srcVal

/-! ### The compare-exchanges -/

/-- A compare-exchange's slots: the object holding `cur` and the slot holding `exp`. -/
def casSlots (l : Lay) (w : Width) (cur exp : Nat) : List (BitVec 64 × List UInt8) :=
  [(BitVec.ofNat 64 l.obj, bytesW w cur), (BitVec.ofNat 64 l.slot, bytesW w exp)]

/-- A compare-exchange's registers: `a` and `e` at the slots, `des` the desired value `d`, the
assignment's fill in the written registers. -/
def casRegs (r : Roles) (l : Lay) (d : Nat) : List (XReg × UInt64) :=
  [(r.a, UInt64.ofNat l.obj), (r.e, UInt64.ofNat l.slot), (r.src, UInt64.ofNat d),
    (r.exp, r.fill), (r.obs, r.fill), (r.st, r.fill), (r.res, r.fill)]

/-- The seed with the slot adjacent, both slots in canaries. -/
def casSeed (r : Roles) (l : Lay) (w : Width) (cur exp d : Nat) : MachineData :=
  seed (casRegs r l d) (withCanaries (casSlots l w cur exp))

/-- The exit a `CasResultWeak` row gives (`ok`, the flag): on success the object holds `d`'s
low bytes and the slot `exp`; otherwise both hold `cur`. `res` is the full flag and `obs` the
full zero-extended `cur`. -/
def casPost (r : Roles) (l : Lay) (w : Width) (cur exp d : Nat) (ok : Bool) (s : MachineData) :
    Bool :=
  readCell s (BitVec.ofNat 64 l.obj) w.bytes == some (bytesW w (if ok then d else cur)) &&
    readCell s (BitVec.ofNat 64 l.slot) w.bytes == some (bytesW w (if ok then exp else cur)) &&
    regIs s r.res (if ok then 1 else 0) && regIs s r.obs (cur % modW w)

/-- `casPost` with the canaries intact. -/
def casCheck (r : Roles) (l : Lay) (w : Width) (cur exp d : Nat) (ok : Bool) (s : MachineData) :
    Bool :=
  casPost r l w cur exp d ok s && canariesIntact (casSlots l w cur exp) s

/-- The legal order pairs. -/
def casPairs : List (Order × Order) :=
  (Order.all.flatMap fun s => Order.all.map fun f => (s, f)).filter fun (s, f) => Order.casOk s f

/-- The order pairs of the full product: plain and acquire-release. -/
def pairs : List (Order × Order) := [(.relaxed, .relaxed), (.seqCst, .seqCst)]

/-- The weak baseline `casLoop`'s runs at one case:
  * every mismatch, with no outcome (none is needed) and with one, which is left unused;
  * equal values and a failing store-exclusive, under both choices of its permission check:
    the spurious failure, the status 1;
  * equal values and a passing one, each desired value: the success, the status 0. -/
def casWeakBaseCase (c : Coder) (p : Path) (q : InlineSpec) (r : Roles) (l : Lay) (w : Width)
    (mism : List (Nat × Nat)) : Bool :=
  let code := c p q
  (mism.all fun (cur, exp) =>
    let s₀ := casSeed r l w cur exp desVal
    choices.all (fun h =>
      exitsAs p q s₀ (run code s₀ [] (choose := fun _ => h))
        (casCheck r l w cur exp desVal false)) &&
    match run code s₀ [true] with
    | .ok (t, [true]) =>
      A64AgreeParts.agrees (q.clobbers p) s₀ t && casCheck r l w cur exp desVal false t
    | _ => false) &&
  (objVals w).all fun v => choices.all fun h =>
    let s₀ := casSeed r l w v v desVal
    exitsAs p q s₀ (run code s₀ [false] (choose := fun _ => h))
        (fun t => casCheck r l w v v desVal false t && regIs t r.st 1) &&
      desVals.all fun d =>
        let s₁ := casSeed r l w v v d
        exitsAs p q s₁ (run code s₁ [true] (choose := fun _ => h))
          (fun t => casCheck r l w v v d true t && regIs t r.st 0)

/-- `casLse`'s runs at one case: every mismatch and the success with each desired value, under
both write-back choices of the failed `cas`. -/
def casLseCase (c : Coder) (p : Path) (q : InlineSpec) (r : Roles) (l : Lay) (w : Width)
    (mism : List (Nat × Nat)) : Bool :=
  let code := c p q
  choices.all fun h =>
    (mism.all fun (cur, exp) =>
      let s₀ := casSeed r l w cur exp desVal
      exitsAs p q s₀ (run code s₀ [] (choose := fun _ => h))
        (casCheck r l w cur exp desVal false)) &&
    (objVals w).all fun v => desVals.all fun d =>
      let s₀ := casSeed r l w v v d
      exitsAs p q s₀ (run code s₀ [] (choose := fun _ => h)) (casCheck r l w v v d true)

/-- The weak baseline `casLoop`, both assignments, every adjacent layout and width, both pairs
of `pairs`, every mismatch. -/
def casWeakBaseSuite (c : Coder) : Bool :=
  (Path.all.filter (!·.lse)).all fun p => rolesAll.all fun r => Width.all.all fun w =>
    (adjLays w).all fun l => pairs.all fun (so, fo) =>
      casWeakBaseCase c p (casR r w true so fo) r l w (casMismatches w)

/-- `casLse`, strong and weak requests, likewise. -/
def casLseSuite (c : Coder) : Bool :=
  lsePaths.all fun p => rolesAll.all fun r => Width.all.all fun w =>
    (adjLays w).all fun l => pairs.all fun (so, fo) => [false, true].all fun weak =>
      casLseCase c p (casR r w weak so fo) r l w (casMismatches w)

/-- The far-slot seed: the object in canaries, the slot apart with `k` of its bytes mapped. -/
def farSeed (r : Roles) (l : Lay) (w : Width) (cur exp k : Nat) : MachineData :=
  seed (casRegs r l desVal)
    (withCanaries (objSlots l.obj w cur) ++ [(BitVec.ofNat 64 l.slot, (bytesW w exp).take k)])

/-- The far-slot cases: a mismatch, with the top bit set, differing in the top byte; and the
equal values with the top bit set. -/
def farMismatch (w : Width) : Nat × Nat := ((fx w).set, changeByte w (fx w).set (w.bytes - 1))
def farEqual (w : Width) : Nat := (fx w).set

/-- The requests a path's far-slot runs make: the weak one, and on `lse` the strong one too
(the strong baseline loop is step 20.17's). -/
def farWeaks (p : Path) : List Bool := if p.lse then [false, true] else [true]

/-- With the slot apart and `k` of its bytes mapped: the mismatch (which loads and stores the
slot) and the success (which loads it), each with its seed. -/
def farRuns (c : Coder) (p : Path) (weak : Bool) (r : Roles) (l : Lay) (w : Width) (k : Nat)
    (so fo : Order := .seqCst) : List (MachineData × Except String (MachineData × List Bool)) :=
  let code := c p (casR r w weak so fo)
  let sm := farSeed r l w (farMismatch w).1 (farMismatch w).2 k
  let se := farSeed r l w (farEqual w) (farEqual w) k
  [(sm, run code sm []), (se, run code se (if p.lse then [] else [true]))]

/-- With only the slot's own bytes mapped, both runs end with the contract's exit, on every
path and request, both pairs of `pairs`, at every far layout (the slot aligned and not). -/
def casFarSuite (c : Coder) (lays : Width → List Lay := farLays) : Bool :=
  Path.all.all fun p => (farWeaks p).all fun weak => rolesAll.all fun r => Width.all.all fun w =>
    (lays w).all fun l => pairs.all fun (so, fo) =>
      let q := casR r w weak so fo
      match farRuns c p weak r l w w.bytes so fo with
      | [(sm, m), (se, e)] =>
        exitsAs p q sm m (casPost r l w (farMismatch w).1 (farMismatch w).2 desVal false) &&
          exitsAs p q se e (casPost r l w (farEqual w) (farEqual w) desVal true)
      | _ => false

#guard casWeakBaseSuite real
#guard casLseSuite real
#guard casFarSuite real

-- Every legal order pair, on one assignment, the first adjacent layout and a mismatch at the
-- top byte.
#guard Width.all.all fun w => casPairs.all fun (so, fo) =>
  let l := (adjLays w).head!
  casWeakBaseCase real base (casR roles1 w true so fo) roles1 l w [farMismatch w] &&
    [false, true].all fun weak =>
      casLseCase real lse (casR roles1 w weak so fo) roles1 l w [farMismatch w]
#guard casPairs.length == 14

-- The control: the same runs with the slot one byte short fault instead.
#guard [Width.b2, .b4, .b8].all fun w => Path.all.all fun p => (farWeaks p).all fun weak =>
  rolesAll.all fun r => (farLays w).all fun l => (farRuns real p weak r l w (w.bytes - 1)).all
    fun
    | (_, .error e) => e != Kraken.Effects.noOutcomeLeft && e != "out of fuel"
    | (_, .ok _) => false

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

/-- The expected-slot load as a load-exclusive of the same width. -/
def slotLdx : Coder := mutate fun
  | .compareExchange w _ _ _ _ e _ exp .., d => if d == ldrW w exp e then ldxW w false exp e else d
  | _, d => d

/-- The 8-byte fetch-and's `ldclr` at 4 bytes. -/
def fetchAnd32 : Coder := mutate fun
  | .fetchOp .b8 .and o a _ res tmp .., d =>
    let sfx := lseOrder (acq o) (rel o)
    if d == lseW .b8 .CLR sfx tmp res a then lseW .b4 .CLR sfx tmp res a else d
  | _, d => d

/-- The load's plain `ldr{b,h}`/`ldr w` sign-extending into the full register (`ldrsb`,
`ldrsh`, `ldrsw`). -/
def signExtend : Coder := mutate fun
  | .load w _ a dst, d =>
    if d == ldrW w dst a then
      match w with
      | .b1 => Emit.ins (.LDRSB (reg .W64 dst) (at0 a))
      | .b2 => Emit.ins (.LDRSH (reg .W64 dst) (at0 a))
      | .b4 => Emit.ins (.LDRSW (reg .W64 dst) (.addr (at0 a)))
      | .b8 => d
    else d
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

-- The sign-extending loads change the relaxed loads below 8 bytes, and fail the load checks:
-- the top-bit-set values extend with ones.
#guard [Width.b1, .b2, .b4].all fun w =>
  signExtend base (loadR roles1 w .relaxed) != real base (loadR roles1 w .relaxed)
#guard !loadSuite signExtend
-- Each fails on its own width: `ldrsb`, `ldrsh` and `ldrsw` each make some load wrong.
#guard [Width.b1, .b2, .b4].all fun w =>
  !(exitsWith (run (signExtend base (loadR roles2 w .relaxed))
    (objSeed roles2 objAddrs.head! w (fx w).set srcVal) []) fun s => regIs s roles2.res (fx w).set)
-- On the top-bit-clear value they agree with the real load: the set value is what catches
-- them.
#guard [Width.b1, .b2, .b4].all fun w =>
  exitsWith (run (signExtend base (loadR roles2 w .relaxed))
    (objSeed roles2 objAddrs.head! w (fx w).clear srcVal) []) fun s =>
      regIs s roles2.res (fx w).clear

-- The hard-coded `x21` passes under the first assignment (whose `e` is `x21`): only the
-- second catches it.
#guard Width.all.all fun w => (adjLays w).all fun l => (casMismatches w).all fun (cur, exp) =>
  exitsWith (run (hardX21 base (casR roles1 w true .seqCst .seqCst))
    (casSeed roles1 l w cur exp desVal) []) (casCheck roles1 l w cur exp desVal false)

-- The expected-slot load as a load-exclusive of the same width (which requires alignment):
-- it changes the blocks, passes on the aligned slots, and fails the checks on the misaligned
-- ones, on both paths.
#guard Width.all.all fun w => [base, lse].all fun p =>
  slotLdx p (casR roles1 w true .seqCst .seqCst) != real p (casR roles1 w true .seqCst .seqCst)
#guard Width.all.all fun w => (adjLays w).all fun l => l.slot % w.bytes != 0 ||
  casWeakBaseCase slotLdx base (casR roles1 w true .seqCst .seqCst) roles1 l w
    (casMismatches w)
#guard !casWeakBaseSuite slotLdx && !casLseSuite slotLdx && !casFarSuite slotLdx

/-- Replace each directive `d` of the real code by the directives `f s d`. -/
def mutateMany (f : InlineSpec → Directive → List Directive) : Coder := fun p s =>
  (real p s).flatMap (f s)

/-- The relaxed 4-byte load widened to 8 bytes, its excess bits then discarded (`mov w, w`). -/
def widenLoad : Coder := mutateMany fun
  | .load .b4 _ a dst, d =>
    if d == ldrW .b4 dst a then [ldrW .b8 dst a, movR .W32 dst dst] else [d]
  | _, d => [d]

-- It changes the block, passes with the object in canaries, and faults with the object mapped
-- exactly.
#guard widenLoad base (loadR roles1 .b4 .relaxed) != real base (loadR roles1 .b4 .relaxed)
#guard loadSuite widenLoad [{}, { live := true }]
#guard !loadSuite widenLoad

/-- The 4-byte compare-exchange's comparison ignoring bit 31: `eor res, obs, exp` then
`cmp wzr, res, lsl #1` (`res` is written later anyway). -/
def dropBit31 : Coder := mutateMany fun
  | .compareExchange .b4 _ _ _ _ _ _ exp obs _ res .., d =>
    if d == cmpW .b4 obs exp then
      [Emit.ins (.EOR_s (reg .W32 res) (reg .W32 obs) (sh exp)),
        Emit.ins (.SUBS_s (zr .W32) (zr .W32) ⟨reg .W32 res, 1, .LSL⟩)]
    else [d]
  | _, d => [d]

-- It changes the block on both paths, passes the byte changes, and fails the checks with the
-- bit flips, on both paths.
#guard [base, lse].all fun p =>
  dropBit31 p (casR roles1 .b4 true .seqCst .seqCst) !=
    real p (casR roles1 .b4 true .seqCst .seqCst)
#guard (adjLays .b4).all fun l => pairs.all fun (so, fo) =>
  casWeakBaseCase dropBit31 base (casR roles1 .b4 true so fo) roles1 l .b4 (byteChanges .b4) &&
    [false, true].all fun weak =>
      casLseCase dropBit31 lse (casR roles1 .b4 weak so fo) roles1 l .b4 (byteChanges .b4)
#guard !casWeakBaseSuite dropBit31 && !casLseSuite dropBit31

/-- The one-byte expected-slot load as a load-exclusive (`ldxrb`, which needs no alignment but
does not take a tagged address in Kraken). On the baseline, whose clobbers include the monitor,
it is within the contracts, whose slot is untagged; it shows the tagged slots differ. -/
def slotLdxByte : Coder := mutate fun
  | .compareExchange .b1 _ _ _ _ e _ exp .., d =>
    if d == ldrW .b1 exp e then ldxW .b1 false exp e else d
  | _, d => d

-- It changes the block on both paths. On the baseline, which clobbers the monitor, it passes
-- every check (every slot there is untagged); on `lse`, which does not, the clobber check
-- rejects it. At the tagged slots, where the real block runs, it faults.
#guard [base, lse].all fun p =>
  slotLdxByte p (casR roles1 .b1 true .seqCst .seqCst) !=
    real p (casR roles1 .b1 true .seqCst .seqCst)
#guard casWeakBaseSuite slotLdxByte && !casLseSuite slotLdxByte
#guard casFarSuite real taggedLays
-- On the baseline, where changing the monitor is allowed: at every untagged far slot it ends
-- with the contract's exit, and at every tagged one both runs stop with Kraken's
-- tagged-exclusive error and nothing else.
#guard (farLays .b1).all fun l => rolesAll.all fun r =>
  match farRuns slotLdxByte base true r l .b1 1 with
  | [(sm, m), (se, e)] =>
    let q := casR r .b1 true .seqCst .seqCst
    exitsAs base q sm m (casPost r l .b1 (farMismatch .b1).1 (farMismatch .b1).2 desVal false) &&
      exitsAs base q se e (casPost r l .b1 (farEqual .b1) (farEqual .b1) desVal true)
  | _ => false
#guard (taggedLays .b1).all fun l => rolesAll.all fun r =>
  (farRuns slotLdxByte base true r l .b1 1).all fun
    | (_, .error e) => e == exclusiveTaggedError
    | (_, .ok _) => false

-- Why the contracts need the slot untagged: with the slot at the object's address tagged,
-- Kraken keeps the two apart, so a mismatch leaves the object and gives the slot the object's
-- value, as for separate cells. On the hardware, under Top Byte Ignore, they are the same bytes.
#guard Width.all.all fun w => objAddrs.all fun A =>
  let l : Lay := ⟨A, slotTag + A⟩
  let (cur, exp) := farMismatch w
  exitsWith (run (real lse (casR roles1 w false .seqCst .seqCst))
    (farSeed roles1 l w cur exp w.bytes) []) (casPost roles1 l w cur exp desVal false)

/-- The relaxed 4-byte load and store post-indexed (`ldr w, [a], #4`, `str w, [a], #4`): the
right value and memory, but the base register moved. -/
def postAt (a : XReg) : AddrExpr :=
  { base := .low (.reg a) .W64, off := .imm { imm := .int64 4, index := some .Post } }
def postIndex : Coder := mutate fun
  | .load .b4 _ a dst, d =>
    if d == ldrW .b4 dst a then Emit.ins (.LDR (reg .W32 dst) (.addr (postAt a))) else d
  | .store .b4 _ a src, d =>
    if d == strW .b4 src a then Emit.ins (.STR (reg .W32 src) (postAt a)) else d
  | _, d => d

-- It changes both blocks, gives the right result and memory, and fails only the clobber
-- check: the base is not clobbered.
#guard postIndex base (loadR roles1 .b4 .relaxed) != real base (loadR roles1 .b4 .relaxed) &&
  postIndex base (storeR roles1 .b4 .relaxed) != real base (storeR roles1 .b4 .relaxed)
#guard modes.all fun ex =>
  let A := objAddrs.head!
  let v := (fx .b4).set
  let s₀ := objSeed roles1 A .b4 v srcVal ex
  exitsWith (run (postIndex base (loadR roles1 .b4 .relaxed)) s₀ []) (fun s =>
      regIs s roles1.res v && s.dmem == s₀.dmem &&
        !A64AgreeParts.agrees ((loadR roles1 .b4 .relaxed).clobbers base) s₀ s) &&
    exitsWith (run (postIndex base (storeR roles1 .b4 .relaxed)) s₀ []) (fun s =>
      readCell s (BitVec.ofNat 64 A) 4 == some (bytesW .b4 srcVal) &&
        !A64AgreeParts.agrees ((storeR roles1 .b4 .relaxed).clobbers base) s₀ s)
#guard !loadSuite postIndex && !storeSuite postIndex

/-- The strong one-byte compare-exchange's slot load at two bytes, then `uxtb`: right whenever
the byte past the slot is mapped. -/
def slotLdrh : Coder := mutateMany fun
  | .compareExchange .b1 false _ _ _ e _ exp .., d =>
    if d == ldrW .b1 exp e then [ldrW .b2 exp e, Emit.ins (.UBFM (reg .W32 exp) (reg .W32 exp) 0 7)]
    else [d]
  | _, d => [d]

-- It changes the strong block, passes the adjacent checks (the canary past the slot is mapped),
-- and fails the far-slot checks, which now run the strong request on `lse` too.
#guard slotLdrh lse (casR roles1 .b1 false .seqCst .seqCst) !=
  real lse (casR roles1 .b1 false .seqCst .seqCst)
#guard casLseSuite slotLdrh
#guard !casFarSuite slotLdrh

/-- `slotLdrh` at the relaxed pair only. -/
def slotLdrhRelaxed : Coder := mutateMany fun
  | .compareExchange .b1 false .relaxed .relaxed _ e _ exp .., d =>
    if d == ldrW .b1 exp e then [ldrW .b2 exp e, Emit.ins (.UBFM (reg .W32 exp) (reg .W32 exp) 0 7)]
    else [d]
  | _, d => [d]

-- It changes the relaxed strong block, passes the adjacent checks, and fails the far-slot
-- checks, which run the relaxed pair too.
#guard slotLdrhRelaxed lse (casR roles1 .b1 false .relaxed .relaxed) !=
  real lse (casR roles1 .b1 false .relaxed .relaxed)
#guard casLseSuite slotLdrhRelaxed
#guard !casFarSuite slotLdrhRelaxed

/-- A `clrex` before each load: right value and memory, but a live reservation lost. -/
def clrexLoad : Coder := fun p q =>
  match q with
  | .load .. => Emit.ins .CLREX :: real p q
  | _ => real p q

-- It changes every load, passes the load checks with the monitor open, and fails them with a
-- live monitor (a load does not clobber it).
#guard Path.all.all fun p =>
  clrexLoad p (loadR roles1 .b4 .relaxed) != real p (loadR roles1 .b4 .relaxed)
#guard loadSuite clrexLoad [{}, { exact := true }]
#guard !loadSuite clrexLoad

/-! ## The contracts are inhabited

For each contract shape, a concrete state meets the complete public precondition, and the
contract applied to it gives a run to the block's end with the postcondition. The requests use
`x20` for `a` and `x21` for `e`, at a 4-byte layout of the generator whose slot is misaligned
(an alignment premise on the slot would fail here), with the generator's values. -/

/-- The seeds' layout: the object aligned, the slot one byte past an aligned position. -/
def seedLay : Lay := (adjLays .b4)[1]!

#guard seedLay.obj % 4 == 0 && seedLay.slot % 4 != 0

/-- The object's value (the top bit set) and the expected slot's (clear). -/
def vA : BitVec 32 := BitVec.ofNat 32 (fx .b4).set
def vE : BitVec 32 := BitVec.ofNat 32 (fx .b4).clear

/-- Registers: `a` and `e` at the cells, `src`/`des` the generator's source. -/
def regs0 : Reg64s :=
  ((({} : Reg64s).setXReg .X20 (BitVec.ofNat 64 seedLay.obj)).setXReg .X21
    (BitVec.ofNat 64 seedLay.slot)).setXReg .X2 (BitVec.ofNat 64 srcVal)

/-- The object, a 4-byte cell holding `vA`. -/
def cellA : DataMem := (Int.toBytes 4 vA.toInt).At (BitVec.ofNat 64 seedLay.obj)

/-- The expected slot, a 4-byte cell holding `vE`. -/
def cellE : DataMem := (Int.toBytes 4 vE.toInt).At (BitVec.ofNat 64 seedLay.slot)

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
  have ho : seedLay.obj = 0x1000 := rfl
  have hs : seedLay.slot = 0x1005 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho, hs] at this
  omega

/-- The object's ghost: it holds `vA`, nothing else is framed. -/
def g1 : CellG .W32 := ⟨vA, Std.ExtHashMap.emp⟩

/-- The compare-exchange's ghost: the object holds `vA`, the slot `vE`. -/
def g2 : CasG .W32 := ⟨vA, vE, Std.ExtHashMap.emp⟩

theorem holds_seed1 : g1.Holds (xval seed1 .X20) seed1 :=
  ⟨by decide, by decide, by rw [g1, Std.ExtHashMap.sep_emp]; rfl⟩

theorem objOk_seed (s : MachineData) (hs : s.regs = regs0) (hu : s.unknownMem = ∅) :
    ObjOk .W32 (xval s .X20) s := by
  have : xval s .X20 = BitVec.ofNat 64 seedLay.obj := by rw [xval, hs]; rfl
  refine ⟨by rw [this]; decide, by rw [this]; decide, fun i _ => ?_⟩
  simp [hu]

theorem holdsX_seed1 : g1.HoldsX (xval seed1 .X20) seed1 :=
  ⟨objOk_seed seed1 rfl rfl, holds_seed1.2.2⟩

theorem holds_seed2 : g2.Holds (xval seed2 .X20) (xval seed2 .X21) seed2 :=
  ⟨objOk_seed seed2 rfl rfl,
    by rw [show xval seed2 .X21 = BitVec.ofNat 64 seedLay.slot from rfl]; decide, by
    rw [g2, Std.ExtHashMap.sep_emp]
    exact ⟨cellA, cellE, rfl, cells_disjoint, rfl, rfl⟩⟩

/-! ### One accepted request per shape, and its contract applied to the seed -/

section

variable [PACFunction]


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

end

-- The checked constructor accepts the requests (so the ties apply).
#guard (inlineBlock base (casR roles1 .b4 true .seqCst .acquire)).toBool
#guard (inlineBlock lse (casR roles1 .b4 false .seqCst .acquire)).toBool
#guard (inlineBlock lse (.fetchOp .b4 .sub .seqCst .X20 .X2 .X0 .X8 .X5 lr)).toBool

end A64AtomicSpecTests
