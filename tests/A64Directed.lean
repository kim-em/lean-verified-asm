/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Step

/-!
# Directed runs of AArch64 atomic code (milestone 20, step 20.14)

Helpers that run a program in Kraken's executable semantics from a seeded state, with the
outcome of each labelled store-exclusive (`Effects.exclusive_pass`) taken from a list, and check
where it ends. The atomic block tests of 20.16–20.18 build on them.

* `seed`: a state from register values and byte runs in `dmem`; `withCanaries` puts a canary
  byte at each of the eight addresses either side of each slot that is not in any slot's
  payload (`canaryAddrs`), so adjacent slots keep their values, and `canariesIntact` checks
  they are still there.
* `run`: `Executable.evalWith`'s loop with fuel, so that a wrong loop cannot hang the suite:
  the program at Kraken's synthetic layout (`Program.fakeLayout`), from its start until its end,
  linked against no symbol (`SymbolResolver.empty`) and with no PAC algorithm
  (`PACFunction.unimplemented`), each `exclusive_pass` taking the head of `outs`
  (`Effects.runWith`), and every other choice resolved by `choose` of the state (by default
  `evalWith`'s hash of the registers). A constant
  `choose` of `0` or `-1` runs both branches of an unlabelled choice, such as a failed
  compare-and-swap's write-back (`writeFailedCAS`) or a failing store-exclusive's access check.
* `exitsWith`: the run reached the end with every outcome used, and the check holds there;
  `needsOutcome`: it needed one more `exclusive_pass` outcome (`Effects.noOutcomeLeft`).

The self-tests run the instructions of `AArch64Asm.Step`'s atomic section: a retry loop with one
and with three outcomes, and with none; `clrex; stxr` from a matching reservation, which fails
without consuming an outcome, against the `stxr` alone, which consumes one; `cas` matching and
not, under both constant choices, and at exactly its fuel; and `ldxp; stxp` on a 16-byte slot.
-/

namespace A64Directed

open Kraken.AArch64

/-! ## Helpers -/

/-- A seeded state: `x` register values, `sp`, and byte runs in `dmem`. -/
def seed (regs : List (XReg × UInt64)) (mem : List (BitVec 64 × List UInt8))
    (sp : UInt64 := 0) : MachineData :=
  { regs := { regs.foldl (fun rs (r, v) => rs.setXReg r v.toBitVec) ({} : Reg64s) with SP := sp }
    dmem := mem.foldl (fun m (a, bs) => m.union (bs.At a)) ∅ }

/-- The canary byte. -/
def canaryByte : UInt8 := 0xA5

/-- The addresses of every slot's payload. -/
def payloadAddrs (slots : List (BitVec 64 × List UInt8)) : List (BitVec 64) :=
  slots.flatMap fun (a, bs) => (List.range bs.length).map fun i => a + BitVec.ofNat 64 i

/-- The canary addresses: the eight bytes before and after each slot, except any byte of any
slot's payload, so that adjacent slots keep their values. -/
def canaryAddrs (slots : List (BitVec 64 × List UInt8)) : List (BitVec 64) :=
  let payload := payloadAddrs slots
  let around := slots.flatMap fun (a, bs) =>
    (List.range 8).map (fun i => a - 8#64 + BitVec.ofNat 64 i) ++
      (List.range 8).map (fun i => a + BitVec.ofNat 64 (bs.length + i))
  (around.filter fun x => !payload.contains x).eraseDups

/-- The slots, with a canary byte at each of their canary addresses (`canaryAddrs`). -/
def withCanaries (slots : List (BitVec 64 × List UInt8)) : List (BitVec 64 × List UInt8) :=
  (canaryAddrs slots).map (fun x => (x, [canaryByte])) ++ slots

/-- The canaries around every slot are as `withCanaries` left them. -/
def canariesIntact (slots : List (BitVec 64 × List UInt8)) (s : MachineData) : Bool :=
  (canaryAddrs slots).all fun x => Mem.loadBytes s.dmem x 1 == some [canaryByte]

/-- The `n` known bytes at `A`. -/
def readCell (s : MachineData) (A : BitVec 64) (n : Nat) : Option (List UInt8) :=
  Mem.loadBytes s.dmem A n

/- The runs execute no pointer-authentication instruction, and their code refers to no symbol. -/
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

/-- `run`'s loop: step until the pc is `stop`, with at most `fuel` steps. A run that reaches
`stop` in exactly `fuel` steps succeeds. -/
def runFrom (e : Executable) (stop : Int64) (choose : MachineState → UInt64) :
    Nat → MachineState → List Bool → Except String (MachineData × List Bool)
  | fuel, st, outs =>
    if st.pc == stop then .ok (st.data, outs) else
      match fuel with
      | 0 => .error "out of fuel"
      | fuel + 1 => do
        let (st', outs') ← (Executable.step e st .done).runWith (choose st) outs
        runFrom e stop choose fuel st' outs'

/-- Run `p` at `Program.fakeLayout` from its start until its end: the final state and the
outcomes left, or Kraken's error. -/
def run (p : Program) (s : MachineData) (outs : List Bool) (fuel : Nat := 10000)
    (choose : MachineState → UInt64 := fun st => hash st.data.regs) :
    Except String (MachineData × List Bool) :=
  let e := Program.fakeLayout p
  runFrom e (e.addrOf p.length) choose fuel ⟨s, e.startAddr⟩ outs

/-- The run reached the end with every outcome used, and `check` holds there. -/
def exitsWith (r : Except String (MachineData × List Bool)) (check : MachineData → Bool) : Bool :=
  match r with
  | .ok (s, []) => check s
  | _ => false

/-- The run needed one more `exclusive_pass` outcome. -/
def needsOutcome (r : Except String (MachineData × List Bool)) : Bool :=
  match r with
  | .error e => e == Kraken.Effects.noOutcomeLeft
  | .ok _ => false

/-! ## Self-tests -/

/-- `w r`, `x r`, `[r]`. -/
abbrev w (r : XReg) : RegOrZr .W32 := .low (.reg r) .W32
abbrev x (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
abbrev at_ (r : XReg) : BaseAddrExpr := ⟨.low (.reg r) .W64⟩

-- Adjacent byte slots keep their payloads, and their canaries are intact before any run.
#guard
  let slots : List (BitVec 64 × List UInt8) := [(0x1000#64, [7]), (0x1001#64, [9])]
  let s := seed [] (withCanaries slots)
  Mem.loadBytes s.dmem 0x1000#64 2 == some [7, 9] && canariesIntact slots s &&
    Mem.loadBytes s.dmem 0x0fff#64 1 == some [canaryByte] &&
    Mem.loadBytes s.dmem 0x1002#64 1 == some [canaryByte]

/-- `retry: ldxr w1, [x0]; add w1, w1, w2; stxr w3, w1, [x0]; cbnz w3, retry`. -/
def retryLoop : Program :=
  [.label "retry",
   .instr ⟨.W32, .LDXR (w .X1) (at_ .X0)⟩,
   .instr ⟨.W32, .ADD_s (w .X1) (w .X1) (w .X2 : ShiftRegExpr .W32)⟩,
   .instr ⟨.W32, .STXR (w .X3) (w .X1) (at_ .X0)⟩,
   .instr ⟨.W32, .CBNZ (w .X3) (.label "retry")⟩]

/-- A 4-byte cell at `0x1000` holding 7, with canaries, and `w2 = 5`. -/
def cell4 : List (BitVec 64 × List UInt8) := [(0x1000#64, Int.toBytes 4 7)]
def loopSeed : MachineData := seed [(.X0, 0x1000), (.X2, 5)] (withCanaries cell4)

/-- The loop's exit: the cell holds 12, `w3 = 0`, the canaries are intact. -/
def loopExit (s : MachineData) : Bool :=
  readCell s 0x1000#64 4 == some (Int.toBytes 4 12) && s.regs.X3 == 0 && canariesIntact cell4 s

-- One outcome, a pass: one store.
#guard exitsWith (run retryLoop loopSeed [true]) loopExit
-- Two failures, then a pass: the same exit, every outcome consumed.
#guard exitsWith (run retryLoop loopSeed [false, false, true]) loopExit
-- With no outcome, the store-exclusive cannot run.
#guard needsOutcome (run retryLoop loopSeed [])
-- Two failures and no more outcomes.
#guard needsOutcome (run retryLoop loopSeed [false, false])

/-- `clrex; stxr w3, w1, [x0]`, from a state holding the reservation the `stxr` matches:
`clrex` opens the monitor, so the store-exclusive fails with no label, whatever the choice:
status 1, memory unchanged, and the outcome list untouched. -/
def clrexStxr : Program :=
  [.instr ⟨.W64, .CLREX⟩, .instr ⟨.W32, .STXR (w .X3) (w .X1) (at_ .X0)⟩]

/-- The `stxr` alone, the control. -/
def stxrAlone : Program := [.instr ⟨.W32, .STXR (w .X3) (w .X1) (at_ .X0)⟩]

def clrexSeed : MachineData :=
  { seed [(.X0, 0x1000), (.X1, 99), (.X3, 7)] (withCanaries cell4) with
    excl := .exclusiveAccess ⟨0x1000#64, 4, false, (at_ .X0).tagChecked⟩ }

#guard [0, (-1 : UInt64)].all fun h =>
  match run clrexStxr clrexSeed [true, false] (choose := fun _ => h) with
  | .ok (s, outs) => outs == [true, false] && s.regs.X3 == 1 && s.dmem == clrexSeed.dmem
  | .error _ => false

-- The control: without the `clrex`, the reservation matches, so the `stxr` consumes an
-- outcome, and with `true` it stores `w1` with status 0.
#guard [0, (-1 : UInt64)].all fun h =>
  match run stxrAlone clrexSeed [true, false] (choose := fun _ => h) with
  | .ok (s, outs) => outs == [false] && s.regs.X3 == 0 &&
      readCell s 0x1000#64 4 == some (Int.toBytes 4 99) && canariesIntact cell4 s
  | .error _ => false

/-- `cas w1, w2, [x0]`. -/
def casProg : Program := [.instr ⟨.W32, .CAS .plain (w .X1) (w .X2) (at_ .X0)⟩]

-- It matches: the cell takes `w2`, `w1` the old value, under both choices.
#guard [0, (-1 : UInt64)].all fun h =>
  exitsWith (run casProg (seed [(.X0, 0x1000), (.X1, 7), (.X2, 9)] (withCanaries cell4)) []
      (choose := fun _ => h)) fun s =>
    readCell s 0x1000#64 4 == some (Int.toBytes 4 9) && s.regs.X1 == 7 && canariesIntact cell4 s

-- A run that stops in exactly its fuel succeeds.
#guard exitsWith (run casProg (seed [(.X0, 0x1000), (.X1, 7), (.X2, 9)] (withCanaries cell4)) []
    (fuel := 1)) fun s => readCell s 0x1000#64 4 == some (Int.toBytes 4 9)
-- With no fuel it does not start.
#guard match run casProg (seed [(.X0, 0x1000)] (withCanaries cell4)) [] (fuel := 0) with
  | .error e => e == "out of fuel"
  | .ok _ => false

-- It does not: the cell is unchanged whether or not the old value is written back, and `w1`
-- holds it.
#guard [0, (-1 : UInt64)].all fun h =>
  let s₀ := seed [(.X0, 0x1000), (.X1, 8), (.X2, 9)] (withCanaries cell4)
  exitsWith (run casProg s₀ [] (choose := fun _ => h)) fun s =>
    s.dmem == s₀.dmem && s.regs.X1 == 7

/-- `ldxp x1, x2, [x0]; stxp w3, x4, x5, [x0]` on a 16-byte slot. -/
def pairProg : Program :=
  [.instr ⟨.W64, .LDXP (x .X1) (x .X2) (at_ .X0)⟩,
   .instr ⟨.W64, .STXP (w .X3) (x .X4) (x .X5) (at_ .X0)⟩]

def pairBytes : List UInt8 := (List.range 16).map fun i => UInt8.ofNat (i + 1)
def cell16 : List (BitVec 64 × List UInt8) := [(0x2000#64, pairBytes)]
def pairSeed : MachineData :=
  seed [(.X0, 0x2000), (.X4, 0x1111111111111111), (.X5, 0x2222222222222222)]
    (withCanaries cell16)

-- The halves are `ldxp`'s (`Interp.ldxp`: the low 64 bits of the 16 bytes, then the high), and
-- the store puts `x4` at the lower address, `x5` above it, with the canaries intact.
#guard exitsWith (run pairProg pairSeed [true]) fun s =>
  let v : BitVec 128 := BitVec.ofInt 128 (Int.ofBytes pairBytes)
  s.regs.X1.toBitVec == v.extractLsb' 0 64 && s.regs.X2.toBitVec == v.extractLsb' 64 64 &&
    s.regs.X3 == 0 &&
    readCell s 0x2000#64 16 ==
      some (Int.toBytes 8 0x1111111111111111 ++ Int.toBytes 8 0x2222222222222222) &&
    canariesIntact cell16 s

-- A failed `stxp` stores nothing.
#guard exitsWith (run pairProg pairSeed [false]) fun s =>
  s.regs.X3 == 1 && s.dmem == pairSeed.dmem

end A64Directed
