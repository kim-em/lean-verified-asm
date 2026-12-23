/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Trace

/-!
# The frame code's states, instruction by instruction

Milestone 20, step 20.14d: the per-state facts of the prologue and the epilogue, which
`FnSegments` (step 20.14b) leaves at `ProState` and `EpiState` (aligned, at one of the phase's
addresses).

**The ghosts** (`AArch64Asm.Frame.Ghost`: `ProOp`, `ProGhost`, `Geometry.proGhost`, `EpiOp`,
`EpiGhost`, `Geometry.epiGhost`) say what the frame code has done after its first `k` executed
instructions; here are their positions' values (`SpAt.value`, `X16.value`) and what each state
then holds: the prologue's (`ProAt`) and the epilogue's (`EpiAt`).

Over the activation's trace (`ProStateAt`, `EpiStateAt`, `FnStates`; milestone 21, step 21.8a,
for signed frames): the entry before the signing (`paciasp`); the prologue's states from the
signed entry, whose `x30` is the link-register value `lr`; the epilogue's with `lr` (`x30 = lr`
at its end); after `autiasp`, `x30 = ra`; and the return.
-/

open Kraken (Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The values of the ghosts' positions -/

namespace SpAt

/-- The value of `sp` there. -/
def value (g : Geometry) (E : BitVec 64) : SpAt → BitVec 64
  | .depth d => below E d
  | .body => g.bodySp E

end SpAt

/-- Its value. -/
def X16.value (E : BitVec 64) : X16 → BitVec 64
  | .const n => .ofNat 64 n
  | .below d => Frame.below E d

/-! ## The prologue's states -/

/-- **Registers `l` (each `(r, k)`: `r` at `E − k`), the first `j` stored**: those hold `v r`,
the others are owned. -/
def storedPart (v : XReg → UInt64) (E : BitVec 64) (l : List (XReg × Nat)) (j : Nat) :
    Mem 64 → Prop :=
  sepAll ((l.take j).map (fun x => Cell (v x.1) (below E x.2)) ++
    (l.drop j).map (fun x => Owned 8 (below E x.2)))

namespace Geometry

variable (g : Geometry)

/-- The saved registers' slots, as `(register, k)`. -/
def saveRegs : List (XReg × Nat) := g.saveSlots.map fun x => (x.1.xreg, x.2)

/-- The general-purpose save area's slots, as `(register, k)`. -/
def gpSlots : List (XReg × Nat) := g.gpRegs.map fun x => (x.1, x.2.1)

/-- **The record, stored or not**: `RecordCell` once stored, its two cells owned before. -/
def RecordPart (stored : Bool) (x29 : UInt64) (ra : Int64) (E : BitVec 64) : Mem 64 → Prop :=
  if stored then g.RecordCell x29 ra E else
    match g.recordFromE with
    | some r => Owned 8 (below E r) ⋆ Owned 8 (below E r + 8)
    | none => emp

end Geometry

/-- **The frame's own parts after the prologue's ghost `g`**, for a function entered in `t`:
the general-purpose save-area registers, the saved registers and the record stored so far hold
their entry values (`ra` for the record's second cell), the rest owned; the padding and the
realignment gap owned. At the entry the frame is owned (`FrameOwned`); at the end, it is
`FrameParts`. -/
def ProParts (cfg : FrameConfig) (ra : Int64) (t : MachineData) (g : ProGhost) :
    Mem 64 → Prop :=
  let G := geometry cfg
  let E := t.regs.SP.toBitVec
  storedPart t.regs.getXReg E G.gpSlots g.gps ⋆ storedPart t.regs.getXReg E G.saveRegs g.saves ⋆
    G.RecordPart g.record t.regs.X29 ra E ⋆ Owned G.padSize (below E (G.P - G.recordSize)) ⋆
    Owned (G.gap E.toNat) (G.bodySp E + .ofNat 64 G.A_b)

/-- **The frame's cells the prologue has stored after the ghost `g`**, for a function entered
in `t`: the general-purpose save-area registers and the saved registers stored so far, each its
entry value, and the record once stored (the caller's `x29`, then `ra`). -/
def ProStored (cfg : FrameConfig) (ra : Int64) (t : MachineData) (g : ProGhost) :
    Mem 64 → Prop :=
  let G := geometry cfg
  let E := t.regs.SP.toBitVec
  sepAll ((G.gpSlots.take g.gps).map fun x => Cell (t.regs.getXReg x.1) (below E x.2)) ⋆
    sepAll ((G.saveRegs.take g.saves).map fun x => Cell (t.regs.getXReg x.1) (below E x.2)) ⋆
    (if g.record then G.RecordCell t.regs.X29 ra E else emp)

/-- **The prologue's state after the ghost `g`**, for a function entered in `t`: the flags, the
system registers, the exclusive monitor and the UNKNOWN bytes as on entry; `sp` where the ghost
says; `x29` the caller's until `add x29, sp, #0`, then where it set it; every register but
`x16` and `x29` as on entry; and memory the frame's parts as the ghost says, the body area
(owned), the callees' reservation and the rest `R`. `x16` is the frame code's scratch. -/
def ProDesc (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (g : ProGhost) (s : MachineData) : Prop :=
  let G := geometry cfg
  let E := t.regs.SP.toBitVec
  s.status = t.status ∧ s.pauth = t.pauth ∧ s.tpidrEL0 = t.tpidrEL0 ∧ s.excl = t.excl ∧
  s.unknownMem = t.unknownMem ∧
  s.regs.SP.toBitVec = g.sp.value G E ∧
  s.regs.X29.toBitVec = g.fp.elim t.regs.X29.toBitVec (SpAt.value G E) ∧
  (∀ r, r ≠ .X16 → r ≠ .X29 → s.regs.getXReg r = t.regs.getXReg r) ∧
  (s.dmem =⋆ ProParts cfg ra t g ⋆ Owned G.A_b (G.bodyAddr E) ⋆ Reserve e (G.bodySp E) ⋆ R)

/-- **The prologue's state after its first `k` executed instructions** (`proGhost k`), for a
function entered in `t` with `AAPCS64.Call (stackNeed c.cfg e t) R ra t`. -/
def ProAt (c : CheckedFrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (k : Nat) (s : MachineData) : Prop :=
  ProDesc c.cfg e R ra t ((geometry c.cfg).proGhost k) s

/-! ## The epilogue's states -/

/-- **The epilogue's state after the ghost `g`**, from the exit state `s` of a function entered
in `t`: memory, the flags, the system registers and the exclusive monitor as at `s`; `sp` where
the ghost says; each saved register reloaded so far (`reloadedRegs`) its entry value; once the
record is reloaded, `x29` the caller's and `x30` the return address; every other register but
`x16` as at `s`. Every cell not yet reloaded still holds its saved value, since memory is as at
`s` (`EpiAt.unwindCells`). -/
def EpiDesc (cfg : FrameConfig) (ra : Int64) (t s : MachineData) (g : EpiGhost)
    (u : MachineData) : Prop :=
  let G := geometry cfg
  memory u = memory s ∧ u.status = s.status ∧ u.pauth = s.pauth ∧ u.tpidrEL0 = s.tpidrEL0 ∧
  u.excl = s.excl ∧
  u.regs.SP.toBitVec = g.sp.value G t.regs.SP.toBitVec ∧
  (∀ r ∈ G.reloadedRegs g.reloads, u.regs.getXReg r.xreg = t.regs.getXReg r.xreg) ∧
  (g.popped = true → u.regs.X29 = t.regs.X29 ∧ u.regs.X30.toBitVec = ra.toBitVec) ∧
  (∀ r, r ≠ .X16 → (∀ c ∈ G.reloadedRegs g.reloads, r ≠ c.xreg) →
    (g.popped = true → r ≠ .X29 ∧ r ≠ .X30) → u.regs.getXReg r = s.regs.getXReg r)

/-- **The epilogue's state after its first `k` instructions** (`epiGhost k`), from the exit
state `s`. -/
def EpiAt (c : CheckedFrameConfig) (ra : Int64) (t s : MachineData) (k : Nat)
    (u : MachineData) : Prop :=
  EpiDesc c.cfg ra t s ((geometry c.cfg).epiGhost k) u

/-! ## Over the activation's trace -/

/-- **A prologue state with its description**, for a function entered in `t` with return address
`ra`: with `pacRet`, the entry, before the signing (`paciasp`, `sign`); or, after the signing,
after `n` executed instructions of the prologue, before its end, at the `n`-th's index (`proPc`,
past the signing), in `ProAt n` entered in the signed entry: with `pacRet`, the entry with `x30`
the link-register value `lr` (`Pac.signState`); without it, the entry itself. -/
def ProStateAt [PACFunction] (c : CheckedFrameConfig) (W : Code) [Layout W] (start e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) (u : MachineState) : Prop :=
  let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
  (0 < (sign c).prog.length ∧ u.pc = W.toExecutable.addrOf start ∧ u.data = t) ∨
    ∃ n < enterSteps c, u.pc = W.toExecutable.addrOf (start + (sign c).prog.length + proPc c n) ∧
      ProAt c e R lr (if c.cfg.pacRet.isSome then { t with regs := t.regs.setXReg .X30 lr.toBitVec }
        else t) n u.data

/-- **An epilogue state with its description**, at exit `j` entered in `s`, for a function entered
in `t` with return address `ra`: at the epilogue's index `k` (its first return instruction
included), in `EpiAt k` with the link-register value `lr` (so `x30 = lr` and `sp` at the entry's
at its end); with `pacRet = some .adjacent`, after `autiasp`, at the `ret`, with `x30 = ra`; or
the return, with the data after the authentication (`Pac.retState`: `x30 = ra` after `autiasp`,
the end's otherwise). -/
def EpiStateAt [PACFunction] (c : CheckedFrameConfig) (W : Code) [Layout W] (start j : Nat)
    (ra : Int64) (t s : MachineData) (u : MachineState) : Prop :=
  let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
  let L := (leave c).prog.length
  (∃ k ≤ L, u.pc = W.toExecutable.addrOf (start + headLen c + j + k) ∧ EpiAt c lr t s k u.data) ∨
    (c.cfg.pacRet = some .adjacent ∧
      u.pc = W.toExecutable.addrOf (start + headLen c + j + L + 1) ∧
      ∃ v, EpiAt c lr t s L v ∧ u.data = { v with regs := v.regs.setXReg .X30 ra.toBitVec }) ∨
    (Returned ra t.regs.SP.toBitVec u ∧ ∃ v, EpiAt c lr t s L v ∧
      u.data = if c.cfg.pacRet = some .adjacent then
        { v with regs := v.regs.setXReg .X30 ra.toBitVec } else v)

/-- **The activation's trace decomposition with its frame states**: `FnSegments`
(`FnSegmentsBy` at `ProState` and `EpiState`), with each prologue state's and each epilogue
state's description besides (`FnSegments.states`). -/
def FnStates [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start : Nat) (Rs : SymbolResolver) (X : Executable) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (t : MachineData)
    (I : MachineState → Prop) (Jb : MachineData → MachineState → Prop) : Prop :=
  FnSegmentsBy c parts W start Rs X e R R' ra Q t I Jb
    (fun u => ProState c W start u ∧ ProStateAt c W start e R ra t u)
    (fun j s u => EpiState c W start j ra t.regs.SP.toBitVec u ∧
      EpiStateAt c W start j ra t s u)

end AArch64Asm.Frame
