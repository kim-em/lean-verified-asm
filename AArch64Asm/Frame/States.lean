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

**The ghosts.** Each instruction of the frame code has an abstract effect (`ProOp`, `EpiOp`):
how it moves `sp`, whether it sets or restores `x29`, which slots it stores or reloads. The op
lists (`Geometry.proOps`, `Geometry.epiOps`) follow `enterFrag` and `leaveFrag` step by step, one
op per executed instruction, and their folds over the first `k` ops (`Geometry.proGhost`,
`Geometry.epiGhost`) say what the phase has done after its first `k` executed instructions. The
epilogue is straight-line code; the prologue is too but for the probe loop (milestone 21, step
21.3), whose ops are unrolled, one iteration after another (`iterOps`), and whose executed
instructions' indices are `Geometry.proPcs`:
* **the prologue** (`ProGhost`): where `sp` is (`SpAt`: `E − d`, or the realigned body's `B`),
  where `x29` was set to, whether the record is stored, and how many saved registers
  (`saveSlots` order) and general-purpose save-area registers (`gpRegs` order) are stored;
* **the epilogue** (`EpiGhost`): where `sp` is, how many reload instructions have run (the
  pairs of `saveSlots` from the top, `reloadedRegs`), and whether the record is reloaded.

The ghosts are computable, so for a concrete configuration each index's ghost evaluates by
`decide`.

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

/-! ## Where `sp` is -/

/-- **Where `sp` is**, from the entry `sp` `E`: `E − d`, or the body's `sp` `B` (`bodySp`). The
latter is where a realigned frame's `sp` is after the realignment's `and`, and at its
epilogue's start; in the static shapes `B = E − N`, so their ghosts stay at `depth`. -/
inductive SpAt where
  | depth (d : Nat)
  | body
  deriving DecidableEq, Repr, Inhabited

namespace SpAt

/-- The value of `sp` there. -/
def value (g : Geometry) (E : BitVec 64) : SpAt → BitVec 64
  | .depth d => below E d
  | .body => g.bodySp E

/-- `sp` moved down by `n`. -/
def down (n : Nat) : SpAt → SpAt
  | .depth d => .depth (d + n)
  | .body => .body

/-- `sp` moved up by `n`. -/
def up (n : Nat) : SpAt → SpAt
  | .depth d => .depth (d - n)
  | .body => .body

end SpAt

/-- **What the frame code's scratch register `x16` holds**, from the entry `sp` `E`: a constant
(the partial values of a `movz`/`movk` sequence), or `E − d` (the realignment's `sp − n`). -/
inductive X16 where
  | const (n : Nat)
  | below (d : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Its value. -/
def X16.value (E : BitVec 64) : X16 → BitVec 64
  | .const n => .ofNat 64 n
  | .below d => Frame.below E d

/-- The values `movInto r n` leaves in `r`, one per instruction: the halfwords put so far
(`Adjust.movValue` of a prefix of `Adjust.movParts n`). -/
def movScratch (n : Nat) : List X16 :=
  (List.range (Adjust.movParts n).length).map fun j =>
    .const (Adjust.movValue ((Adjust.movParts n).take (j + 1)))

/-! ## The prologue -/

/-- **What one instruction of the prologue does.** -/
inductive ProOp where
  /-- `stp x29, x30, [sp, #-n]!`: the record stored, `sp` down by `n`. -/
  | push (n : Nat)
  /-- One `sub sp, sp, …` instruction: `sp` down by `n`. -/
  | down (n : Nat)
  /-- An instruction that writes only `x16` (`movz`/`movk x16`, `sub x16, …`), with what it
  leaves there. -/
  | scratch (v : X16)
  /-- `add x29, sp, #0`. -/
  | setFp
  /-- `and sp, x16, #-2^k`: `sp` at the realigned body's `B`. -/
  | realign
  /-- `stp`/`str` of the next `m` saved registers. -/
  | saves (m : Nat)
  /-- `stp`/`str` of the next `m` registers of the general-purpose save area. -/
  | gps (m : Nat)
  /-- `ldr xzr, [sp]`, a probe: nothing changes. -/
  | probe
  /-- The probe loop's `cbnz x16`: nothing changes but `pc`. -/
  | branch
  deriving DecidableEq, Repr, Inhabited

/-- **What the prologue has done**, after some of its instructions. -/
structure ProGhost where
  /-- Where `sp` is. -/
  sp : SpAt := .depth 0
  /-- Where `add x29, sp, #0` set `x29`, once it has run. -/
  fp : Option SpAt := none
  /-- The record is stored. -/
  record : Bool := false
  /-- The number of saved registers stored, in `saveSlots` order. -/
  saves : Nat := 0
  /-- The number of general-purpose save-area registers stored, in `gpRegs` order. -/
  gps : Nat := 0
  /-- What `x16` holds, once the prologue has set it. -/
  x16 : Option X16 := none
  deriving DecidableEq, Repr, Inhabited

/-- An op's effect on the ghost. -/
def ProOp.apply : ProOp → ProGhost → ProGhost
  | .push n, g => { g with sp := g.sp.down n, record := true }
  | .down n, g => { g with sp := g.sp.down n }
  | .scratch v, g => { g with x16 := some v }
  | .setFp, g => { g with fp := some g.sp }
  | .realign, g => { g with sp := .body }
  | .saves m, g => { g with saves := g.saves + m }
  | .gps m, g => { g with gps := g.gps + m }
  | .probe, g => g
  | .branch, g => g

/-- The ops of `subSp a`: one `down` per `sub sp`, after the register class's `movz`/`movk x16`. -/
def subSpOps : Adjust → List ProOp
  | .none => []
  | .imm n => [.down n]
  | .shifted hi lo => .down (hi * 2 ^ 12) :: (if lo = 0 then [] else [.down lo])
  | .reg n => (movScratch n).map .scratch ++ [.down n]

/-- The ops of the realignment's computation `x16 := sp − n` (by `a`), from `sp = E − d`. -/
def realignOps (d : Nat) : Adjust → List ProOp
  | .none => [.scratch (.below d)]
  | .imm n => [.scratch (.below (d + n))]
  | .shifted hi lo => .scratch (.below (d + hi * 2 ^ 12)) ::
      (if lo = 0 then [] else [.scratch (.below (d + hi * 2 ^ 12 + lo))])
  | .reg n => (movScratch n).map .scratch ++ [.scratch (.below (d + n))]

/-- The ops of the probe loop's iterations, `r` of them left: per iteration `sub sp, sp, #4096`,
the probe, `sub x16, x16, #1` (to `r − 1`) and the `cbnz`. -/
def iterOps : Nat → List ProOp
  | 0 => []
  | r + 1 => [.down 4096, .probe, .scratch (.const r), .branch] ++ iterOps r

/-- `iterOps`, tail-recursive: the iterations from the last (`x16` to `0`) back to the first,
each prepended, in constant stack (a 256 MiB frame's loop runs 65536 iterations). -/
def iterOpsTR (r : Nat) : List ProOp := go r 0 []
where
  /-- `n` iterations still to prepend, the next with `x16 := i`. -/
  go : Nat → Nat → List ProOp → List ProOp
    | 0, _, acc => acc
    | n + 1, i, acc => go n (i + 1) ([.down 4096, .probe, .scratch (.const i), .branch] ++ acc)

theorem iterOpsTR.go_eq : ∀ (n i : Nat), go n i (iterOps i) = iterOps (i + n)
  | 0, _ => rfl
  | n + 1, i => by
    rw [go, show [ProOp.down 4096, .probe, .scratch (.const i), .branch] ++ iterOps i =
      iterOps (i + 1) from rfl, go_eq n (i + 1), Nat.add_right_comm, Nat.add_assoc]

/-- The compiler evaluates `iterOps` as `iterOpsTR`. -/
@[csimp] theorem iterOps_eq_iterOpsTR : @iterOps = @iterOpsTR := by
  funext r
  have h := iterOpsTR.go_eq r 0
  rw [Nat.zero_add] at h
  exact h.symm

/-- The ops of a prologue step's run (`stepProg`), with `sp = E − d` at the realignment, one per
executed instruction (`Step.pcs`); none for the epilogue's steps. The realignment's computation
of `x16` is `scratch`, its `and` the `realign`; the probe loop's `movz`/`movk x16, #q` are
`scratch`, then its `q` iterations (`iterOps`). -/
def ProOp.ofStep (d : Nat) : Step → List ProOp
  | .pushRecord n => [.push n]
  | .down n => subSpOps (Adjust.of n)
  | .setFp => [.setFp]
  | .realign a _ => realignOps d a ++ [.realign]
  | .probe => [.probe]
  | .probeLoop q => (movScratch q).map .scratch ++ iterOps q
  | .fromFp | .up _ | .popRecord _ => []

/-- The ops of `storesProg` over `l`: one per pair, or per odd last register. -/
def storeOps {α : Type} (mk : Nat → ProOp) (l : List α) : List ProOp :=
  (pairs l).map fun x => mk (if x.2.isSome then 2 else 1)

/-- The ops of steps from `sp = E − d`, each step's at the depth the steps before it leave
(`Step.amount`). -/
def stepsOps : Nat → List Step → List ProOp
  | _, [] => []
  | d, s :: rest => ProOp.ofStep d s ++ stepsOps (d + s.amount) rest

namespace Geometry

variable (g : Geometry)

/-- **The prologue's ops**, one per executed instruction of `enterProg` (at `proPcs`), in
`enterFrag`'s order: the first step, the saves, the general-purpose save area, the other steps
(`stepsOps`, from `storeDepth`: the realignment, the last step but the probe, has `sp` at
`storeDepth` plus the probed descent before it). -/
def proOps : List ProOp :=
  match g.prologue with
  | [] => storeOps .saves g.saveSlots ++ storeOps .gps g.gpRegs
  | s :: rest => ProOp.ofStep g.storeDepth s ++ (storeOps .saves g.saveSlots ++
      (storeOps .gps g.gpRegs ++ stepsOps g.storeDepth rest))

/-- **What the prologue has done after its first `k` executed instructions.** -/
def proGhost (k : Nat) : ProGhost := (g.proOps.take k).foldl (fun a o => o.apply a) {}

/-- **The prologue's ghosts at every index**, `0` to `proOps.length`, in one forward pass
(`List.scanl`, in constant stack): evaluating `proGhost` at every index refolds each prefix,
which is quadratic in a long probe loop's iterations. -/
def proGhosts : List ProGhost := g.proOps.scanl (fun a o => o.apply a) {}

/-- **The scan is `proGhost` at every index.** -/
theorem proGhosts_getElem? (k : Nat) :
    g.proGhosts[k]? = if k ≤ g.proOps.length then some (g.proGhost k) else none :=
  List.getElem?_scanl

theorem proGhosts_length : g.proGhosts.length = g.proOps.length + 1 := List.length_scanl

/-- The scan, by index: the `k`-th ghost is `proGhost k`. -/
theorem proGhosts_getElem (k : Nat) (h : k < g.proGhosts.length) :
    g.proGhosts[k] = g.proGhost k := by
  have := g.proGhosts_getElem? k
  have hk : k ≤ g.proOps.length := by rw [proGhosts_length] at h; omega
  simp only [List.getElem?_eq_getElem h, hk, ↓reduceIte, Option.some.injEq] at this
  exact this

end Geometry

/-! ## The epilogue -/

/-- **What one instruction of the epilogue does.** -/
inductive EpiOp where
  /-- One `add sp, sp, …` instruction: `sp` up by `n`. -/
  | up (n : Nat)
  /-- `movz`/`movk x16`, with what it leaves there. -/
  | scratch (v : X16)
  /-- `add sp, x29, #0`, with `x29 = E − f`. -/
  | fromFp (f : Nat)
  /-- `ldp`/`ldr` of the next `m` saved registers (`reloadsProg`'s order, from the top). -/
  | reload (m : Nat)
  /-- `ldp x29, x30, [sp], #n`: the record reloaded, `sp` up by `n`. -/
  | pop (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **What the epilogue has done**, after some of its instructions. -/
structure EpiGhost where
  /-- Where `sp` is. -/
  sp : SpAt
  /-- The number of reload instructions run. -/
  reloads : Nat := 0
  /-- The record is reloaded. -/
  popped : Bool := false
  /-- What `x16` holds, once the epilogue has set it. -/
  x16 : Option X16 := none
  deriving DecidableEq, Repr, Inhabited

/-- An op's effect on the ghost. -/
def EpiOp.apply : EpiOp → EpiGhost → EpiGhost
  | .up n, g => { g with sp := g.sp.up n }
  | .scratch v, g => { g with x16 := some v }
  | .fromFp f, g => { g with sp := .depth f }
  | .reload _, g => { g with reloads := g.reloads + 1 }
  | .pop n, g => { g with sp := g.sp.up n, popped := true }

/-- The ops of `addSp a`: the low part first, after the register class's `movz`/`movk x16`. -/
def addSpOps : Adjust → List EpiOp
  | .none => []
  | .imm n => [.up n]
  | .shifted hi lo => (if lo = 0 then [] else [.up lo]) ++ [.up (hi * 2 ^ 12)]
  | .reg n => (movScratch n).map .scratch ++ [.up n]

/-- The ops of an epilogue step's code, with `x29 = E − f` in the body; none for the prologue's
steps. -/
def EpiOp.ofStep (f : Nat) : Step → List EpiOp
  | .up n => addSpOps (Adjust.of n)
  | .fromFp => [.fromFp f]
  | .popRecord n => [.pop n]
  | .pushRecord _ | .down _ | .setFp | .realign .. | .probe | .probeLoop _ => []

namespace Geometry

variable (g : Geometry)

/-- The ops of the reloads (`reloadProg`): one per pair of `saveSlots` (or odd last one), from
the top. -/
def reloadOps : List EpiOp :=
  (pairs g.saveSlots).reverse.map fun x => .reload (if x.2.isSome then 2 else 1)

/-- **The epilogue's ops**, one per instruction of `leaveProg`, in `leaveFrag`'s order: the
steps, with the reloads before the last. -/
def epiOps : List EpiOp :=
  match g.epilogue.reverse with
  | [] => g.reloadOps
  | last :: init => (init.reverse.flatMap (EpiOp.ofStep (g.fpToCfa.getD 0))) ++
      (g.reloadOps ++ EpiOp.ofStep (g.fpToCfa.getD 0) last)

/-- The epilogue's start: `sp` at the body's `B`, which is `E − N` in the static shapes. -/
def epiStart : EpiGhost := { sp := if g.shape = .realigned then .body else .depth g.N }

/-- **What the epilogue has done after its first `k` instructions.** -/
def epiGhost (k : Nat) : EpiGhost := (g.epiOps.take k).foldl (fun a o => o.apply a) g.epiStart

/-- **The saved registers the first `j` reload instructions reload**: the pairs of `saveSlots`
(and the odd last one) from the top. -/
def reloadedRegs (j : Nat) : List CalleeSaved :=
  ((pairs g.saveSlots).reverse.take j).flatMap fun x => x.1.1 :: (x.2.map (·.1)).toList

end Geometry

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

/-! ## The activation's boundary rows -/

/-- **Instruction `i` of `fnProg c name parts` is at a CIE row** (`cieIdx`) whose return address
is signed exactly when `b` (`signedIdx`). -/
def cieRowAt (c : CheckedFrameConfig) (parts : List FnPart) (i : Nat) (b : Bool) : Bool :=
  (cieIdx c parts).contains i && ((signedIdx c parts).contains i == b)

/-- **`sp` strictly below the entry's**, by at most `m`, or at the body's `sp`. -/
def SpAt.strictlyBelow (m : Nat) : SpAt → Bool
  | .depth d => 0 < d && d ≤ m
  | .body => true

/-- **The rows where an activation is at its entry `sp`** (milestone 21, step 21.8b), checked
over the function's code and its frame code's ghosts, at the indices of `fnProg c name parts`:
the frame has a positive size; with `pacRet`, the entry, before the signing, is at an unsigned
CIE row (`cieRowAt`); every executed instruction of the prologue whose ghost has `sp` at the
entry's (`.depth 0`) has not set `x29` and is at a CIE row whose signing state is `pacRet`'s
(signed after `paciasp`), and every other one has `sp` strictly below the entry's, by at most
`N + realignMax`, or at the body's; and at every exit, every instruction of the epilogue before
its end has `sp` so below, its end (the first return instruction: `autiasp`, `retaa` or `ret`)
is at a CIE row whose signing state is `pacRet`'s, and with `autiasp; ret` the `ret` is at an
unsigned CIE row. Computable, so for a concrete function it is decided; `FnStates.boundary`
reads from it that every state of the activation at the entry's `sp` is the return or a nested
activation's boundary (`NestedAt`). -/
def boundaryRows (c : CheckedFrameConfig) (parts : List FnPart) : Bool :=
  let G := geometry c.cfg
  let S := (sign c).prog.length
  let L := (leave c).prog.length
  let sg := c.cfg.pacRet.isSome
  let m := G.N + c.cfg.realignMax
  0 < G.N && (S == 0 || cieRowAt c parts 0 false) &&
    (List.range (enterSteps c)).all (fun n =>
      let g := G.proGhost n
      if g.sp = .depth 0 then g.fp.isNone && cieRowAt c parts (S + proPc c n) sg
      else g.sp.strictlyBelow m) &&
    (exits c parts).all fun j =>
      (List.range L).all (fun k => (G.epiGhost k).sp.strictlyBelow m) &&
        cieRowAt c parts (headLen c + j + L) sg &&
        (c.cfg.pacRet != some .adjacent || cieRowAt c parts (headLen c + j + L + 1) false)

end AArch64Asm.Frame
