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
op per instruction, and their folds over the first `k` ops (`Geometry.proGhost`,
`Geometry.epiGhost`) say what the phase has done after its first `k` instructions:
* **the prologue** (`ProGhost`): where `sp` is (`SpAt`: `E − d`, or the realigned body's `B`),
  where `x29` was set to, whether the record is stored, and how many saved registers
  (`saveSlots` order) and general-purpose save-area registers (`gpRegs` order) are stored;
* **the epilogue** (`EpiGhost`): where `sp` is, how many reload instructions have run (the
  pairs of `saveSlots` from the top, `reloadedRegs`), and whether the record is reloaded.

The ghosts are computable, so for a concrete configuration each index's ghost evaluates by
`decide`.
-/

open Kraken.AArch64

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

/-! ## The prologue -/

/-- **What one instruction of the prologue does.** -/
inductive ProOp where
  /-- `stp x29, x30, [sp, #-n]!`: the record stored, `sp` down by `n`. -/
  | push (n : Nat)
  /-- One `sub sp, sp, …` instruction: `sp` down by `n`. -/
  | down (n : Nat)
  /-- An instruction that writes only `x16` (`movz`/`movk x16`, `sub x16, …`). -/
  | scratch
  /-- `add x29, sp, #0`. -/
  | setFp
  /-- `and sp, x16, #-2^k`: `sp` at the realigned body's `B`. -/
  | realign
  /-- `stp`/`str` of the next `m` saved registers. -/
  | saves (m : Nat)
  /-- `stp`/`str` of the next `m` registers of the general-purpose save area. -/
  | gps (m : Nat)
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
  deriving DecidableEq, Repr, Inhabited

/-- An op's effect on the ghost. -/
def ProOp.apply : ProOp → ProGhost → ProGhost
  | .push n, g => { g with sp := g.sp.down n, record := true }
  | .down n, g => { g with sp := g.sp.down n }
  | .scratch, g => g
  | .setFp, g => { g with fp := some g.sp }
  | .realign, g => { g with sp := .body }
  | .saves m, g => { g with saves := g.saves + m }
  | .gps m, g => { g with gps := g.gps + m }

/-- The ops of `subSp a`: one `down` per `sub sp`, after the register class's `movz`/`movk x16`. -/
def subSpOps : Adjust → List ProOp
  | .none => []
  | .imm n => [.down n]
  | .shifted hi lo => .down (hi * 2 ^ 12) :: (if lo = 0 then [] else [.down lo])
  | .reg n => (movInto .X16 n).map (fun _ => .scratch) ++ [.down n]

/-- The ops of a prologue step's code (`stepProg`); none for the epilogue's steps. The
realignment's computation of `x16` is `scratch`, its `and` the `realign`. -/
def ProOp.ofStep : Step → List ProOp
  | .pushRecord n => [.push n]
  | .down n => subSpOps (Adjust.of n)
  | .setFp => [.setFp]
  | .realign a k => (realignProg a k).dropLast.map (fun _ => .scratch) ++ [.realign]
  | .fromFp | .up _ | .popRecord _ => []

/-- The ops of `storesProg` over `l`: one per pair, or per odd last register. -/
def storeOps {α : Type} (mk : Nat → ProOp) (l : List α) : List ProOp :=
  (pairs l).map fun x => mk (if x.2.isSome then 2 else 1)

namespace Geometry

variable (g : Geometry)

/-- **The prologue's ops**, one per instruction of `enterProg`, in `enterFrag`'s order: the first
step, the saves, the general-purpose save area, the other steps. -/
def proOps : List ProOp :=
  match g.prologue with
  | [] => storeOps .saves g.saveSlots ++ storeOps .gps g.gpRegs
  | s :: rest => ProOp.ofStep s ++ (storeOps .saves g.saveSlots ++ (storeOps .gps g.gpRegs ++
      rest.flatMap ProOp.ofStep))

/-- **What the prologue has done after its first `k` instructions.** -/
def proGhost (k : Nat) : ProGhost := (g.proOps.take k).foldl (fun a o => o.apply a) {}

end Geometry

/-! ## The epilogue -/

/-- **What one instruction of the epilogue does.** -/
inductive EpiOp where
  /-- One `add sp, sp, …` instruction: `sp` up by `n`. -/
  | up (n : Nat)
  /-- `movz`/`movk x16`. -/
  | scratch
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
  deriving DecidableEq, Repr, Inhabited

/-- An op's effect on the ghost. -/
def EpiOp.apply : EpiOp → EpiGhost → EpiGhost
  | .up n, g => { g with sp := g.sp.up n }
  | .scratch, g => g
  | .fromFp f, g => { g with sp := .depth f }
  | .reload _, g => { g with reloads := g.reloads + 1 }
  | .pop n, g => { g with sp := g.sp.up n, popped := true }

/-- The ops of `addSp a`: the low part first, after the register class's `movz`/`movk x16`. -/
def addSpOps : Adjust → List EpiOp
  | .none => []
  | .imm n => [.up n]
  | .shifted hi lo => (if lo = 0 then [] else [.up lo]) ++ [.up (hi * 2 ^ 12)]
  | .reg n => (movInto .X16 n).map (fun _ => .scratch) ++ [.up n]

/-- The ops of an epilogue step's code, with `x29 = E − f` in the body; none for the prologue's
steps. -/
def EpiOp.ofStep (f : Nat) : Step → List EpiOp
  | .up n => addSpOps (Adjust.of n)
  | .fromFp => [.fromFp f]
  | .popRecord n => [.pop n]
  | .pushRecord _ | .down _ | .setFp | .realign .. => []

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

end AArch64Asm.Frame
