/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Code

/-!
# The frame code's ghosts

Milestone 20, step 20.14d (moved here by milestone 21, step 21.8b, so that `Frame.function`'s
checks can read them). Each instruction of the frame code has an abstract effect (`ProOp`,
`EpiOp`): how it moves `sp`, whether it sets or restores `x29`, which slots it stores or reloads.
The op lists (`Geometry.proOps`, `Geometry.epiOps`) follow `enterFrag` and `leaveFrag` step by
step, one op per executed instruction, and their folds over the first `k` ops
(`Geometry.proGhost`, `Geometry.epiGhost`) say what the phase has done after its first `k`
executed instructions. The epilogue is straight-line code; the prologue is too but for the probe
loop (milestone 21, step 21.3), whose ops are unrolled, one iteration after another
(`iterOps`), and whose executed instructions' indices are `Geometry.proPcs`:
* **the prologue** (`ProGhost`): where `sp` is (`SpAt`: `E − d`, or the realigned body's `B`),
  where `x29` was set to, whether the record is stored, and how many saved registers
  (`saveSlots` order) and general-purpose save-area registers (`gpRegs` order) are stored;
* **the epilogue** (`EpiGhost`): where `sp` is, how many reload instructions have run (the
  pairs of `saveSlots` from the top, `reloadedRegs`), and whether the record is reloaded.

The ghosts are syntactic and computable, so for a concrete configuration each index's ghost
evaluates by `decide`. What the states at them hold is `AArch64Asm.Frame.States`'.
-/

open Kraken.AArch64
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

/-- One step of `proGhosts`' pass: the ghosts so far, newest first, and the newest. -/
def proGhostsStep (p : List ProGhost × ProGhost) (o : ProOp) : List ProGhost × ProGhost :=
  (o.apply p.2 :: p.1, o.apply p.2)

/-- **The prologue's ghosts at every index**, `0` to `proOps.length`, in one forward pass in
constant stack (a `foldl`, then a `reverse`): evaluating `proGhost` at every index refolds each
prefix, which is quadratic in a long probe loop's iterations. It is `List.scanl`
(`proGhosts_eq_scanl`), whose body the module system does not expose, so a kernel `decide` of
the emitted check (`boundaryRows`) could not unfold it. -/
def proGhosts : List ProGhost := (g.proOps.foldl proGhostsStep ([{}], {})).1.reverse

theorem foldl_proGhostsStep (l : List ProOp) (acc : List ProGhost) (a : ProGhost) :
    (l.foldl proGhostsStep (a :: acc, a)).1.reverse =
      acc.reverse ++ l.scanl (fun a o => o.apply a) a := by
  induction l generalizing acc a with
  | nil => simp
  | cons o l ih =>
    simp only [List.foldl_cons, proGhostsStep, List.scanl_cons]
    rw [ih]
    simp

/-- **The pass is the scan.** -/
theorem proGhosts_eq_scanl : g.proGhosts = g.proOps.scanl (fun a o => o.apply a) {} := by
  simpa [proGhosts] using foldl_proGhostsStep g.proOps [] {}

/-- **The scan is `proGhost` at every index.** -/
theorem proGhosts_getElem? (k : Nat) :
    g.proGhosts[k]? = if k ≤ g.proOps.length then some (g.proGhost k) else none := by
  rw [proGhosts_eq_scanl]
  exact List.getElem?_scanl

theorem proGhosts_length : g.proGhosts.length = g.proOps.length + 1 := by
  rw [proGhosts_eq_scanl]
  exact List.length_scanl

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

end AArch64Asm.Frame
