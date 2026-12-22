/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics
public import AArch64Asm.Clobbers
public import VerifiedAsm.Guarded

/-!
# Guarded runs (AArch64)

The AArch64 instance of the core's guarded runs (`VerifiedAsm.Guarded`, whose module
documentation describes them): `isCall` and `guardedMachine`, the `VerifiedAsm.GuardedMachine`
instance at `AArch64Asm.machine` (for every `PACFunction`), whose step laws are the step case of
Kraken's AArch64 `Eventually.mono_of_zeroSizePrefix`. They hold at every resolver (`step1_mono`,
`step1_inert`), so the aligned machine of the frame contracts, linked against any resolver, has
them too (`AArch64Asm.alignedGuardedMachine`).

The calls are `BL` and `BLR`: each writes the return address to `x30` and transfers control. A
TLS-descriptor call is a plain `BLR` (its `.tlsdesccall` marker is an emission item with no
semantics), so a guarded run checks its guard too.
-/

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-- The directive is a call: `BL` or `BLR`. -/
def isCall : Kraken.Directive Instr ConstExpr → Bool
  | .instr ⟨_, .BL _⟩ | .instr ⟨_, .BLR _⟩ => true
  | _ => false

variable [PACFunction]

/-- **The step law of a part**, at every resolver: a step of `p` linked against `R`, at an
address of the label-closed `p` where `q`'s directives are `p`'s after zero-size ones, is a step
of `q`. The step case of Kraken's `Eventually.mono_of_zeroSizePrefix`. -/
theorem step1_mono (R : SymbolResolver) {p q : Kraken.AArch64.Program} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels) (hbound : machine.Closed p)
    (st : MachineState) (P : MachineState → Prop)
    (hz : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc)
      (p.toExecutable.directivesAtAddress st.pc))
    (hstep : @step1 _ R p.toExecutable st P) : @step1 _ R q.toExecutable st P := by
  dsimp only [step1, Executable.step] at hstep ⊢
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz,
    ← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
  · exact hstep
  · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
    exact label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))

/-- **An inert step**, at every resolver: a step at an address where every directive has size
zero ends in the state it started from. -/
theorem step1_inert (R : SymbolResolver) {p : Kraken.AArch64.Program} [Layout p]
    (st : MachineState) (P : MachineState → Prop)
    (hz : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress st.pc) [])
    (hstep : @step1 _ R p.toExecutable st P) : P st := by
  dsimp only [step1, Executable.step] at hstep
  letI := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz,
      Directives.interp, Kraken.Effects.All] at hstep
  exact hstep

/-- The AArch64 guarded machine: calls are `BL` and `BLR`, and the step laws are `step1_mono`
and `step1_inert` at the empty resolver. -/
instance guardedMachine : GuardedMachine machine where
  isCall := isCall
  isCall_instr d h := by
    cases d with
    | instr i => exact ⟨i, rfl⟩
    | _ => simp [isCall] at h
  step_mono hlabels hbound st P hz hstep := step1_mono _ hlabels hbound st P hz hstep
  step_inert st P hz hstep := step1_inert _ st P hz hstep

@[simp] theorem guardedMachine_isCall (d : Kraken.Directive Instr ConstExpr) :
    GuardedMachine.isCall (M := machine) d = isCall d := rfl

end AArch64Asm
