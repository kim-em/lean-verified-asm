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
instance at `AArch64Asm.machine`, whose step laws are the step case of Kraken's AArch64
`Eventually.mono_of_zeroSizePrefix`.

The calls are `BL`, `BLR` and `BLR_tlsdesc` (a `blr` marked by `.tlsdesccall`): each writes the
return address to `x30` and transfers control. Kraken executes `BLR_tlsdesc` as such a call even
though the emission checker refuses it, so a guarded run checks its guard too.
-/

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-- `Program.toExecutable` resolves no symbols: its resolver is Kraken's default one, which the
lemmas stated without a resolver (`Directives.interp_mono`, …) use. -/
theorem toExecutable_resolver (p : Kraken.AArch64.Program) [Layout p] :
    Executable.resolver p.toExecutable = (inferInstance : SymbolResolver) := rfl

/-- The directive is a call: `BL`, `BLR` or `BLR_tlsdesc`. -/
def isCall : Kraken.Directive Instr ConstExpr → Bool
  | .instr ⟨_, .BL _⟩ | .instr ⟨_, .BLR _⟩ | .instr ⟨_, .BLR_tlsdesc _ _⟩ => true
  | _ => false

/-- The AArch64 guarded machine: calls are `BL`, `BLR` and `BLR_tlsdesc`, and the step laws are
the step case of Kraken's `Eventually.mono_of_zeroSizePrefix`. -/
instance guardedMachine : GuardedMachine machine where
  isCall := isCall
  isCall_instr d h := by
    cases d with
    | instr i => exact ⟨i, rfl⟩
    | _ => simp [isCall] at h
  step_mono {p q} _ _ hlabels hbound st P hz hstep := by
    change step1 _ _ _ at hstep ⊢
    dsimp only [step1, Executable.step] at hstep ⊢
    rw [toExecutable_resolver] at hstep ⊢
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz,
      ← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
    · exact hstep
    · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
      exact label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
  step_inert {p} _ st P hz hstep := by
    change step1 _ _ _ at hstep
    dsimp only [step1, Executable.step] at hstep
    rw [toExecutable_resolver] at hstep
    letI := p.toExecutable.labels
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz,
        Directives.interp, Kraken.Effects.All] at hstep
    exact hstep

@[simp] theorem guardedMachine_isCall (d : Kraken.Directive Instr ConstExpr) :
    GuardedMachine.isCall (M := machine) d = isCall d := rfl

end AArch64Asm
