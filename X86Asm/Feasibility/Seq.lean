/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.OmniSemantics
public import VerifiedAsm.Layout

/-!
# Running a program fragment inside a larger program

Kraken's `Eventually.append_left`/`append_right` move a run of `p₁` (or `p₂`) into `p₁ ++ p₂`
under the induced layouts `layout.take p₁`/`layout.drop p₁`. These lemmas lift x86-64 runs, with
the addresses of the induced layouts related to those of the whole program by the generic
`VerifiedAsm.Layout.addrOf_take`/`addrOf_drop`, so that a postcondition `pc = addrOf k` can be
transported.
-/

open Kraken (Layout WellFormedLayout)

@[expose] public section

namespace X86Asm.Feasibility
/-! ## Lifting runs of a part into the whole program (x86-64) -/

/-- A run of `p₁` from its start to its end is a run of `p₁ ++ p₂` from its start to the start of
`p₂`. -/
theorem Eventually.lift_left {p₁ p₂ : Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.usedLabels ⊆ Kraken.Program.labels p₁) {Q : MachineData → Prop} {s : MachineData}
    (h : letI := l.take p₁
      Eventually (step1 p₁.toExecutable)
        (fun st => st.pc = p₁.toExecutable.addrOf p₁.length ∧ Q st.data)
        ⟨s, p₁.toExecutable.startAddr⟩) :
    Eventually (step1 (p₁ ++ p₂).toExecutable)
      (fun st => st.pc = (p₁ ++ p₂).toExecutable.addrOf p₁.length ∧ Q st.data)
      ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  refine Eventually.append_left p₁ p₂ hbound _ _ (eventually_weaken _ _ _ _ ?_ h)
  rintro st ⟨hpc, hq⟩
  exact ⟨hpc.trans (VerifiedAsm.Layout.addrOf_take p₁ p₂ (Nat.le_refl _)), hq⟩

/-- A run of `p₂` from its start is a run of `p₁ ++ p₂` from the start of `p₂`. -/
theorem Eventually.lift_right {p₁ p₂ : Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂) {post : MachineState → Prop} {s : MachineData}
    (h : letI := l.drop p₁
      Eventually (step1 p₂.toExecutable) post ⟨s, p₂.toExecutable.startAddr⟩) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf p₁.length⟩ := by
  have := Eventually.append_right p₁ p₂ hbound _ _ h
  have h0 := VerifiedAsm.Layout.addrOf_drop p₁ p₂ (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero] at h0
  rw [Nat.add_zero] at h0
  rw [← h0]
  exact this

end X86Asm.Feasibility
