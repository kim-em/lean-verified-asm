/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics

/-!
# Running a program fragment inside a larger program (AArch64)

The AArch64 copy of `X86Asm.Feasibility.Seq` (the two libraries don't import each other, and the
architecture-neutral core does not exist yet). Kraken's `Eventually.append_left`/`append_right`
move a run of `p₁` (or `p₂`) into `p₁ ++ p₂` under the induced layouts
`layout.take p₁`/`layout.drop p₁`. These lemmas relate the addresses of the induced layouts to
those of the whole program, so that a postcondition `pc = addrOf k` can be transported.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm.Feasibility

variable {Instr Const : Type}

theorem program_append (p₁ p₂ : Kraken.Program Instr Const) [l : Layout (p₁ ++ p₂)] :
    letI := l.take p₁; letI := l.drop p₁
    (p₁ ++ p₂).toExecutable.program = p₁.toExecutable.program ++ p₂.toExecutable.program := by
  letI := l.take p₁; letI := l.drop p₁
  simp only [Kraken.Layout.apply, List.mapIdx_append]
  congr 1
  · refine List.ext_getElem? fun i => ?_
    by_cases hi : i < p₁.length
    · simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Kraken.Layout.size_take p₁ hi]
    · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · simp

/-- Addresses in `p₁` under `layout.take p₁` are those of `p₁ ++ p₂`. -/
theorem addrOf_take (p₁ p₂ : Kraken.Program Instr Const) [l : Layout (p₁ ++ p₂)] {k : Nat}
    (hk : k ≤ p₁.length) :
    letI := l.take p₁
    p₁.toExecutable.addrOf k = (p₁ ++ p₂).toExecutable.addrOf k := by
  letI := l.take p₁; letI := l.drop p₁
  have hlen : p₁.toExecutable.program.length = p₁.length := by simp [Kraken.Layout.apply]
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore,
    program_append p₁ p₂]
  rw [List.take_append_of_le_length (by rw [hlen]; exact hk)]
  rfl

/-- Addresses in `p₂` under `layout.drop p₁` are those of `p₁ ++ p₂`, shifted by `p₁.length`. -/
theorem addrOf_drop (p₁ p₂ : Kraken.Program Instr Const) [l : Layout (p₁ ++ p₂)] (k : Nat) :
    letI := l.drop p₁
    p₂.toExecutable.addrOf k = (p₁ ++ p₂).toExecutable.addrOf (p₁.length + k) := by
  letI := l.take p₁; letI := l.drop p₁
  have hlen : p₁.toExecutable.program.length = p₁.length := by simp [Kraken.Layout.apply]
  have hsize : (p₁.mapIdx fun i _ => l.size i) = p₁.mapIdx fun i _ => (l.take p₁).size i :=
    List.ext_getElem? fun i => by
      by_cases hi : i < p₁.length
      · simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Kraken.Layout.size_take p₁ hi]
      · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore,
    program_append p₁ p₂, List.take_append]
  rw [hlen, Nat.add_sub_cancel_left,
    List.take_of_length_le (l := p₁.toExecutable.program) (by omega), List.map_append, List.sum_append,
    Kraken.Program.map_size_toExecutable_eq p₁]
  change l.start + .ofNat (p₁.mapIdx fun i _ => l.size i).sum + _ = l.start + _
  rw [hsize, Int64.ofNat_add, Int64.add_assoc]
  rfl

/-! ## Lifting runs of a part into the whole program (AArch64) -/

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
  exact ⟨hpc.trans (addrOf_take p₁ p₂ (Nat.le_refl _)), hq⟩

/-- A run of `p₂` from its start is a run of `p₁ ++ p₂` from the start of `p₂`. -/
theorem Eventually.lift_right {p₁ p₂ : Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂) {post : MachineState → Prop} {s : MachineData}
    (h : letI := l.drop p₁
      Eventually (step1 p₂.toExecutable) post ⟨s, p₂.toExecutable.startAddr⟩) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf p₁.length⟩ := by
  have := Eventually.append_right p₁ p₂ hbound _ _ h
  have h0 := addrOf_drop p₁ p₂ (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero] at h0
  rw [Nat.add_zero] at h0
  rw [← h0]
  exact this

end AArch64Asm.Feasibility
