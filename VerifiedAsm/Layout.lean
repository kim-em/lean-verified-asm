/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Layout

/-!
# Addresses of a program fragment inside a larger program

Kraken's `Eventually.append_left`/`append_right` move a run of `p₁` (or `p₂`) into `p₁ ++ p₂`
under the induced layouts `layout.take p₁`/`layout.drop p₁`. These lemmas, generic in the
instruction and constant types, relate the addresses of the induced layouts to those of the
whole program, so that a postcondition `pc = addrOf k` can be transported.
-/

open Kraken (Layout)

@[expose] public section

namespace VerifiedAsm.Layout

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

end VerifiedAsm.Layout
