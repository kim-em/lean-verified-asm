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

For evaluation, `Kraken.Layout.apply` compiles to `applyLinear` (`@[csimp]`
`apply_eq_applyLinear`, and its abbreviations `Program.toExecutable` and `List.toExecutable` to
`toExecutableLinear`), which reads each directive's size from the directive itself rather than
indexing the program for it, so linking is linear rather than quadratic. `addrTable` gives every
directive's address (`Executable.addrOf`) in one pass (`addrTable_getElem?`).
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

/-- The size `Layout.size` gives the directive `d` at index `i`, read from `d` itself. -/
def dirSize {p : Kraken.Program Instr Const} (l : Layout p) (i : Nat) :
    Kraken.Directive Instr Const → Nat
  | .instr _ => l.instrSize i
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes

/-- `Kraken.Layout.apply` in one pass: each directive's size from the directive (`dirSize`), not
by indexing the program (`Layout.size`), which made linking quadratic. -/
def applyLinear (prog : Kraken.Program Instr Const) (l : Layout prog) :
    Kraken.Executable Instr Const :=
  { startAddr := l.start, program := prog.mapIdx fun i d => { directive := d, size := dirSize l i d } }

@[csimp] theorem apply_eq_applyLinear :
    @Kraken.Layout.apply = @applyLinear := by
  funext Instr Const prog l
  simp only [Kraken.Layout.apply, applyLinear, Kraken.Executable.mk.injEq, and_true, true_and]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_mapIdx]
  cases h : prog[i]? with
  | none => rfl
  | some d => cases d <;> simp [Kraken.Layout.size, h, dirSize]

/-- `Program.toExecutable` and `List.toExecutable` (abbreviations of `Layout.apply`, compiled in
Kraken against its quadratic form) through `applyLinear`. -/
def toExecutableLinear (prog : Kraken.Program Instr Const) [l : Layout prog] :
    Kraken.Executable Instr Const :=
  applyLinear prog l

@[csimp] theorem programToExecutable_eq_toExecutableLinear :
    @Kraken.Program.toExecutable = @toExecutableLinear := by
  funext Instr Const prog l
  exact congrFun (congrFun (congrFun (congrFun apply_eq_applyLinear Instr) Const) prog) l

@[csimp] theorem listToExecutable_eq_toExecutableLinear :
    @List.toExecutable = @toExecutableLinear := by
  funext Instr Const prog l
  exact congrFun (congrFun (congrFun (congrFun apply_eq_applyLinear Instr) Const) prog) l

/-- The step of `addrTable`: record the address, then advance it by the directive's size. -/
def addrStep (acc : Array Int64 × Int64) (c : Kraken.Sized (Kraken.Directive Instr Const)) :
    Array Int64 × Int64 :=
  (acc.1.push acc.2, acc.2 + .ofNat c.size)

/-- The addresses `addrStep` records from `a`, as a list. -/
def addrsFrom (a : Int64) : List (Kraken.Sized (Kraken.Directive Instr Const)) → List Int64
  | [] => []
  | c :: cs => a :: addrsFrom (a + .ofNat c.size) cs

theorem foldl_addrStep : ∀ (cs : List (Kraken.Sized (Kraken.Directive Instr Const)))
    (acc : Array Int64) (a : Int64),
    cs.foldl addrStep (acc, a) = (acc ++ (addrsFrom a cs).toArray, a + .ofNat (cs.map (·.size)).sum)
  | [], acc, a => by simp [addrsFrom]
  | c :: cs, acc, a => by
    rw [List.foldl_cons, addrStep, foldl_addrStep cs]
    simp [addrsFrom, Int64.ofNat_add, Int64.add_assoc]

theorem addrsFrom_length : ∀ (a : Int64) (cs : List (Kraken.Sized (Kraken.Directive Instr Const))),
    (addrsFrom a cs).length = cs.length
  | _, [] => rfl
  | _, _ :: cs => by simp [addrsFrom, addrsFrom_length _ cs]

theorem getElem?_addrsFrom : ∀ (a : Int64) (cs : List (Kraken.Sized (Kraken.Directive Instr Const)))
    (k : Nat), k < cs.length →
    (addrsFrom a cs)[k]? = some (a + .ofNat ((cs.take k).map (·.size)).sum)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | a, c :: cs, 0, _ => by simp [addrsFrom]
  | a, c :: cs, k + 1, h => by
    rw [addrsFrom, List.getElem?_cons_succ, getElem?_addrsFrom _ cs k (by simpa using h)]
    simp [Int64.ofNat_add, Int64.add_assoc]

/-- **Every directive's address**, and the end's, in one pass: entry `k` is `e.addrOf k`, for
`k ≤ e.program.length` (`addrTable_getElem?`). -/
def addrTable (e : Kraken.Executable Instr Const) : Array Int64 :=
  let r := e.program.foldl addrStep (#[], e.startAddr)
  r.1.push r.2

theorem addrTable_size (e : Kraken.Executable Instr Const) :
    (addrTable e).size = e.program.length + 1 := by
  simp [addrTable, foldl_addrStep, addrsFrom_length]

theorem addrTable_getElem? (e : Kraken.Executable Instr Const) {k : Nat}
    (hk : k ≤ e.program.length) : (addrTable e)[k]? = some (e.addrOf k) := by
  simp only [addrTable, foldl_addrStep, Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · rw [Array.getElem?_push_lt (by simpa [addrsFrom_length] using hk)]
    have h := getElem?_addrsFrom e.startAddr e.program k hk
    rw [List.getElem?_eq_getElem (by simpa [addrsFrom_length] using hk)] at h
    simpa [List.map_take] using h
  · simp [addrsFrom_length]

/-- Past the end, the address is the end's. -/
theorem addrOf_min (e : Kraken.Executable Instr Const) (k : Nat) :
    e.addrOf k = e.addrOf (min k e.program.length) := by
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
  rcases Nat.le_total k e.program.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]

end VerifiedAsm.Layout
