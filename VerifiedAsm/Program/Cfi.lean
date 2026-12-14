/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Basic

/-!
# The relative CFI directives

`.cfi_adjust_cfa_offset delta` and `.cfi_rel_offset reg, offset` are measured from the current
CFA offset, which the assembler tracks through a procedure (GNU `as` manual, "CFI
directives"): `.cfi_startproc` starts it at the CIE's (`Arch.cfiInitialCfaOffset`),
`.cfi_def_cfa` and `.cfi_def_cfa_offset` set it, `.cfi_adjust_cfa_offset` adds to it,
`.cfi_remember_state` saves it and `.cfi_restore_state` restores the saved one. The assembler
writes the relative directives as the absolute ones with the tracked offset (`resolve`):
`.cfi_adjust_cfa_offset delta` as `.cfi_def_cfa_offset (cfa + delta)` and `.cfi_rel_offset reg,
offset` as `.cfi_offset reg, (offset - cfa)`. (Observed of GNU `as` 2.46 as a black box too,
including through remember/restore and the CIE choice: a procedure's relative directives at its
start move into the CIE as their absolute forms.)

The checker checks the absolute forms (`Check.itemErrors`), and the object writer encodes them
(`resolveOps`). Resolving keeps the tracked state at every point (`step_resolve`), so it is
idempotent (`resolveAll_resolveAll`), and it changes nothing in a procedure without relative
directives (`resolveAll_of_absolute`).
-/

@[expose] public section

namespace VerifiedAsm

/-- The directive is one of the two relative forms. -/
def CfiDirective.isRelative : CfiDirective → Bool
  | .adjustCfaOffset _ | .relOffset .. => true
  | _ => false

namespace Cfi

/-- What the assembler tracks of a procedure's CFI: the current CFA offset, and the offsets
saved by `.cfi_remember_state` (innermost first). -/
structure State where
  cfa : Int
  saved : List Int := []
  deriving DecidableEq, Repr, Inhabited

/-- The absolute directive the assembler writes for `d` when the CFA offset is `cfa`. -/
def resolve (cfa : Int) : CfiDirective → CfiDirective
  | .adjustCfaOffset delta => .defCfaOffset (cfa + delta)
  | .relOffset r o => .offset r (o - cfa)
  | d => d

/-- The state after `d`. A `.cfi_restore_state` with nothing saved (which the checker refuses)
keeps the state. -/
def step (s : State) : CfiDirective → State
  | .defCfa _ o | .defCfaOffset o => { s with cfa := o }
  | .adjustCfaOffset delta => { s with cfa := s.cfa + delta }
  | .rememberState => { s with saved := s.cfa :: s.saved }
  | .restoreState => match s.saved with
    | o :: rest => { cfa := o, saved := rest }
    | [] => s
  | _ => s

/-- The directives of a procedure (after its `.cfi_startproc`), resolved from the state `s`. -/
def resolveFrom : State → List CfiDirective → List CfiDirective
  | _, [] => []
  | s, d :: ds => resolve s.cfa d :: resolveFrom (step s d) ds

/-- A procedure's directives resolved, starting from the CFA offset `init`. -/
def resolveAll (init : Int) (ds : List CfiDirective) : List CfiDirective :=
  resolveFrom { cfa := init } ds

/-- `resolveFrom` over directives paired with their positions (the object writer's offsets). -/
def resolveOpsFrom {α : Type} : State → List (α × CfiDirective) → List (α × CfiDirective)
  | _, [] => []
  | s, (a, d) :: ds => (a, resolve s.cfa d) :: resolveOpsFrom (step s d) ds

/-- A procedure's directives with their positions, resolved from the CFA offset `init`. -/
def resolveOps {α : Type} (init : Int) (ops : List (α × CfiDirective)) : List (α × CfiDirective) :=
  resolveOpsFrom { cfa := init } ops

/-- The relative form of an absolute directive when the CFA offset is `cfa`, which `resolve`
turns back into it (`resolve_relative`): `.cfi_def_cfa_offset o` as `.cfi_adjust_cfa_offset
(o - cfa)` and `.cfi_offset reg, o` as `.cfi_rel_offset reg, (o + cfa)`; other directives are
kept. -/
def relative (cfa : Int) : CfiDirective → CfiDirective
  | .defCfaOffset o => .adjustCfaOffset (o - cfa)
  | .offset r o => .relOffset r (o + cfa)
  | d => d

/-- A procedure's directives in relative form (`relative`), from the state `s`. -/
def relativeFrom : State → List CfiDirective → List CfiDirective
  | _, [] => []
  | s, d :: ds => relative s.cfa d :: relativeFrom (step s d) ds

/-! ## Properties -/

/-- A resolved directive is absolute. -/
theorem resolve_isRelative (cfa : Int) (d : CfiDirective) : (resolve cfa d).isRelative = false := by
  cases d <;> rfl

/-- Resolving keeps absolute directives. -/
theorem resolve_of_absolute {cfa : Int} {d : CfiDirective} (h : d.isRelative = false) :
    resolve cfa d = d := by
  cases d <;> first | rfl | cases h

/-- **Resolving keeps the tracked state**: the absolute form of `d` moves the state as `d` does. -/
theorem step_resolve (s : State) (d : CfiDirective) : step s (resolve s.cfa d) = step s d := by
  cases d <;> rfl

/-- Resolving a resolved list changes nothing. -/
theorem resolveFrom_resolveFrom (s : State) (ds : List CfiDirective) :
    resolveFrom s (resolveFrom s ds) = resolveFrom s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [resolveFrom, step_resolve, ih]
    rw [resolve_of_absolute (resolve_isRelative _ _)]

theorem resolveAll_resolveAll (init : Int) (ds : List CfiDirective) :
    resolveAll init (resolveAll init ds) = resolveAll init ds :=
  resolveFrom_resolveFrom _ _

/-- Every resolved directive is absolute. -/
theorem resolveFrom_absolute (s : State) (ds : List CfiDirective) :
    ∀ d ∈ resolveFrom s ds, d.isRelative = false := by
  induction ds generalizing s with
  | nil => simp [resolveFrom]
  | cons d ds ih =>
    intro e he
    simp only [resolveFrom, List.mem_cons] at he
    rcases he with rfl | he
    · exact resolve_isRelative _ _
    · exact ih _ e he

/-- **A procedure without relative directives is unchanged**, whatever the initial state. -/
theorem resolveFrom_of_absolute (s : State) (ds : List CfiDirective)
    (h : ∀ d ∈ ds, d.isRelative = false) : resolveFrom s ds = ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [resolveFrom, resolve_of_absolute h.1, ih _ h.2]

theorem resolveAll_of_absolute (init : Int) (ds : List CfiDirective)
    (h : ∀ d ∈ ds, d.isRelative = false) : resolveAll init ds = ds :=
  resolveFrom_of_absolute _ _ h

/-- `resolveOpsFrom` keeps the positions and resolves the directives as `resolveFrom`. -/
theorem resolveOpsFrom_eq {α : Type} (s : State) (ops : List (α × CfiDirective)) :
    resolveOpsFrom s ops = (ops.map (·.1)).zip (resolveFrom s (ops.map (·.2))) := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih => simp [resolveOpsFrom, resolveFrom, ih]

theorem resolveOps_eq {α : Type} (init : Int) (ops : List (α × CfiDirective)) :
    resolveOps init ops = (ops.map (·.1)).zip (resolveAll init (ops.map (·.2))) :=
  resolveOpsFrom_eq _ _

/-- `relative` is undone by `resolve` on absolute directives. -/
theorem resolve_relative {cfa : Int} {d : CfiDirective} (h : d.isRelative = false) :
    resolve cfa (relative cfa d) = d := by
  cases d <;> simp_all [relative, resolve, CfiDirective.isRelative] <;> omega

/-- The relative form moves the state as the directive does. -/
theorem step_relative (s : State) (d : CfiDirective) : step s (relative s.cfa d) = step s d := by
  cases d <;> simp [relative, step] <;> omega

/-- **Resolving the relative form of a procedure gives it back.** -/
theorem resolveFrom_relativeFrom (s : State) (ds : List CfiDirective)
    (h : ∀ d ∈ ds, d.isRelative = false) : resolveFrom s (relativeFrom s ds) = ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [relativeFrom, resolveFrom, resolve_relative h.1, step_relative, ih _ h.2]

/-- The length is kept. -/
theorem length_resolveFrom (s : State) (ds : List CfiDirective) :
    (resolveFrom s ds).length = ds.length := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => simp [resolveFrom, ih]

theorem length_resolveOps {α : Type} (init : Int) (ops : List (α × CfiDirective)) :
    (resolveOps init ops).length = ops.length := by
  rw [resolveOps_eq]; simp [resolveAll, length_resolveFrom]

end Cfi

end VerifiedAsm
