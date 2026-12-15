/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# AArch64 CPU features

The optional architecture features that gate instruction forms. Everything else the library
emits is in the Armv8.0-A baseline; the hint-space instructions (`bti`, `paciasp`, `autiasp`,
…) execute as `nop` without their features, so they need none. The command line and the
checker (`AArch64Asm.Check`) share this type. Milestone 20 adds `lse` and `rcpc`.
-/

@[expose] public section

namespace AArch64Asm

/-- Optional architecture features that gate instruction forms. -/
inductive Feature where
  /-- FEAT_PAuth: the authenticated returns `retaa` and `retab`. GNU `as` accepts them only
  after `.arch_extension pauth` (or a `-march` with it). -/
  | pauth
  deriving DecidableEq, Repr, Inhabited

/-- The spelling accepted on the command line, matched case-insensitively. -/
def Feature.parse? (s : String) : Option Feature :=
  match s.toLower with
  | "pauth" => some .pauth
  | _ => none

/-- The canonical spelling. -/
def Feature.name : Feature → String
  | .pauth => "pauth"

instance : ToString Feature := ⟨Feature.name⟩

end AArch64Asm
