/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/

/-!
# CPU features

The optional CPU features that gate instruction forms. Everything else the library emits is in
the x86-64 baseline (which includes SSE and SSE2). The command line (`--features=`) and the
checker (`LeanX86Asm.Check`) share this type.
-/

namespace LeanX86Asm

/-- Optional CPU features that gate instruction forms. -/
inductive Feature where
  | popcnt
  /-- `lzcnt` (`LZCNT`, also known as `ABM`). -/
  | lzcnt
  /-- `tzcnt` and the other BMI1 instructions. -/
  | bmi1
  /-- `cmpxchg16b`. -/
  | cx16
  deriving DecidableEq, Repr, Inhabited

/-- The spelling accepted on the command line, matched case-insensitively. -/
def Feature.parse? (s : String) : Option Feature :=
  match s.toLower with
  | "popcnt" => some .popcnt
  | "lzcnt" | "abm" => some .lzcnt
  | "bmi1" | "bmi" => some .bmi1
  | "cx16" => some .cx16
  | _ => none

/-- The canonical spelling. -/
def Feature.name : Feature → String
  | .popcnt => "popcnt" | .lzcnt => "lzcnt" | .bmi1 => "bmi1" | .cx16 => "cx16"

instance : ToString Feature := ⟨Feature.name⟩

end LeanX86Asm
