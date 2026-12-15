/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# CPU features

The optional CPU features that gate instruction forms. Everything else the library emits is in
the x86-64 baseline (which includes SSE and SSE2). The command line (`--features=`) and the
checker (`X86Asm.Check`) share this type.
-/

@[expose] public section

namespace X86Asm

/-- Optional CPU features that gate instruction forms. -/
inductive Feature where
  | popcnt
  /-- `lzcnt` (`LZCNT`, also known as `ABM`). -/
  | lzcnt
  /-- `tzcnt` and the other BMI1 instructions. -/
  | bmi1
  /-- `cmpxchg16b`. -/
  | cx16
  /-- `adcx` and `adox`. -/
  | adx
  /-- The BMI2 general-purpose instructions `mulx`, `rorx`, `shlx`, `sarx`, `shrx`. -/
  | bmi2
  /-- The FMA3 fused multiply-adds (`vfmadd`, `vfmsub`, `vfnmadd`, `vfnmsub`, scalar forms).
  They are VEX-encoded, so the CPU and the operating system must also support AVX (as on every
  processor with FMA3). -/
  | fma
  /-- `rdtscp` (CPUID `RDTSCP`; inline-asm templates only, see `InlineAsm.opaques`). -/
  | rdtscp
  deriving DecidableEq, Repr, Inhabited

/-- The spelling accepted on the command line, matched case-insensitively. -/
def Feature.parse? (s : String) : Option Feature :=
  match s.toLower with
  | "popcnt" => some .popcnt
  | "lzcnt" | "abm" => some .lzcnt
  | "bmi1" | "bmi" => some .bmi1
  | "cx16" => some .cx16
  | "adx" => some .adx
  | "bmi2" => some .bmi2
  | "fma" => some .fma
  | "rdtscp" => some .rdtscp
  | _ => none

/-- The canonical spelling. -/
def Feature.name : Feature → String
  | .popcnt => "popcnt" | .lzcnt => "lzcnt" | .bmi1 => "bmi1" | .cx16 => "cx16" | .adx => "adx"
  | .bmi2 => "bmi2" | .fma => "fma" | .rdtscp => "rdtscp"

instance : ToString Feature := ⟨Feature.name⟩

end X86Asm
