/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Names

/-!
# Rule tables of the structural specification

The rules of `Program.WellFormed` (`VerifiedAsm.Program.WellFormed`) that are tables or plain
predicates: the flags a custom section may have, the items a `@nobits` section may hold, the
sections each symbol type may be defined in, and the names `as` reads under a relocation
modifier. Each is defined once, here, as a decidable proposition written as the rule;
`Program.check` (`VerifiedAsm.Program.Check`) decides the same propositions, so the
specification owns them.
-/

@[expose] public section

namespace VerifiedAsm

open Names

/-! ## Section flags -/

/-- **Consistent section flags**: `merge` exactly when the entry size is positive, an entry size
below `2 ^ 31` (`as` warns at `2 ^ 31` and silently writes `1` for larger values), `strings`
only with `merge`, a `@nobits` section neither executable nor mergeable, and a mergeable section
not executable (its alignment padding must be zero bytes). -/
structure SectionFlags.Consistent (f : SectionFlags) : Prop where
  merge_iff : f.merge = true ↔ 0 < f.entsize
  entsize_lt : f.entsize < 2 ^ 31
  strings_merge : f.strings = true → f.merge = true
  nobits_exec : f.nobits = true → f.exec = false
  nobits_merge : f.nobits = true → f.merge = false
  merge_exec : f.merge = true → f.exec = false

instance (f : SectionFlags) : Decidable f.Consistent :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, g⟩ => ⟨a, b, c, d, e, g⟩, fun ⟨a, b, c, d, e, g⟩ => ⟨a, b, c, d, e, g⟩⟩

/-- The standard section families, to which `as` gives implied flags: a section named `f` or
`f.…`, for `f` the name of one of these, is in its family. -/
def SectionName.families : List SectionName := [.text, .data, .rodata, .bss, .tdata, .tbss]

/-- The family of a section name, if it is in one (`SectionName.families`). -/
def SectionName.familyOf? (n : String) : Option SectionName :=
  families.find? fun s => n == s.name || n.startsWith (s.name ++ ".")

/-- **Family flags**: a custom section in a standard family has exactly the family's flags,
except that a `.rodata.…` section may add merge flags (`merge`, `strings`, `entsize`). -/
def FamilyFlagsOk (n : String) (f : SectionFlags) : Prop :=
  match SectionName.familyOf? n with
  | none => True
  | some .rodata =>
    { f with merge := false, strings := false, entsize := 0 } = SectionName.rodata.flags
  | some fam => f = fam.flags

instance (n : String) (f : SectionFlags) : Decidable (FamilyFlagsOk n f) := by
  unfold FamilyFlagsOk; split <;> infer_instance

/-! ## Items -/

variable {A : Arch}

/-- **The items a `@nobits` section may hold**: zero fill, alignment, labels, comments and
`.comm` items; no data, instructions, `.loc` or CFI. -/
def Item.AllowedInNobits : Item A → Prop
  | .zero _ | .align .. | .kraken (.label _) | .comment _ | .comm _ => True
  | _ => False

instance (it : Item A) : Decidable it.AllowedInNobits := by
  cases it with
  | kraken d => cases d <;> unfold Item.AllowedInNobits <;> infer_instance
  | _ => unfold Item.AllowedInNobits; infer_instance

/-! ## Symbols -/

/-- **The sections a symbol of each type may be defined in**: a function in a code section that
is not thread-local, a `tlsObject` in a thread-local section, an object or untyped symbol in a
section that is not thread-local. -/
def SymType.AllowedIn : SymType → SectionName → Prop
  | .function, sec => sec.isCode = true ∧ sec.isTls = false
  | .tlsObject, sec => sec.isTls = true
  | .object, sec | .notype, sec => sec.isTls = false

instance (t : SymType) (sec : SectionName) : Decidable (t.AllowedIn sec) := by
  cases t <;> unfold SymType.AllowedIn <;> infer_instance

/-! ## Names under relocation modifiers -/

/-- **A name `as` reads under a relocation modifier** (`l@GOTPCREL`, `.long l@tpoff`): a plain
name, or one plain but for a leading `$` (`"$foo"@GOTPCREL`); when the printer quotes names
(`Arch.quotesInstrNames`, x86-64), any name without `,` or `;` (GNU `as` 2.41 and 2.46, in
instructions and data words; it reports junk after the quoted name for those two). -/
def ModifierNameOk (A : Arch) (l : String) : Prop :=
  isPlain l = true ∨ isDollarPlain l = true ∨
    (A.quotesInstrNames = true ∧ ',' ∉ l.toList ∧ ';' ∉ l.toList)

instance (l : String) : Decidable (ModifierNameOk A l) := by
  unfold ModifierNameOk; infer_instance

end VerifiedAsm
