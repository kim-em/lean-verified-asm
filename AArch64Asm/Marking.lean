/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.Pac
public import AArch64Asm.Frame.Function

/-!
# The property note's bits, and the printer (milestone 21, step 21.12)

```
print : CheckedProgram → (opts : PrintOptions := {}) → String
emit  : Target → Program → (opts : PrintOptions := {}) → Except (Array Error) String
```

`print` writes a checked program (`AArch64Asm.check`) as GNU `as` source: an `.arch_extension`
directive for each enabled feature (`pauth`, `lse` and `rcpc`, which `as` needs for
`retaa`/`retab`, the FEAT_LSE atomics and `ldapr`; `archExtensions`), then `Program.print`, with
undefined functions typed under `Target.typedImports` and the `.note.gnu.property` note of
`CheckedProgram.featureAnd`. Both are the target's: whatever `opts.typedImports` and
`opts.featureAnd` say is ignored, as on x86-64 (`X86Asm.print`). `emit` is `check`, then `print`.

**The bits** (`GNU_PROPERTY_AARCH64_FEATURE_1_AND`, bit 0 BTI and bit 1 PAC;
`AArch64.propertyMask`). Each is set exactly when the target asks for it and its check passes on
the checked program, so the checks mark the program rather than refuse it:

* BTI (`CheckedProgram.btiMarked`): `Target.bti` (`--bti`) and `Bti.btiIssues = []`, which holds
  exactly when the program meets `Bti.BtiSpec` (`btiIssues_eq_nil_iff`);
* PAC (`CheckedProgram.pacMarked`): `Target.pacRet` (`--pac-ret`) and `Pac.pacIssues = []`,
  which gives `Pac.PacSpec` (`pacIssues_sound`; the check is conservative).

With neither bit there is no note (`featureAnd_eq_none`). `bti_bit_iff` and `pac_bit_iff` state
the printed mask's bits; `bti_bit_spec` and `pac_bit_spec` give the specifications a set bit
means. Signing without the PAC bit is allowed: a frame may sign (`FrameConfig.pacRet`) under a
target without `pacRet`, and the PAC check then does not run.

**An omitted bit's reasons** (`CheckedProgram.markNotes`). A bit the target asks for and its
check refuses is omitted, as x86-64 omits SHSTK when its shadow-stack check finds an issue
(`X86Asm.CheckedProgram.featureAnd`); the program is still accepted and written. The CLI prints
the check's issues as notes on stderr, with exit 0 (`AArch64Asm.runProgram`), in the core's format
shared with x86-64's SHSTK reasons (`VerifiedAsm.reasonLines`): one line naming the option and
the count, then each issue's position and reason. The positions are the checked
program's, which is the input unless `check` relaxed a conditional branch (then the items after
it are shifted).

**For a Lean backend**, `Target.frame` and `Target.fnOptions` give the frame configuration and
the function options for the target, as x86-64's do: a protected frame under `stackProtector`, the
target's signing form under `pacRet` (unless the frame gives its own), and the BTI entry pad under
`bti` (`Frame.entryPad`: `bti c`, or the signing `paciasp`). A program built from the functions
`Frame.functionWith` emits with them passes the BTI and stack-protector checks under those
theorems' premises, not unconditionally. For BTI (`Frame.btiIssues_functionWith`, and
`Frame.btiIssues_checked` for a checked program), each code section is a sequence of such
functions with the entry pad (`Frame.Generated`), and every escaping code label is one's entry,
with addend 0; for `Frame.btiIssues_functionWith` also, every case of a declared bounds-checked
table is defined in code and avoids the reserved frame prefixes, which `check` discharges for
`Frame.btiIssues_checked`. For the stack protector (`Protector.protectorIssues_function`), each section is a
sequence of pieces the check accepts (`Protector.ProtPiece`), and `__stack_chk_fail` is declared
an imported global function (`Protector.FailImport`). Other code gets its bits from the checks
alone.

**One run of each check** (`CheckedProgram.marked`): the CLI writes the mask and prints the
reasons of a `MarkedProgram`, which runs each check the target asks for once and gives the mask
and the notes `featureAnd` and `markNotes` give (`MarkedProgram.featureAnd_eq`,
`MarkedProgram.notes_eq`, `MarkedProgram.print_eq`).
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm

namespace CheckedProgram

variable (c : CheckedProgram)

/-- **The BTI bit**: under `Target.bti`, when the BTI check finds nothing in the checked program. -/
def btiMarked : Bool := c.target.bti && (Bti.btiIssues c.target c.program).isEmpty

/-- **The PAC bit**: under `Target.pacRet`, when the PAC check finds nothing in the checked
program. -/
def pacMarked : Bool := c.target.pacRet.isSome && (Pac.pacIssues c.target c.program).isEmpty

/-- The property-note mask `print` writes: the BTI and PAC bits the checks justify, no note when
neither is set (`AArch64.propertyMask`). -/
def featureAnd : Option UInt32 := AArch64.propertyMask c.btiMarked c.pacMarked

/-- **The omitted bits' reasons**, as note lines (see the module documentation): under
`Target.bti` the BTI check's issues, under `Target.pacRet` the PAC check's; none when every bit
the target asks for is set (`markNotes_eq_nil`). -/
def markNotes : List String :=
  (if c.target.bti then
    reasonLines "--bti" "BTI" (Bti.btiIssues c.target c.program) Encode.escapeControl else []) ++
  (if c.target.pacRet.isSome then
    reasonLines "--pac-ret" "PAC" (Pac.pacIssues c.target c.program) Encode.escapeControl else [])

end CheckedProgram

/-- The checked program as GNU `as` source (see the module documentation): the `.arch_extension`
directives, then `Program.print`, with undefined functions typed under `Target.typedImports` and
the property note of `CheckedProgram.featureAnd` (whatever `opts.typedImports` and
`opts.featureAnd` say). -/
def print (c : CheckedProgram) (opts : PrintOptions := {}) : String :=
  archExtensions c.target.features ++
    c.program.print { opts with typedImports := c.target.typedImports, featureAnd := c.featureAnd }

/-- The property-note mask of the checks' results, each `none` when the target does not ask for
its check: a bit is set when its check ran and found nothing (`CheckedProgram.featureAnd`). -/
def markMask (bti pac : Option (List (Pos × String))) : Option UInt32 :=
  AArch64.propertyMask (bti.any List.isEmpty) (pac.any List.isEmpty)

/-- The note lines of the checks' results, each `none` when the target does not ask for its
check (`CheckedProgram.markNotes`). -/
def markLines (bti pac : Option (List (Pos × String))) : List String :=
  (match bti with
   | some is => reasonLines "--bti" "BTI" is Encode.escapeControl
   | none => []) ++
  (match pac with
   | some is => reasonLines "--pac-ret" "PAC" is Encode.escapeControl
   | none => [])

/-- A checked program with its property note's mask and its omitted bits' reasons, both from one
run of each check (`CheckedProgram.marked`): what the CLI writes and prints. The fields are the
mask and the notes `print` and `markNotes` give (`featureAnd_eq`, `notes_eq`), so every theorem
about those holds of them. -/
structure MarkedProgram where
  /-- The checked program. -/
  checked : CheckedProgram
  /-- The property note's mask. -/
  featureAnd : Option UInt32
  /-- The omitted bits' reasons, as note lines. -/
  notes : List String
  /-- The mask is `CheckedProgram.featureAnd`. -/
  featureAnd_eq : featureAnd = checked.featureAnd
  /-- The notes are `CheckedProgram.markNotes`. -/
  notes_eq : notes = checked.markNotes

/-- The checked program with its mask and notes, running the BTI check under `Target.bti` and the
PAC check under `Target.pacRet`, each once. -/
def CheckedProgram.marked (c : CheckedProgram) : MarkedProgram :=
  let bti := if c.target.bti then some (Bti.btiIssues c.target c.program) else none
  let pac := if c.target.pacRet.isSome then some (Pac.pacIssues c.target c.program) else none
  { checked := c, featureAnd := markMask bti pac, notes := markLines bti pac,
    featureAnd_eq := by
      simp only [bti, pac, markMask, CheckedProgram.featureAnd, CheckedProgram.btiMarked,
        CheckedProgram.pacMarked]
      cases c.target.bti <;> cases c.target.pacRet.isSome <;> rfl
    notes_eq := by
      simp only [bti, pac, markLines, CheckedProgram.markNotes]
      cases c.target.bti <;> cases c.target.pacRet.isSome <;> rfl }

/-- `print` with the marked program's mask. -/
def MarkedProgram.print (m : MarkedProgram) (opts : PrintOptions := {}) : String :=
  archExtensions m.checked.target.features ++
    m.checked.program.print { opts with typedImports := m.checked.target.typedImports,
                                        featureAnd := m.featureAnd }

/-- The marked program prints as its checked program does. -/
theorem MarkedProgram.print_eq (m : MarkedProgram) (opts : PrintOptions) :
    m.print opts = AArch64Asm.print m.checked opts := by
  unfold MarkedProgram.print AArch64Asm.print
  rw [m.featureAnd_eq]

/-- `check`, then `print`. -/
def emit (t : Target) (p : Program) (opts : PrintOptions := {}) : Except (Array Error) String :=
  (print · opts) <$> check t p

/-- A frame description for the target: protected under `Target.stackProtector`, and signed
under `Target.pacRet` with its form, unless the frame gives its own (`FrameConfig.pacRet`). -/
def Target.frame (t : Target) (cfg : Frame.FrameConfig) : Frame.FrameConfig :=
  { cfg with stackProtector := cfg.stackProtector || t.stackProtector,
             pacRet := cfg.pacRet <|> t.pacRet }

/-- The function options for the target: the BTI entry pad under `Target.bti`. -/
def Target.fnOptions (t : Target) : Frame.FnOptions := { bti := t.bti }

/-! ## What the note says -/

namespace CheckedProgram

variable (c : CheckedProgram)

/-- `print` is the core printer with the target's mask. -/
theorem print_eq (opts : PrintOptions) :
    print c opts = archExtensions c.target.features ++
      c.program.print { opts with typedImports := c.target.typedImports, featureAnd := c.featureAnd } :=
  rfl

/-- **The printed note**: the note lines `print` ends with are AArch64's note for the mask
`featureAnd`, none without one. -/
theorem noteLines_print (opts : PrintOptions) :
    Print.noteLines aarch64 { opts with typedImports := c.target.typedImports, featureAnd := c.featureAnd } =
      match c.featureAnd with
      | some m => AArch64.propertyNote ⟨AArch64.featureAndType, m⟩
      | none => [] := by
  unfold Print.noteLines
  cases c.featureAnd <;> rfl

theorem btiMarked_iff : c.btiMarked = true ↔ c.target.bti = true ∧ Bti.btiIssues c.target c.program = [] := by
  simp [btiMarked, List.isEmpty_iff]

theorem pacMarked_iff :
    c.pacMarked = true ↔ c.target.pacRet.isSome = true ∧ Pac.pacIssues c.target c.program = [] := by
  simp [pacMarked, List.isEmpty_iff]

/-- **The BTI bit decides the specification**: it is set exactly under `Target.bti` for a program
meeting `Bti.BtiSpec` (`btiIssues_eq_nil_iff`). -/
theorem btiMarked_iff_spec :
    c.btiMarked = true ↔ c.target.bti = true ∧ Bti.BtiSpec c.target c.program := by
  rw [btiMarked_iff, Bti.btiIssues_eq_nil_iff]

/-- **The PAC bit is sound**: it is set only under `Target.pacRet`, for a program meeting
`Pac.PacSpec` (`pacIssues_sound`). -/
theorem pacMarked_spec (h : c.pacMarked = true) :
    c.target.pacRet.isSome = true ∧ Pac.PacSpec c.target c.program :=
  have h := (c.pacMarked_iff).mp h
  ⟨h.1, Pac.pacIssues_sound h.2⟩

/-- **No note exactly when neither bit is set.** -/
theorem featureAnd_eq_none : c.featureAnd = none ↔ c.btiMarked = false ∧ c.pacMarked = false :=
  AArch64.propertyMask_eq_none _ _

/-- A printed mask has no bit but BTI and PAC (GCS is never set). -/
theorem featureAnd_lt {m : UInt32} (h : c.featureAnd = some m) : m.toNat < 4 :=
  (AArch64.propertyMask_bits _ _ m h).2.2

/-- A printed mask's bits are the two marks. -/
theorem featureAnd_bits {m : UInt32} (h : c.featureAnd = some m) :
    (m.toNat % 2 = 1 ↔ c.btiMarked = true) ∧ (m.toNat / 2 % 2 = 1 ↔ c.pacMarked = true) := by
  obtain ⟨hb, hp, _⟩ := AArch64.propertyMask_bits _ _ m h
  rw [hb, hp]
  constructor <;> constructor <;> intro h' <;> (try cases ‹Bool› ) <;> simp_all

/-- Whether the printed note declares bit `k` (0 BTI, 1 PAC). -/
def noteBit (k : Nat) : Prop := ∃ m, c.featureAnd = some m ∧ m.toNat / 2 ^ k % 2 = 1

/-- The printed note declares bit `k` exactly when the mark is set: with no note, neither is. -/
theorem noteBit_iff_marked :
    (c.noteBit 0 ↔ c.btiMarked = true) ∧ (c.noteBit 1 ↔ c.pacMarked = true) := by
  unfold noteBit
  cases h : c.featureAnd with
  | none =>
    have := (c.featureAnd_eq_none).mp h
    simp [this]
  | some m =>
    have := c.featureAnd_bits h
    simpa using this

/-- **The BTI bit is set exactly under `--bti` with the BTI check passing.** -/
theorem bti_bit_iff :
    c.noteBit 0 ↔ c.target.bti = true ∧ Bti.btiIssues c.target c.program = [] :=
  c.noteBit_iff_marked.1.trans c.btiMarked_iff

/-- **The PAC bit is set exactly under `--pac-ret` with the PAC check passing.** -/
theorem pac_bit_iff :
    c.noteBit 1 ↔ c.target.pacRet.isSome = true ∧ Pac.pacIssues c.target c.program = [] :=
  c.noteBit_iff_marked.2.trans c.pacMarked_iff

/-- **A printed BTI bit means `Bti.BtiSpec`**, and the BTI bit is printed for every program
meeting it under `--bti`. -/
theorem bti_bit_spec : c.noteBit 0 ↔ c.target.bti = true ∧ Bti.BtiSpec c.target c.program :=
  c.noteBit_iff_marked.1.trans c.btiMarked_iff_spec

/-- **A printed PAC bit means `Pac.PacSpec`.** -/
theorem pac_bit_spec (h : c.noteBit 1) : Pac.PacSpec c.target c.program :=
  (c.pacMarked_spec (c.noteBit_iff_marked.2.mp h)).2

/-- **No reasons exactly when every bit asked for is set**: the notes are empty exactly when the
BTI bit is set or not asked for, and so is the PAC bit. -/
theorem markNotes_eq_nil :
    c.markNotes = [] ↔ (c.target.bti = true → c.btiMarked = true) ∧
      (c.target.pacRet.isSome = true → c.pacMarked = true) := by
  simp only [markNotes, List.append_eq_nil_iff, btiMarked_iff, pacMarked_iff]
  constructor
  · rintro ⟨hb, hp⟩
    refine ⟨fun h => ⟨h, ?_⟩, fun h => ⟨h, ?_⟩⟩
    · simpa [h, reasonLines_eq_nil] using hb
    · simpa [h, reasonLines_eq_nil] using hp
  · rintro ⟨hb, hp⟩
    refine ⟨?_, ?_⟩
    · split
      · rename_i h; exact (reasonLines_eq_nil ..).mpr (hb h).2
      · rfl
    · split
      · rename_i h; exact (reasonLines_eq_nil ..).mpr (hp h).2
      · rfl

end CheckedProgram

end AArch64Asm
