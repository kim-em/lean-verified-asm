/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Names

/-!
# Rule tables of the structural specification

The rules of `Program.WellFormed` (`VerifiedAsm.Program.WellFormed`) that are tables, limits or
plain predicates: the reserved names and section names, the flags a custom section may have,
the items a `@nobits` or mergeable section may hold, the bounds on `.zero`, `.loc` and CFI
operands, the per-item size bound, the sections each symbol type may be defined in, the sizes
and alignments of symbols, the names `as` reads under a relocation modifier or in an
instruction, when a data word's value fits, and the file names `as` takes. Each is defined
once, here, as a decidable proposition or Boolean written as the rule; `Program.check`
(`VerifiedAsm.Program.Check`) decides the same definitions, so the specification owns them.
-/

@[expose] public section

namespace VerifiedAsm

open Names

variable {A : Arch}

/-- The largest alignment accepted, as a power of two (64 KiB). -/
def maxLog2Align : Nat := 16

/-! ## Reserved names -/

/-- Prefixes of names that `as` or the linker treat specially (special types, or sections they
generate), which custom sections may not use. -/
def reservedPrefixes : List String :=
  [".note", ".init", ".fini", ".preinit", ".ctors", ".dtors", ".debug", ".zdebug", ".line",
   ".stab", ".eh_frame", ".gcc_except_table", ".rel", ".gnu", ".symtab", ".strtab",
   ".shstrtab", ".dyn", ".got", ".plt", ".interp", ".hash", ".comment", ".group", ".lbss",
   ".ldata", ".lrodata", ".sbss", ".sdata", ".tm_clone_table", ".jcr", ".data1", ".rodata1",
   ".persistent", ".noinit", ".ctf", ".sframe", ".ltext"]

/-- Symbol names `as` treats specially: a reference to `_GLOBAL_OFFSET_TABLE_` becomes a
GOT-relative relocation (`R_X86_64_GOTPC…`) whatever the expression says. -/
def reservedNames : List String := ["_GLOBAL_OFFSET_TABLE_"]

/-- **Names no custom section may take**: the standard names (`SectionName.standardNames`) and
names starting with a reserved prefix (`reservedPrefixes`). -/
def reservedSection (n : String) : Bool :=
  SectionName.standardNames.contains n || reservedPrefixes.any (fun (q : String) => n.startsWith q)

/-- **The names no label may take**: the names of the program's sections and the standard
section names. -/
def Program.sectionNames (p : Program A) : List String :=
  p.sections.map (·.name.name) ++ SectionName.standardNames

/-- **The names no symbol may take**: the section names (`Program.sectionNames`), and the
sections the printer emits itself, `.note.GNU-stack` and `.note.gnu.property`. -/
def Program.symbolSectionNames (p : Program A) : List String :=
  p.sectionNames ++ [".note.GNU-stack", ".note.gnu.property"]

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
except that a section of the `.rodata` family may add merge flags (`merge`, `strings`,
`entsize`). The family of the exact name `.rodata` is `.rodata` too, so this predicate allows
merge flags on a custom section named `.rodata`; such a section is refused by the separate
reserved-name rule (`reservedSection`), not here. -/
def FamilyFlagsOk (n : String) (f : SectionFlags) : Prop :=
  match SectionName.familyOf? n with
  | none => True
  | some .rodata =>
    { f with merge := false, strings := false, entsize := 0 } = SectionName.rodata.flags
  | some fam => f = fam.flags

instance (n : String) (f : SectionFlags) : Decidable (FamilyFlagsOk n f) := by
  unfold FamilyFlagsOk; split <;> infer_instance

/-! ## Items -/

/-- **The items a `@nobits` section may hold**: zero fill, alignment, labels, comments and
`.comm` items; no data, instructions, `.loc` or CFI. -/
def Item.AllowedInNobits : Item A → Prop
  | .zero _ | .align .. | .kraken (.label _) | .comment _ | .comm _ => True
  | _ => False

instance (it : Item A) : Decidable it.AllowedInNobits := by
  cases it with
  | kraken d => cases d <;> unfold Item.AllowedInNobits <;> infer_instance
  | _ => unfold Item.AllowedInNobits; infer_instance

/-- **The padding an alignment item adds** at offset `off`: the bytes to the next multiple of
`2 ^ k`. -/
def alignPadding (k off : Nat) : Nat := (2 ^ k - off % 2 ^ k) % 2 ^ k

/-- **The items a mergeable section with entry size `e` may hold**: data bytes, zero fill,
labels, comments, `.comm` items, and alignments of at most `2 ^ maxLog2Align` that divide
`e`. -/
def MergeItemOk (e : Nat) : Item A → Prop
  | .kraken (.byteArray _) | .zero _ | .kraken (.label _) | .comment _ | .comm _ => True
  | .align k _ => k ≤ maxLog2Align ∧ e % 2 ^ k = 0
  | _ => False

instance (e : Nat) (it : Item A) : Decidable (MergeItemOk e it) := by
  cases it with
  | kraken d => cases d <;> unfold MergeItemOk <;> infer_instance
  | _ => unfold MergeItemOk; infer_instance

/-- **A `.zero` count `as` takes**: below `2 ^ 63` (it reads the count as signed). -/
def ZeroCountOk (n : Nat) : Prop := n < 2 ^ 63

instance (n : Nat) : Decidable (ZeroCountOk n) := by unfold ZeroCountOk; infer_instance

/-- **A section that takes line information** (`.loc`, and the instruction a `.loc` attaches
to): an allocated code section. -/
def SectionName.takesLines (s : SectionName) : Bool := s.isCode && s.flags.alloc

/-- **A `.loc` file number** of a program with `nfiles` files: one of them, numbered from 1. -/
def LocFileOk (nfiles f : Nat) : Prop := 0 < f ∧ f ≤ nfiles

instance (nfiles f : Nat) : Decidable (LocFileOk nfiles f) := by
  unfold LocFileOk; infer_instance

/-- **A `.loc` line and column**: a line from 1 (`as` emits no row for line 0) and below
`2 ^ 31` (`as` reads it as signed), a column below `2 ^ 32`. -/
def LocLineOk (l c : Nat) : Prop := 0 < l ∧ l < 2 ^ 31 ∧ c < 2 ^ 32

instance (l c : Nat) : Decidable (LocLineOk l c) := by unfold LocLineOk; infer_instance

/-- **The items that keep the alignment established before them**: labels, `.loc`, CFI,
comments, `.comm` items, empty zero fill and alignment items. -/
def Item.keepsAlign : Item A → Bool
  | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ | .zero 0 | .align .. => true
  | _ => false

/-- **An upper bound on the bytes an item occupies**: `Arch.maxInstrSize` for an instruction,
`2 ^ k - 1` for an alignment (of at most `2 ^ maxLog2Align`; a larger one is refused, and counts
0), the exact size of data and zero fill, and 0 for the rest. -/
def Item.sizeBound (A : Arch) : Item A → Nat
  | .kraken (.instr _) => A.maxInstrSize
  | .kraken (.byteArray b) => b.size
  | .kraken (.word w _) => w
  | .zero n => n
  | .align k _ => if k ≤ maxLog2Align then 2 ^ k - 1 else 0
  | _ => 0

/-! ## CFI operands -/

/-- **An offset `as` encodes in 32 bits** (signed). -/
def Int32Ok (o : Int) : Prop := -2 ^ 31 ≤ o ∧ o < 2 ^ 31

instance (o : Int) : Decidable (Int32Ok o) := by unfold Int32Ok; infer_instance

/-- **A CFI register number** `as` takes: below `2 ^ 16`. -/
def CfiRegOk (r : Nat) : Prop := r < 2 ^ 16

instance (r : Nat) : Decidable (CfiRegOk r) := by unfold CfiRegOk; infer_instance

/-- **An aligned CFI offset**: a multiple of `Arch.cfiOffsetAlign`, as a register save offset
must be (`as` rejects an unaligned one). -/
def CfiOffsetAligned (A : Arch) (o : Int) : Prop := o % (A.cfiOffsetAlign : Int) = 0

instance (o : Int) : Decidable (CfiOffsetAligned A o) := by
  unfold CfiOffsetAligned; infer_instance

/-- **An aligned CFA offset**: aligned (`CfiOffsetAligned`) when negative (`as` factors a
negative CFA offset by the data alignment, rounding it silently). -/
def CfaOffsetAligned (A : Arch) (o : Int) : Prop := o < 0 → CfiOffsetAligned A o

instance (o : Int) : Decidable (CfaOffsetAligned A o) := by
  unfold CfaOffsetAligned; infer_instance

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

/-- Whether a symbol is defined at a label (`Definition.atLabel`). -/
def Symbol.isAtLabel (s : Symbol) : Bool :=
  match s.definition with
  | some (.atLabel ..) => true
  | _ => false

/-- **A symbol `as` keeps the PLT relocation of `s@PLT` for** (`jmp` for a direct `jmp`, `inSec`
when the symbol's label is in a section of the jump's name): not a local symbol (`as` resolves
the reference, or makes it section-relative), and for a direct `jmp`, not a global symbol of
non-default visibility defined at a label in the jump's section (`as` resolves it). -/
def PltTargetOk (s : Symbol) (jmp : Bool) (inSec : Prop) : Prop :=
  s.binding ≠ .local ∧
    ¬ (jmp = true ∧ s.binding = .global ∧ s.visibility ≠ .default ∧ s.isAtLabel = true ∧ inSec)

instance (s : Symbol) (jmp : Bool) (inSec : Prop) [Decidable inSec] :
    Decidable (PltTargetOk s jmp inSec) := by
  unfold PltTargetOk; infer_instance

/-- `PltTargetOk` with the same-section test `b` needed only when neither value of it decides
the rule: it holds whatever the test if it holds when the label is in the section, and fails
whatever the test if it fails when the label is not. -/
theorem pltTargetOk_iff (s : Symbol) (jmp b : Bool) :
    PltTargetOk s jmp (b = true) ↔ PltTargetOk s jmp True ∨ (PltTargetOk s jmp False ∧ b = false) := by
  cases b <;> simp only [PltTargetOk] <;> simp +contextual

/-- **A symbol size** `as` writes (`st_size`, 64 bits). -/
def SizeFits (n : Nat) : Prop := n < 2 ^ 64

instance (n : Nat) : Decidable (SizeFits n) := by unfold SizeFits; infer_instance

/-- **The size of a common symbol** of binding `b`: below `2 ^ 63` if local (it is then
allocated in `.bss` by `.local` and `.comm`, whose size `as` reads as signed); otherwise only a
size in the symbol table (`SizeFits`). -/
def CommonSizeOk (b : Binding) (n : Nat) : Prop := if b = .local then n < 2 ^ 63 else SizeFits n

instance (b : Binding) (n : Nat) : Decidable (CommonSizeOk b n) := by
  unfold CommonSizeOk; infer_instance

/-- **The alignment of a common symbol**: a power of two of at most `2 ^ maxLog2Align` bytes. -/
def CommonAlignOk (a : Nat) : Prop := a.IsPowerOfTwo ∧ a ≤ 2 ^ maxLog2Align

/-- Decided by the bit test `a ≠ 0 ∧ a &&& (a - 1) = 0`. -/
instance (a : Nat) : Decidable (CommonAlignOk a) :=
  decidable_of_iff (a != 0 && a &&& (a - 1) == 0 && decide (a ≤ 2 ^ maxLog2Align)) (by
    simp only [CommonAlignOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      decide_eq_true_eq, ← Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo])

/-! ## Names -/

/-- **A name `as` reads under a relocation modifier** (`l@GOTPCREL`, `.long l@tpoff`): a plain
name, or one plain but for a leading `$` (`"$foo"@GOTPCREL`); when the printer quotes names
(`Arch.quotesInstrNames`, x86-64), any name without `,` or `;` (GNU `as` 2.41 and 2.46, in
instructions and data words; it reports junk after the quoted name for those two). -/
def ModifierNameOk (A : Arch) (l : String) : Prop :=
  isPlain l = true ∨ isDollarPlain l = true ∨
    (A.quotesInstrNames = true ∧ ∀ c ∈ l.toList, c ≠ ',' ∧ c ≠ ';')

/-- Decided by one loop over the characters (`List.any`, tail-recursive: a derived decider for
`∀ c ∈ l.toList`, `List.decidableBAll`, recurses once per character). -/
instance (l : String) : Decidable (ModifierNameOk A l) :=
  decidable_of_iff (isPlain l || isDollarPlain l ||
      (A.quotesInstrNames && !l.toList.any fun c => c == ',' || c == ';')) (by
    simp only [ModifierNameOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq, not_or, or_assoc])

/-- **A name an instruction may refer to**: a plain name (`Names.isPlain`), or, when the printer
quotes names (`Arch.quotesInstrNames`, x86-64), one not ending in `\` (GNU `as` 2.41 and 2.46
read its closing `\"` as an escaped quote in an instruction operand). -/
def InstrNameOk (A : Arch) (l : String) : Prop :=
  isPlain l = true ∨ (A.quotesInstrNames = true ∧ l.endsWith "\\" = false)

instance (l : String) : Decidable (InstrNameOk A l) := by unfold InstrNameOk; infer_instance

/-! ## Data words and files -/

/-- **The checker's fit test for a word of `n` bytes that `as` computes**, with a value bounded
by `bound`: words of 8 bytes or more are exempt (the test does not apply, and the predicate holds
whatever `bound` is, so it does not say the value is representable); a narrower word needs
`bound` below `2 ^ (8 * n - 1)` (signed, to be safe). -/
def WordFits (n bound : Nat) : Prop := 8 ≤ n ∨ bound < 2 ^ (8 * n - 1)

instance (n bound : Nat) : Decidable (WordFits n bound) := by
  unfold WordFits; infer_instance

/-- **A file name `as` takes in the DWARF file table**: non-empty, not ending in `/` (`as`
splits a name at its last `/`, and an empty basename ends the table), without NUL. -/
def FileNameOk (f : String) : Prop := f ≠ "" ∧ ¬ f.endsWith "/" ∧ '\x00' ∉ f.toList

/-- Decided by tail-recursive tests (`List.contains`). -/
instance (f : String) : Decidable (FileNameOk f) :=
  decidable_of_iff (!f.isEmpty && !f.endsWith "/" && !f.toList.contains '\x00') (by
    simp [FileNameOk, and_assoc])

end VerifiedAsm
