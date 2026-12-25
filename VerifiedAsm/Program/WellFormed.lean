/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Check
import Std.Data.HashSet.Lemmas

/-!
# The structural checker as a proposition

`Program.WellFormed p` states, as a conjunction of conditions on the program's sections, items,
labels and symbols, exactly when the structural checker accepts `p`:

`Program.check_eq_nil_iff : p.check = [] ↔ p.WellFormed`.

It has one field per pass of `Program.check`, each with its own equivalence (`sectionErrors_eq_nil_iff`, …),
so a program builder can establish well-formedness one condition at a time, without unfolding the
checker. Every condition is decidable; most are per section, per item or per symbol, and the
rest say that names are distinct (`List.Nodup`), that two labels are in one section, or that
one label comes after another (`List.Sublist`). Two conditions are state machines, as the
rules they check are: the CFI directives of each fragment (`cfiRun`, a small automaton that
tracks only what the rules need) and the line rows (`locFollowed`: each `.loc` is followed by an
instruction before the next `.loc`). The contents of mergeable sections are stated over the
fragment's bytes (`mergeBytes`, `MergeOk`), the alignment established at a label over the items
before it (`LabelAligned`), and section size bounds with a per-item bound (`Item.sizeBound`);
each is proved to agree with the checker's own computation.

Conditions about another part of the program are stated with the program's label definitions
(`Program.labels`) and its symbol table, not with the checker's tables. The symbol and
reference passes look names up in those tables, whose entries are the first definition of each
name; the equivalences for them assume the label and symbol names are distinct, which
`WellFormed` requires anyway (`labels`, `symbols`), so `check_eq_nil_iff` assumes nothing.

**What the specification shares with the checker.** A definition is used by both only if it is
a rule:

* A rule that is naturally a table or a plain predicate is defined once, as a decidable
  proposition or Boolean written to read as the rule, and the checker decides it. These are
  the specification's own vocabulary: the section flag rules (`SectionFlags.Consistent`,
  `FamilyFlagsOk`), the items `@nobits` sections allow (`Item.AllowedInNobits`), the sections
  each symbol type allows (`SymType.AllowedIn`) and the names read under modifiers
  (`ModifierNameOk`), in `VerifiedAsm.Program.Rules`; the name rules of
  `VerifiedAsm.Program.Names` (`validName`, `isPlain`, `isLocalLabel`), the comment and
  integer rules of `VerifiedAsm.Program.Basic` (`commentOk`, `intFits`); and the reserved
  names and sections (`Check.reservedNames`, `Check.reservedSection`, tables of names).
* Anything that produces diagnostics, returns error values or chooses what to check is the
  checker's alone. The specification states the rule as a proposition, and a lemma proves that
  the checker's function agrees: the names an instruction may refer to (`InstrNameOk`, against
  `Check.instrNameError`), the CFI operand bounds stated per directive (`CfiOperandsOk`, against
  `Check.cfiOffsets` and `Check.cfiCfaOffsets`), the contents of mergeable sections (`MergeOk`,
  against `Check.mergeContentsOk`), the alignment at labels (`LabelAligned`, against the label
  records) and section size bounds (`Item.sizeBound`, against `Check.itemBound`).

The architecture's hooks (`Arch.instrIssues`, `Arch.wordShape`, the reference lists) are the
architecture's specification; a declarative form predicate for `instrIssues` is issue #233.

`Program.check_eq_nil_iff` unfolds `Program.check` into its seven passes, so a pass added to the
checker breaks its proof, as does any change to what a pass accepts other than a change to the
rules above, which changes the specification itself.
-/

@[expose] public section

namespace VerifiedAsm

open Names Check

variable {A : Arch}

/-! ## Vocabulary -/

/-- The label an item defines, if it is a label. -/
def Item.label? : Item A → Option String
  | .kraken (.label l) => some l
  | _ => none

/-- The symbol a `.comm` item (`Item.comm`) names, if it is one. -/
def Item.comm? : Item A → Option String
  | .comm l => some l
  | _ => none

/-- The label definitions of a program in program order, with their sections. -/
def Program.labels (p : Program A) : List (String × SectionName) :=
  p.sections.flatMap fun s => s.items.filterMap fun it => it.label?.map (·, s.name)

/-- The names of the label definitions of a program, in program order. -/
def Program.labelNames (p : Program A) : List String := p.labels.map (·.1)

/-- The labels of a fragment's items with the alignment (as a power of two) established just
before each (`Check.alignAfter`): the largest alignment item in the run of labels, `.loc`, CFI,
comments, `.comm` items, empty zero fill and alignment items immediately before the label, `a`
counting as such an item before the first. -/
def labelAlignsFrom : Nat → List (Item A) → List (String × Nat)
  | _, [] => []
  | a, it :: its =>
    match it with
    | .kraken (.label l) => (l, alignAfter a it) :: labelAlignsFrom (alignAfter a it) its
    | _ => labelAlignsFrom (alignAfter a it) its

/-- Every label of the program, with the alignment established just before it in its fragment
(`labelAlignsFrom`), as the checker computes it. The specification states alignment with
`LabelAligned` instead (`labelAligned_iff`). -/
def Program.labelAligns (p : Program A) : List (String × Nat) :=
  p.sections.flatMap fun s => labelAlignsFrom 0 s.items

/-- The names of the program's `.comm` items (`Item.comm`), in program order. -/
def Program.commItems (p : Program A) : List String :=
  p.sections.flatMap fun s => s.items.filterMap Item.comm?

/-- The items of a program, in program order, with their sections. -/
def Program.flatItems (p : Program A) : List (SectionName × Item A) :=
  p.sections.flatMap fun s => s.items.map (s.name, ·)

/-- A custom section (`SectionName.custom`). -/
def SectionName.isCustom : SectionName → Bool
  | .custom .. => true
  | _ => false

/-! ## Sections -/

/-- **The section pass** (`Check.sectionErrors`): every custom section has a valid name
(`Names.validName`), not a reserved one (`Check.reservedSection`), with its family's flags
(`FamilyFlagsOk`) and consistent flags (`SectionFlags.Consistent`); and two custom sections of the
same name have the same flags. -/
structure SectionsOk (p : Program A) : Prop where
  names : ∀ s ∈ p.sections, s.name.isCustom = true →
    validName s.name.name = true ∧ reservedSection s.name.name = false ∧
      FamilyFlagsOk s.name.name s.name.flags ∧ s.name.flags.Consistent
  consistent : ∀ s ∈ p.sections, ∀ t ∈ p.sections, s.name.isCustom = true →
    t.name.isCustom = true → s.name.name = t.name.name → s.name.flags = t.name.flags

instance (p : Program A) : Decidable (SectionsOk p) :=
  decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-! ## Items -/

/-- An offset `as` encodes in 32 bits (signed). -/
def Int32Ok (o : Int) : Prop := -2 ^ 31 ≤ o ∧ o < 2 ^ 31

instance (o : Int) : Decidable (Int32Ok o) := by unfold Int32Ok; infer_instance

/-- The operands of a CFI directive are in range: registers below `2 ^ 16` and not the column of
the return-address signing state (`Arch.cfiRaStateReg`), `.cfi_negate_ra_state` only where the
architecture has that state; the offsets of `.cfi_def_cfa`, `.cfi_def_cfa_offset`,
`.cfi_offset`, `.cfi_rel_offset` and `.cfi_adjust_cfa_offset` in 32 bits (`Int32Ok`), and a
negative CFA offset (`.cfi_def_cfa`, `.cfi_def_cfa_offset`) a multiple of `Arch.cfiOffsetAlign`
(`as` factors it by the data alignment, rounding). -/
def CfiOperandsOk (A : Arch) (c : CfiDirective) : Prop :=
  (∀ r ∈ c.regs, r < 2 ^ 16 ∧ A.cfiRaStateReg ≠ some r) ∧
  (c = .negateRaState → A.cfiRaStateReg.isSome = true) ∧
  match c with
  | .defCfa _ o | .defCfaOffset o => Int32Ok o ∧ (o < 0 → o % (A.cfiOffsetAlign : Int) = 0)
  | .offset _ o | .relOffset _ o | .adjustCfaOffset o => Int32Ok o
  | _ => True

instance (c : CfiDirective) : Decidable (CfiOperandsOk A c) := by
  unfold CfiOperandsOk; cases c <;> infer_instance

/-- What the item pass requires of one item, in a section named `sec` of a program with `nfiles`
files, apart from the CFI state (`cfiRun`). -/
def ItemOk (A : Arch) (nfiles : Nat) (sec : SectionName) (it : Item A) : Prop :=
  (sec.isNobits = true → it.AllowedInNobits) ∧
  match it with
  | .kraken (.instr i) => sec.isCode = true ∧ A.instrIssues i = []
  | .align k _ => k ≤ maxLog2Align
  | .zero n => n < 2 ^ 63
  | .loc f l c =>
    sec.isCode = true ∧ sec.flags.alloc = true ∧ 0 < f ∧ f ≤ nfiles ∧ 0 < l ∧ l < 2 ^ 31 ∧
      c < 2 ^ 32
  | .cfi c => sec.isCode = true ∧ CfiOperandsOk A c
  | .comment t => commentOk t = true
  | _ => True

instance (nfiles : Nat) (sec : SectionName) (it : Item A) : Decidable (ItemOk A nfiles sec it) := by
  unfold ItemOk
  cases it with
  | kraken d => cases d <;> infer_instance
  | _ => infer_instance

/-- What a CFI directive `c` requires inside a procedure, in the state `st` the assembler tracks:
a `.cfi_restore_state` has a remembered state to restore; a `.cfi_offset` offset is a multiple of
`Arch.cfiOffsetAlign`; a relative directive, written as its absolute form (`Cfi.resolve`), has
that form's offset in `[-2 ^ 31, 2 ^ 31)` and aligned: always for `.cfi_rel_offset`, when
negative for `.cfi_adjust_cfa_offset`. -/
def ProcOk (A : Arch) (st : Cfi.State) : CfiDirective → Prop
  | .restoreState => st.saved ≠ []
  | .offset _ o => o % (A.cfiOffsetAlign : Int) = 0
  | .adjustCfaOffset d =>
    -2 ^ 31 ≤ st.cfa + d ∧ st.cfa + d < 2 ^ 31 ∧
      (st.cfa + d < 0 → (st.cfa + d) % (A.cfiOffsetAlign : Int) = 0)
  | .relOffset _ o =>
    -2 ^ 31 ≤ o - st.cfa ∧ o - st.cfa < 2 ^ 31 ∧ (o - st.cfa) % (A.cfiOffsetAlign : Int) = 0
  | _ => True

instance (st : Cfi.State) (c : CfiDirective) : Decidable (ProcOk A st c) := by
  cases c <;> unfold ProcOk <;> infer_instance

/-- One CFI directive of a fragment, from the state `st`: `none` outside a procedure, `some s`
inside one with the assembler's state `s`. The result is `none` when the directive is refused:
`.cfi_startproc` inside a procedure, any other directive outside one, or `ProcOk` failing. -/
def cfiAccept (A : Arch) : Option Cfi.State → CfiDirective → Option (Option Cfi.State)
  | none, .startproc => some (some { cfa := A.cfiInitialCfaOffset })
  | none, _ => none
  | some _, .startproc => none
  | some _, .endproc => some none
  | some st, c => if ProcOk A st c then some (some (Cfi.step st c)) else none

/-- The CFI directives of a fragment's items run from the state `st` (`cfiAccept`): the final
state, or `none` if a directive is refused. -/
def cfiRun (A : Arch) : Option Cfi.State → List (Item A) → Option (Option Cfi.State)
  | st, [] => some st
  | st, .cfi c :: its => (cfiAccept A st c).bind fun st' => cfiRun A st' its
  | st, _ :: its => cfiRun A st its

/-! ### Mergeable sections -/

/-- The bytes an item puts in a fragment of a mergeable section at offset `off`: its data, its
zero fill, or the zero padding of an alignment (of at most `2 ^ maxLog2Align`; a larger one is
refused, `MergeItemOk`). Labels, comments and `.comm` items put none, and other items are
refused. -/
def mergeItemBytes (off : Nat) : Item A → List UInt8
  | .kraken (.byteArray b) => b.data.toList
  | .zero n => List.replicate n 0
  | .align k _ =>
    if k ≤ maxLog2Align then List.replicate ((2 ^ k - off % 2 ^ k) % 2 ^ k) 0 else []
  | _ => []

/-- The bytes of a fragment of a mergeable section. -/
def mergeBytes (its : List (Item A)) : List UInt8 :=
  its.foldl (fun bs it => bs ++ mergeItemBytes bs.length it) []

/-- The items a mergeable section with entry size `e` may hold: data bytes, zero fill, labels,
comments, `.comm` items, and alignments of at most `2 ^ maxLog2Align` that divide `e`. -/
def MergeItemOk (e : Nat) : Item A → Prop
  | .kraken (.byteArray _) | .zero _ | .kraken (.label _) | .comment _ | .comm _ => True
  | .align k _ => k ≤ maxLog2Align ∧ e % 2 ^ k = 0
  | _ => False

instance (e : Nat) (it : Item A) : Decidable (MergeItemOk e it) := by
  cases it with
  | kraken d => cases d <;> unfold MergeItemOk <;> infer_instance
  | _ => unfold MergeItemOk; infer_instance

/-- **The contents of a fragment of a mergeable section are whole entries** (entry size
`s.flags.entsize`): only the items `MergeItemOk` allows, every label at an entry boundary, the
bytes a whole number of entries, and in a string section (`strings`) non-empty bytes ending with
an all-zero entry. -/
structure MergeOk (s : SectionName) (its : List (Item A)) : Prop where
  items : ∀ it ∈ its, MergeItemOk s.flags.entsize it
  labels : ∀ i (h : i < its.length), its[i].label?.isSome = true →
    (mergeBytes (its.take i)).length % s.flags.entsize = 0
  whole : (mergeBytes its).length % s.flags.entsize = 0
  strings : s.flags.strings = true → mergeBytes its ≠ [] →
    List.replicate s.flags.entsize 0 <:+ mergeBytes its

theorem ByteArray.toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  have hs : bs.size = bs.data.toList.length := by rw [Array.length_toList]; rfl
  induction h : bs.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop]
    have hi : ¬ i < bs.size := by omega
    have : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [hi, this]
  | succ n ih =>
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    have hi' : i < bs.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hi']
    obtain ⟨d⟩ := bs
    simp only [ByteArray.get!, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr
    simp [getElem!_pos d i (by simpa using hi')]

/-- The packed traversal of a byte array (`ByteArray.toList`) lists its bytes. -/
theorem ByteArray.toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, ByteArray.toList_loop_eq]

/-- The length of the trailing run of zero bytes. -/
def trailingZeros (bs : List UInt8) : Nat := (bs.reverse.takeWhile (· == 0)).length

theorem trailingZeros_append (b c : List UInt8) :
    trailingZeros (b ++ c) =
      if trailingZeros c = c.length then trailingZeros b + c.length else trailingZeros c := by
  simp only [trailingZeros, List.reverse_append, List.takeWhile_append, List.length_reverse]
  split <;> simp [*, Nat.add_comm]

theorem trailingZeros_replicate (n : Nat) : trailingZeros (List.replicate n 0) = n := by
  simp [trailingZeros]

theorem replicate_prefix_iff (a : UInt8) :
    ∀ (e : Nat) (m : List UInt8), List.replicate e a <+: m ↔ e ≤ (m.takeWhile (· == a)).length
  | 0, m => by simp
  | e + 1, [] => by simp
  | e + 1, x :: m => by
    rw [List.replicate_succ, List.cons_prefix_cons, replicate_prefix_iff a e m, List.takeWhile_cons]
    by_cases h : x = a
    · subst h; simp
    · have : (x == a) = false := by simpa using h
      simp [this, Ne.symm h]

theorem replicate_suffix_iff (e : Nat) (m : List UInt8) :
    List.replicate e 0 <:+ m ↔ e ≤ trailingZeros m := by
  rw [← List.reverse_prefix, List.reverse_replicate, replicate_prefix_iff]; rfl

theorem mergeBytes_append_singleton (xs : List (Item A)) (x : Item A) :
    mergeBytes (xs ++ [x]) = mergeBytes xs ++ mergeItemBytes (mergeBytes xs).length x := by
  simp [mergeBytes, List.foldl_append]

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons]; exact snoc _ x ih

theorem forall_snoc_iff {α : Type} (xs : List α) (x : α) (P : α → List α → Prop) :
    (∀ i (h : i < (xs ++ [x]).length), P (xs ++ [x])[i] ((xs ++ [x]).take i)) ↔
      (∀ i (h : i < xs.length), P xs[i] (xs.take i)) ∧ P x xs := by
  constructor
  · intro H
    refine ⟨fun i h => ?_, ?_⟩
    · have := H i (by simp; omega)
      rwa [List.getElem_append_left h, List.take_append_of_le_length (Nat.le_of_lt h)] at this
    · have := H xs.length (by simp)
      simpa using this
  · rintro ⟨H1, H2⟩ i h
    by_cases hi : i < xs.length
    · rw [List.getElem_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi)]
      exact H1 i hi
    · have : i = xs.length := by simp at h; omega
      subst this
      simpa using H2

/-- What the merge scan computes. -/
theorem mergeScan_spec (e : Nat) (its : List (Item A)) :
    let r := its.foldl (mergeStep e) {}
    r.off = (mergeBytes its).length ∧ r.zeros = trailingZeros (mergeBytes its) ∧
      (r.ok = true ↔ (∀ it ∈ its, MergeItemOk e it) ∧
        ∀ i (h : i < its.length), its[i].label?.isSome = true →
          (mergeBytes (its.take i)).length % e = 0) := by
  induction its using snoc_induction with
  | nil => simp [mergeBytes, trailingZeros]
  | snoc xs x ih =>
    obtain ⟨hoff, hz, hok⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, mergeBytes_append_singleton,
      List.mem_append, List.mem_singleton]
    rw [forall_snoc_iff xs x (fun it pre => it.label?.isSome = true →
      (mergeBytes pre).length % e = 0)]
    generalize xs.foldl (mergeStep e) {} = r at hoff hz hok
    have hall : (∀ it, it ∈ xs ∨ it = x → MergeItemOk e it) ↔
        (∀ it ∈ xs, MergeItemOk e it) ∧ MergeItemOk e x := by
      constructor
      · intro h; exact ⟨fun it hi => h it (.inl hi), h x (.inr rfl)⟩
      · rintro ⟨h1, h2⟩ it (hi | rfl)
        · exact h1 it hi
        · exact h2
    rw [hall]
    cases x with
    | kraken d =>
      cases d with
      | byteArray b =>
        refine ⟨?_, ?_, ?_⟩
        · simp [mergeStep, mergeItemBytes, hoff]
        · simp only [mergeStep, mergeItemBytes, trailingZeros_append, hz, ByteArray.toList_eq_data]
          have hs : b.data.size = b.size := rfl
          simp only [trailingZeros, beq_iff_eq, Array.length_toList, hs]
          split <;> rename_i h <;> simp [h]
        · simp [mergeStep, MergeItemOk, Item.label?, hok]
      | label l =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [mergeStep]; split <;> simp [mergeItemBytes, hoff]
        · simp only [mergeStep]; split <;> simp [mergeItemBytes, hz]
        · simp only [mergeStep]
          split
          · rename_i h
            simp only [Bool.false_eq_true, false_iff, not_and]
            intro _ _ hl
            simp [Item.label?, ← hoff] at hl
            simp_all
          · rename_i h
            simp only [MergeItemOk, Item.label?, Option.isSome_some, forall_const, and_true, hok]
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
            rw [← hoff]
            simp [h]
      | _ =>
        refine ⟨?_, ?_, ?_⟩ <;> simp [mergeStep, mergeItemBytes, MergeItemOk, hoff, hz]
    | zero n =>
      refine ⟨?_, ?_, ?_⟩
      · simp [mergeStep, mergeItemBytes, hoff]
      · simp [mergeStep, mergeItemBytes, trailingZeros_append, trailingZeros_replicate, hz]
      · simp [mergeStep, MergeItemOk, Item.label?, hok]
    | align k f =>
      by_cases hk : k ≤ maxLog2Align
      · have hk' : ¬ k > maxLog2Align := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp [mergeStep, mergeItemBytes, hk, hk', hoff]
        · simp [mergeStep, mergeItemBytes, hk, hk', trailingZeros_append, trailingZeros_replicate,
            hz, hoff]
        · simp only [mergeStep, MergeItemOk, Item.label?, hk, hk', ite_false, hok, Bool.and_eq_true,
            beq_iff_eq, Option.isSome_none, Bool.false_eq_true, false_implies,
            and_true, true_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
          · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · have hk' : k > maxLog2Align := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp [mergeStep, mergeItemBytes, hk, hk', hoff]
        · simp [mergeStep, mergeItemBytes, hk, hk', hz]
        · simp [mergeStep, MergeItemOk, hk']
          intro _ h; omega
    | comment t =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [mergeStep, mergeItemBytes, MergeItemOk, Item.label?, hoff, hz, hok]
    | comm l =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [mergeStep, mergeItemBytes, MergeItemOk, Item.label?, hoff, hz, hok]
    | loc => refine ⟨?_, ?_, ?_⟩ <;> simp [mergeStep, mergeItemBytes, MergeItemOk, hoff, hz]
    | cfi => refine ⟨?_, ?_, ?_⟩ <;> simp [mergeStep, mergeItemBytes, MergeItemOk, hoff, hz]

theorem mergeStep_ok_false (e : Nat) {st : MergeScan} (h : st.ok = false) (it : Item A) :
    (mergeStep e st it).ok = false := by
  cases it with
  | kraken d => cases d <;> simp [mergeStep, h] <;> split <;> simp [h]
  | align k f => simp only [mergeStep]; split <;> simp [h]
  | _ => simp [mergeStep, h]

theorem foldl_mergeStep_ok_false (e : Nat) :
    ∀ (its : List (Item A)) (st : MergeScan), st.ok = false →
      (its.foldl (mergeStep e) st).ok = false
  | [], _, h => h
  | it :: its, st, h => foldl_mergeStep_ok_false e its _ (mergeStep_ok_false e h it)

/-- The merge scan stops at the first refused item without changing whether it accepts, and
otherwise is the fold. -/
theorem mergeRun_eq (e : Nat) :
    ∀ (its : List (Item A)) (st : MergeScan),
      (mergeRun e st its).ok = (its.foldl (mergeStep e) st).ok ∧
        ((mergeRun e st its).ok = true → mergeRun e st its = its.foldl (mergeStep e) st)
  | [], st => by simp [mergeRun]
  | it :: its, st => by
    by_cases h : st.ok = true
    · simp only [mergeRun, h, ↓reduceIte, List.foldl_cons]
      exact mergeRun_eq e its _
    · have h' : st.ok = false := by simpa using h
      simp only [mergeRun, h', Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
        foldl_mergeStep_ok_false e its _ (mergeStep_ok_false e h' it), false_implies, and_true]

theorem mergeContentsOk_eq_fold (s : SectionName) (its : List (Item A)) :
    mergeContentsOk s its = (s.flags.entsize == 0 ||
      let r := its.foldl (mergeStep s.flags.entsize) {}
      r.ok && r.off % s.flags.entsize == 0 &&
        (!s.flags.strings || r.off == 0 || s.flags.entsize ≤ r.zeros)) := by
  obtain ⟨h1, h2⟩ := mergeRun_eq s.flags.entsize its {}
  unfold mergeContentsOk
  dsimp only
  cases hr : (mergeRun s.flags.entsize {} its).ok
  · rw [hr] at h1
    simp [← h1]
  · have h3 : (its.foldl (mergeStep s.flags.entsize) {}).ok = true := by rw [← h1]; exact hr
    rw [h2 hr, h3]

theorem mergeContentsOk_iff (s : SectionName) (its : List (Item A)) (he : 0 < s.flags.entsize) :
    mergeContentsOk s its = true ↔ MergeOk s its := by
  obtain ⟨hoff, hz, hok⟩ := mergeScan_spec s.flags.entsize its
  have he' : (s.flags.entsize == 0) = false := by simp; omega
  rw [mergeContentsOk_eq_fold]
  simp only [he', Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, hoff, hz, hok]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, h3, fun hs hne => ?_⟩
    rcases h4 with (h | h) | h
    · simp [hs] at h
    · exact absurd (List.length_eq_zero_iff.mp h) hne
    · exact (replicate_suffix_iff _ _).mpr h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    cases hs : s.flags.strings
    · exact .inl (.inl rfl)
    · by_cases hne : mergeBytes its = []
      · exact .inl (.inr (by simp [hne]))
      · exact .inr ((replicate_suffix_iff _ _).mp (h4 hs hne))

/-- `mergeContentsOk` decides `MergeOk` when the entry size is positive; it accepts every
fragment when it is zero (which `SectionFlags.Consistent` refuses with `merge`). -/
theorem mergeContentsOk_iff' (s : SectionName) (its : List (Item A)) :
    mergeContentsOk s its = true ↔ (0 < s.flags.entsize → MergeOk s its) := by
  by_cases he : s.flags.entsize = 0
  · simp [mergeContentsOk, he]
  · rw [mergeContentsOk_iff s its (by omega)]
    exact ⟨fun h _ => h, fun h => h (by omega)⟩

instance (s : SectionName) (its : List (Item A)) : Decidable (MergeOk s its) :=
  if he : 0 < s.flags.entsize then decidable_of_iff _ (mergeContentsOk_iff s its he)
  else decidable_of_iff (_ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- **The item pass on one fragment** (`Check.sectionItemErrors`): the contents of a mergeable
section with a positive entry size are whole entries (`MergeOk`); every item is as `ItemOk`
requires; and the CFI directives are accepted (`cfiRun`), ending outside a procedure. -/
structure FragmentOk (A : Arch) (nfiles : Nat) (s : Section A) : Prop where
  merge : s.name.flags.merge = true → 0 < s.name.flags.entsize → MergeOk s.name s.items
  items : ∀ it ∈ s.items, ItemOk A nfiles s.name it
  cfi : cfiRun A none s.items = some none

instance (nfiles : Nat) (s : Section A) : Decidable (FragmentOk A nfiles s) :=
  decidable_of_iff ((s.name.flags.merge = true → mergeContentsOk s.name s.items = true) ∧
      (∀ it ∈ s.items, ItemOk A nfiles s.name it) ∧ cfiRun A none s.items = some none)
    (by simp only [mergeContentsOk_iff']
        exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩)

/-! ## Labels -/

/-- **The label pass** (`Check.labelDefs`): labels are defined at most once, and each is a valid
name, not reserved (`Check.reservedNames`) and not a section name. -/
structure LabelsOk (p : Program A) : Prop where
  nodup : p.labelNames.Nodup
  names : ∀ l ∈ p.labelNames, validName l = true ∧ l ∉ reservedNames ∧
    l ∉ p.sections.map (·.name.name) ++ SectionName.standardNames

instance (p : Program A) : Decidable (LabelsOk p) :=
  decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-! ## Symbols -/

/-- The items that keep the alignment established before them: labels, `.loc`, CFI, comments,
`.comm` items, empty zero fill and alignment items. -/
def Item.keepsAlign : Item A → Bool
  | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ | .zero 0 | .align .. => true
  | _ => false

/-- An alignment item of at least `2 ^ k`. -/
def Item.AlignsTo (k : Nat) : Item A → Prop
  | .align j _ => k ≤ j
  | _ => False

instance (k : Nat) (it : Item A) : Decidable (it.AlignsTo k) := by
  cases it <;> unfold Item.AlignsTo <;> infer_instance

/-- The items `pre` establish an alignment of `2 ^ k` at their end: `k = 0`, or an alignment
item of at least `2 ^ k` is among the alignment-keeping items (`Item.keepsAlign`) that end
`pre`. -/
def AlignedAfter (k : Nat) (pre : List (Item A)) : Prop :=
  k = 0 ∨ ∃ it ∈ pre.reverse.takeWhile Item.keepsAlign, it.AlignsTo k

instance (k : Nat) (pre : List (Item A)) : Decidable (AlignedAfter k pre) := by
  unfold AlignedAfter; infer_instance

/-- A label `n` of `p` is aligned to `2 ^ k`: it is the item `i` of a fragment whose items before
it establish that alignment (`AlignedAfter`). -/
def LabelAligned (p : Program A) (n : String) (k : Nat) : Prop :=
  ∃ s ∈ p.sections, ∃ i, i < s.items.length ∧ (s.items[i]?.bind Item.label?) = some n ∧
    AlignedAfter k (s.items.take i)

instance (p : Program A) (n : String) (k : Nat) : Decidable (LabelAligned p n k) := by
  unfold LabelAligned; infer_instance

/-- The size of the symbol `n` defined at a label of section `sec` is acceptable: below `2 ^ 64`
bytes, or up to a label `e` that is `n` or defined after it in a section of the same name and
flags. -/
def SizeOk (p : Program A) (n : String) (sec : SectionName) : SymSize → Prop
  | .bytes b => b < 2 ^ 64
  | .untilLabel e => e = n ∨ List.Sublist [(n, sec), (e, sec)] p.labels

instance (p : Program A) (n : String) (sec : SectionName) (sz : SymSize) :
    Decidable (SizeOk p n sec sz) := by
  cases sz <;> unfold SizeOk <;> infer_instance

/-- What the symbol pass requires of one symbol: a valid name, not reserved, not a local label
(`.L…`), not a section name (`Check.symbolSectionNames`); default visibility if local; and, by
its definition:

* undefined: not local;
* common: no label of its name, not weak, an `object`, a size below `2 ^ 63` if local and
  `2 ^ 64` otherwise, an alignment that is a power of two of at most `2 ^ maxLog2Align` bytes;
* at a label: the label is defined, in a section its type allows (`SymType.AllowedIn`), the
  alignment `2 ^ k` has `k ≤ maxLog2Align` and is established before the label
  (`LabelAligned`), and the size is acceptable (`SizeOk`). -/
def SymbolOk (p : Program A) (s : Symbol) : Prop :=
  validName s.name = true ∧ s.name ∉ reservedNames ∧ isLocalLabel s.name = false ∧
  s.name ∉ symbolSectionNames p ∧ (s.binding = .local → s.visibility = .default) ∧
  match s.definition with
  | none => s.binding ≠ .local
  | some (.common size align) =>
    s.name ∉ p.labelNames ∧ s.binding ≠ .weak ∧ s.type = .object ∧
      size < (if s.binding = .local then 2 ^ 63 else 2 ^ 64) ∧ align.IsPowerOfTwo ∧
      align ≤ 2 ^ maxLog2Align
  | some (.atLabel size k) =>
    ∃ x ∈ p.labels, x.1 = s.name ∧ s.type.AllowedIn x.2 ∧ k ≤ maxLog2Align ∧
      LabelAligned p s.name k ∧ SizeOk p s.name x.2 size

instance (p : Program A) (s : Symbol) : Decidable (SymbolOk p s) := by
  unfold SymbolOk
  rcases s with ⟨n, b, v, t, _ | ⟨sz, k⟩ | ⟨size, align⟩⟩ <;> simp only <;> infer_instance

/-- **The symbol pass** (`Check.symbolErrors`): symbol names are distinct, every symbol is as
`SymbolOk` requires, every label that is not local (`.L…`) is the label of a symbol defined at it,
and every `.comm` item names a common symbol, at most one item per symbol. -/
structure SymbolsOk (p : Program A) : Prop where
  nodup : (p.symbols.map (·.name)).Nodup
  symbols : ∀ s ∈ p.symbols, SymbolOk p s
  labels : ∀ l ∈ p.labelNames, isLocalLabel l = false →
    ∃ s ∈ p.symbols, s.name = l ∧ isAtLabel s = true
  comm : ∀ l ∈ p.commItems, ∃ s ∈ p.symbols, s.name = l ∧ s.isCommon = true
  commNodup : p.commItems.Nodup

instance (p : Program A) : Decidable (SymbolsOk p) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-! ## References -/

/-- `l` is defined in the program or is one of its symbols, and is not reserved. -/
def RefOk (p : Program A) (l : String) : Prop :=
  (l ∈ p.labelNames ∨ l ∈ p.symbols.map (·.name)) ∧ l ∉ reservedNames

instance (p : Program A) (l : String) : Decidable (RefOk p l) := by
  unfold RefOk; infer_instance

/-- A name `l` under a relocation modifier (`tls` for a TLS one): a symbol, of type `tlsObject`
exactly when the modifier is a TLS one, whose name `as` reads there (`ModifierNameOk`),
not reserved. -/
def ModRefOk (A : Arch) (p : Program A) (l : String) (tls : Bool) : Prop :=
  (∃ s ∈ p.symbols, s.name = l ∧ (s.type = .tlsObject ↔ tls = true)) ∧
    ModifierNameOk A l ∧ l ∉ reservedNames

instance (p : Program A) (l : String) (tls : Bool) : Decidable (ModRefOk A p l tls) := by
  unfold ModRefOk; infer_instance

/-- A name `l` under `@PLT` in an instruction of section `sec` (`jmp` for a direct `jmp`): not a
local symbol, and for a direct `jmp`, not a global symbol of non-default visibility defined at a
label in a section of `sec`'s name (`as` resolves those references itself). -/
def PltRefOk (p : Program A) (sec : SectionName) (l : String) (jmp : Bool) : Prop :=
  ∀ s ∈ p.symbols, s.name = l → s.binding ≠ .local ∧
    ¬ (jmp = true ∧ s.binding = .global ∧ s.visibility ≠ .default ∧ isAtLabel s = true ∧
      ∃ x ∈ p.labels, x.1 = l ∧ x.2.name = sec.name)

instance (p : Program A) (sec : SectionName) (l : String) (jmp : Bool) :
    Decidable (PltRefOk p sec l jmp) := by
  unfold PltRefOk; infer_instance

/-- A thread-local name: a label in a TLS section, or a `tlsObject` symbol. -/
def IsTlsName (p : Program A) (l : String) : Prop :=
  (∃ x ∈ p.labels, x.1 = l ∧ x.2.isTls = true) ∨
    ∃ s ∈ p.symbols, s.name = l ∧ s.type = .tlsObject

instance (p : Program A) (l : String) : Decidable (IsTlsName p l) := by
  unfold IsTlsName; infer_instance

/-- The labels `a` and `b` are defined in the same section. -/
def SameSection (p : Program A) (a b : String) : Prop :=
  ∃ x ∈ p.labels, x.1 = a ∧ ∃ y ∈ p.labels, y.1 = b ∧ x.2 = y.2

instance (p : Program A) (a b : String) : Decidable (SameSection p a b) := by
  unfold SameSection; infer_instance

/-- A value bounded by `bound` fits a word of `n` bytes that `as` computes (signed, to be safe;
words of 8 bytes or more always fit). -/
def WordFits (n bound : Nat) : Prop := 8 ≤ n ∨ bound < 2 ^ (8 * n - 1)

instance (n bound : Nat) : Decidable (WordFits n bound) := by
  unfold WordFits; infer_instance

/-- An upper bound on the bytes an item occupies: `Arch.maxInstrSize` for an instruction,
`2 ^ k - 1` for an alignment (of at most `2 ^ maxLog2Align`; a larger one is refused, and counts
0), the exact size of data and zero fill, and 0 for the rest. -/
def Item.sizeBound (A : Arch) : Item A → Nat
  | .kraken (.instr _) => A.maxInstrSize
  | .kraken (.byteArray b) => b.size
  | .kraken (.word w _) => w
  | .zero n => n
  | .align k _ => if k ≤ maxLog2Align then 2 ^ k - 1 else 0
  | _ => 0

/-- The checker's bound is `Item.sizeBound`. -/
theorem itemBound_eq_sizeBound : itemBound A = Item.sizeBound A := by
  funext it
  cases it with
  | kraken d => cases d <;> rfl
  | _ => rfl

/-- The bound on the size of the sections named `name`: the sum of `Item.sizeBound` over the
items of all their fragments. -/
def Program.sectionBound (p : Program A) (name : String) : Nat :=
  ((p.sections.filter (·.name.name == name)).map fun s =>
    (s.items.map (Item.sizeBound A)).sum).sum

/-- A name an instruction may refer to: a plain name (`Names.isPlain`), or, when the printer
quotes names (`Arch.quotesInstrNames`, x86-64), one not ending in `\` (`as` would read the
closing quote as escaped). -/
def InstrNameOk (A : Arch) (l : String) : Prop :=
  isPlain l = true ∨ (A.quotesInstrNames = true ∧ l.endsWith "\\" = false)

instance (l : String) : Decidable (InstrNameOk A l) := by unfold InstrNameOk; infer_instance

/-- The checker's name check (`Check.instrNameError`) accepts exactly `InstrNameOk`. -/
theorem instrNameError_eq_none_iff (l : String) :
    instrNameError A l = none ↔ InstrNameOk A l := by
  unfold instrNameError InstrNameOk
  cases isPlain l <;> cases A.quotesInstrNames <;> cases l.endsWith "\\" <;> simp

/-- What the reference pass requires of an instruction `i` in section `sec`: every name it
refers to is acceptable (`RefOk`) and printable in an instruction (`InstrNameOk`); its
names under modifiers (`ModRefOk`) and `@PLT` (`PltRefOk`) are acceptable; both labels of each
label difference are in the same section; and no name it refers to without a TLS modifier is
thread-local. -/
def InstrRefsOk (A : Arch) (p : Program A) (sec : SectionName) (i : A.Instr) : Prop :=
  (∀ l ∈ A.instrRefs i, RefOk p l ∧ InstrNameOk A l) ∧
  (∀ m ∈ A.instrModRefs i, ModRefOk A p m.1 m.2) ∧
  (∀ m ∈ A.instrPltRefs i, PltRefOk p sec m.1 m.2) ∧
  (∀ d ∈ A.instrDiffs i, SameSection p d.1 d.2) ∧
  (∀ l ∈ A.instrPlainRefs i, ¬ IsTlsName p l)

instance (p : Program A) (sec : SectionName) (i : A.Instr) : Decidable (InstrRefsOk A p sec i) := by
  unfold InstrRefsOk; infer_instance

/-- What the reference pass requires of a data word of `n` bytes with value `e` in section `sec`,
by its shape (`Arch.wordShape`): a supported shape; a constant that fits; for `sym + a` and
`sym + a - .`, an acceptable name, not thread-local, and for `sym + a - .` with `sym` defined in
`sec`, a value that fits by the section's bound plus `|a|`; for a modified symbol, an acceptable
name under its modifier; for `a - b`, acceptable names in the same section, with a value that
fits by their section's bound. -/
def WordOk (A : Arch) (p : Program A) (sec : SectionName) (n : Nat) (e : A.Const) : Prop :=
  match A.wordShape n e with
  | none => False
  | some (.constant v) => intFits n v = true
  | some (.abs l _) => RefOk p l ∧ ¬ IsTlsName p l
  | some (.pcRel l a) =>
    RefOk p l ∧ ¬ IsTlsName p l ∧ ((l, sec) ∈ p.labels → WordFits n (p.sectionBound sec.name + a.natAbs))
  | some (.modified _ tls l _) => ModRefOk A p l tls
  | some (.diff a b) =>
    RefOk p a ∧ RefOk p b ∧ SameSection p a b ∧
      ∀ x ∈ p.labels, x.1 = a → WordFits n (p.sectionBound x.2.name)

instance (p : Program A) (sec : SectionName) (n : Nat) (e : A.Const) :
    Decidable (WordOk A p sec n e) := by
  unfold WordOk; split <;> infer_instance

/-- What the reference pass requires of an item in section `sec`. -/
def ItemRefsOk (A : Arch) (p : Program A) (sec : SectionName) : Item A → Prop
  | .kraken (.instr i) => InstrRefsOk A p sec i
  | .kraken (.word n e) => WordOk A p sec n e
  | _ => True

instance (p : Program A) (sec : SectionName) (it : Item A) : Decidable (ItemRefsOk A p sec it) := by
  cases it with
  | kraken d => cases d <;> unfold ItemRefsOk <;> infer_instance
  | _ => unfold ItemRefsOk; infer_instance

/-! ## Files and line information -/

/-- A file name `as` takes in the DWARF file table: non-empty, not ending in `/`, without NUL. -/
def FileNameOk (f : String) : Prop := f ≠ "" ∧ ¬ f.endsWith "/" ∧ '\x00' ∉ f.toList

instance (f : String) : Decidable (FileNameOk f) := by
  unfold FileNameOk; infer_instance

/-- An item `.loc` consumes or replaces: an instruction or another `.loc`. -/
def isLocOrInstr : Item A → Bool
  | .loc .. | .kraken (.instr _) => true
  | _ => false

/-- If the first of the items is a `.loc`, the next instruction or `.loc` after it is an
instruction in an allocated code section. -/
def locFollowed : List (SectionName × Item A) → Bool
  | (_, .loc ..) :: rest =>
    match rest.find? (isLocOrInstr ·.2) with
    | some (sec, .kraken (.instr _)) => sec.isCode && sec.flags.alloc
    | _ => false
  | _ => true

/-! ## The specification -/

/-- **A program the structural checker accepts** (`Program.check_eq_nil_iff`), pass by pass. -/
structure Program.WellFormed (p : Program A) : Prop where
  /-- Section names and flags (`Check.sectionErrors`). -/
  sections : SectionsOk p
  /-- Items, fragment by fragment (`Check.itemErrors`). -/
  items : ∀ s ∈ p.sections, FragmentOk A p.files.length s
  /-- Label definitions (`Check.labelDefs`). -/
  labels : LabelsOk p
  /-- The symbol table, labels that are not local, `.comm` items (`Check.symbolErrors`). -/
  symbols : SymbolsOk p
  /-- References and data words (`Check.referenceErrors`). -/
  references : ∀ s ∈ p.sections, ∀ it ∈ s.items, ItemRefsOk A p s.name it
  /-- File names (`Check.fileErrors`). -/
  files : ∀ f ∈ p.files, FileNameOk f
  /-- Line rows (`Check.locErrors`): each `.loc` is followed by an instruction, in an allocated
  code section, before the next `.loc`. -/
  locs : ∀ i < p.flatItems.length, locFollowed (p.flatItems.drop i) = true

/-! ## Scans -/

namespace Check

theorem scan_cons_snd_eq_nil {σ α : Type} (step : σ → α → σ × List CheckError) (s : σ) (x : α)
    (xs : List α) :
    (scan step s (x :: xs)).2 = [] ↔ (step s x).2 = [] ∧ (scan step (step s x).1 xs).2 = [] := by
  simp [scan]

theorem scan_cons_fst {σ α : Type} (step : σ → α → σ × List CheckError) (s : σ) (x : α)
    (xs : List α) : (scan step s (x :: xs)).1 = (scan step (step s x).1 xs).1 := rfl

/-! ## Labels -/

theorem labelNameErrors_eq_nil (secNames : List String) (pos : Pos) (l : String) :
    labelNameErrors secNames pos l = [] ↔
      validName l = true ∧ l ∉ reservedNames ∧ l ∉ secNames := by
  simp [labelNameErrors]

/-- The label scan reports nothing exactly when the labels are new and distinct, with names the
checker accepts. -/
theorem labelScan_iff (secNames : List String) :
    ∀ (xs : List (String × LabelDef)) (defs : Std.HashMap String LabelDef),
      (scan (labelStep secNames) defs xs).2 = [] ↔
        (xs.map (·.1)).Nodup ∧ (∀ y ∈ xs, defs.contains y.1 = false) ∧
          ∀ y ∈ xs, validName y.1 = true ∧ y.1 ∉ reservedNames ∧ y.1 ∉ secNames
  | [], _ => by simp [scan]
  | (l, d) :: xs, defs => by
    rw [scan_cons_snd_eq_nil, labelScan_iff secNames xs]
    by_cases hc : defs.contains l
    · simp only [labelStep, hc, ↓reduceIte, List.append_eq_nil_iff, reduceCtorEq, and_false,
        false_and, false_iff, not_and]
      intro _ hfresh
      exact absurd hc (by simp [hfresh (l, d) (by simp)])
    · have hc' : defs.contains l = false := by simpa using hc
      simp only [labelStep, hc', Bool.false_eq_true, ↓reduceIte, labelNameErrors_eq_nil]
      constructor
      · rintro ⟨hn, hnd, hfresh, hnames⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨y, hy, he⟩ => by
            have := hfresh y hy
            simp [Std.HashMap.contains_insert, he] at this, hnd⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hc'
          · have := hfresh y hy
            rw [Std.HashMap.contains_insert] at this
            simp only [Bool.or_eq_false_iff] at this
            exact this.2
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hn
          · exact hnames y hy
      · rintro ⟨hnd, hfresh, hnames⟩
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        refine ⟨hnames (l, d) (by simp), hnd.2, fun y hy => ?_, fun y hy => hnames y (by simp [hy])⟩
        rw [Std.HashMap.contains_insert]
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun he => hnd.1 ⟨y, hy, he.symm⟩, hfresh y (by simp [hy])⟩

/-- On distinct new labels, the label scan's table maps each label to its record. -/
theorem labelScan_get (secNames : List String) :
    ∀ (xs : List (String × LabelDef)) (defs : Std.HashMap String LabelDef),
      (xs.map (·.1)).Nodup → (∀ y ∈ xs, defs.contains y.1 = false) → ∀ l d,
        (scan (labelStep secNames) defs xs).1[l]? = some d ↔
          (l, d) ∈ xs ∨ (l ∉ xs.map (·.1) ∧ defs[l]? = some d)
  | [], _, _, _, _, _ => by simp [scan]
  | (l, d) :: xs, defs, hnd, hfresh, l', d' => by
    rw [scan_cons_fst]
    have hc : defs.contains l = false := hfresh (l, d) (by simp)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [labelStep, hc, Bool.false_eq_true, ↓reduceIte]
    rw [labelScan_get secNames xs _ hnd.2 (fun y hy => by
      rw [Std.HashMap.contains_insert]
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun he => hnd.1 ⟨y, hy, he.symm⟩, hfresh y (by simp [hy])⟩)]
    rw [Std.HashMap.getElem?_insert]
    by_cases h : l = l'
    · subst h
      have hn : l ∉ xs.map (·.1) := fun hm => by
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact hnd.1 ⟨y, hy, he⟩
      have hn' : ∀ d'', (l, d'') ∉ xs := fun d'' hm => hn (List.mem_map.mpr ⟨_, hm, rfl⟩)
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and, List.map_cons, not_or]
      constructor
      · rintro (h | ⟨-, rfl⟩)
        · exact absurd h (hn' d')
        · exact Or.inl (Or.inl rfl)
      · rintro ((rfl | h) | ⟨⟨h, -⟩, -⟩)
        · exact Or.inr ⟨hn, rfl⟩
        · exact absurd h (hn' d')
        · exact absurd trivial h
    · have h1 : (l == l') = false := by simpa using h
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.map_cons,
        not_or]
      constructor
      · rintro (h' | ⟨h', h''⟩)
        · exact Or.inl (Or.inr h')
        · exact Or.inr ⟨⟨Ne.symm h, h'⟩, h''⟩
      · rintro ((⟨rfl, -⟩ | h') | ⟨⟨-, h'⟩, h''⟩)
        · exact absurd rfl h
        · exact Or.inl h'
        · exact Or.inr ⟨h', h''⟩

theorem flatMap_zipIdx_fst {α β : Type} (f : α × Nat → List β) (h : ∀ a i j, f (a, i) = f (a, j)) :
    ∀ (l : List α) (k : Nat), (l.zipIdx k).flatMap f = l.flatMap (fun a => f (a, 0))
  | [], _ => rfl
  | a :: l, k => by
    simp only [List.zipIdx_cons, List.flatMap_cons, flatMap_zipIdx_fst f h l (k + 1), h a k 0]

theorem fragmentLabels_sec (sec : SectionName) (si : Nat) :
    ∀ (a : Nat) (xs : List (Item A × Nat)),
      (fragmentLabels sec si a xs).map (fun r => (r.1, r.2.2.1)) =
        (xs.map (·.1)).filterMap fun it => it.label?.map (·, sec)
  | _, [] => rfl
  | a, (it, ii) :: xs => by
    cases it with
    | kraken d =>
      cases d <;> simp [fragmentLabels, Item.label?, fragmentLabels_sec sec si _ xs]
    | _ => simp [fragmentLabels, Item.label?, fragmentLabels_sec sec si _ xs]

theorem fragmentLabels_align (sec : SectionName) (si : Nat) :
    ∀ (a : Nat) (xs : List (Item A × Nat)),
      (fragmentLabels sec si a xs).map (fun r => (r.1, r.2.2.2)) =
        labelAlignsFrom a (xs.map (·.1))
  | _, [] => rfl
  | a, (it, ii) :: xs => by
    cases it with
    | kraken d =>
      cases d <;> simp [fragmentLabels, labelAlignsFrom, fragmentLabels_align sec si _ xs]
    | _ => simp [fragmentLabels, labelAlignsFrom, fragmentLabels_align sec si _ xs]

theorem mem_fragmentLabels (sec : SectionName) (si : Nat) {l : String} {ii : Nat} :
    ∀ (a : Nat) (xs : List (Item A × Nat)), ((.kraken (.label l) : Item A), ii) ∈ xs →
      ∃ al, (l, Pos.item si ii, sec, al) ∈ fragmentLabels sec si a xs
  | _, [], h => by simp at h
  | a, (it, ii') :: xs, h => by
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨alignAfter a (.kraken (.label l)), by simp only [fragmentLabels]; exact List.mem_cons_self⟩
    · obtain ⟨al, hal⟩ := mem_fragmentLabels sec si (alignAfter a it) xs h
      refine ⟨al, ?_⟩
      cases it with
      | kraken d => cases d <;> simp [fragmentLabels, hal]
      | _ => simp [fragmentLabels, hal]

theorem map_labelRecords {γ : Type} (π : String × LabelDef → γ)
    (π' : String × Pos × SectionName × Nat → γ)
    (h : ∀ l pos sec al rank, π (l, { pos, sec, rank, align := al }) = π' (l, pos, sec, al)) :
    ∀ (L : List (String × Pos × SectionName × Nat)) (k : Nat),
      ((L.zipIdx k).map fun ((l, pos, sec, align), rank) =>
        ((l, { pos, sec, rank, align }) : String × LabelDef)).map π = L.map π'
  | [], _ => rfl
  | (l, pos, sec, al) :: L, k => by
    simp only [List.zipIdx_cons, List.map_cons, h, map_labelRecords π π' h L (k + 1)]

/-- The checker's label records are the program's labels, with their sections. -/
theorem labelRecords_sec (p : Program A) :
    (labelRecords p).map (fun r => (r.1, r.2.sec)) = p.labels := by
  rw [labelRecords, map_labelRecords _ (fun r => (r.1, r.2.2.1)) (fun _ _ _ _ _ => rfl),
    List.map_flatMap]
  simp only [fragmentLabels_sec]
  rw [flatMap_zipIdx_fst _ (fun _ _ _ => rfl)]
  simp [Program.labels, List.zipIdx_map_fst]

/-- The checker's label records are the program's labels, with their alignments. -/
theorem labelRecords_align (p : Program A) :
    (labelRecords p).map (fun r => (r.1, r.2.align)) = p.labelAligns := by
  rw [labelRecords, map_labelRecords _ (fun r => (r.1, r.2.2.2)) (fun _ _ _ _ _ => rfl),
    List.map_flatMap]
  simp only [fragmentLabels_align]
  rw [flatMap_zipIdx_fst _ (fun _ _ _ => rfl)]
  simp [Program.labelAligns, List.zipIdx_map_fst]

theorem labelRecords_names (p : Program A) : (labelRecords p).map (·.1) = p.labelNames := by
  rw [Program.labelNames, ← labelRecords_sec, List.map_map]; rfl

/-- A record's rank is its index. -/
theorem labelRecords_rank (p : Program A) {i : Nat} {r : String × LabelDef}
    (h : (labelRecords p)[i]? = some r) : r.2.rank = i := by
  simp only [labelRecords, List.getElem?_map, List.getElem?_zipIdx] at h
  revert h
  cases (p.sections.zipIdx.flatMap fun (s, si) => fragmentLabels s.name si 0 s.items.zipIdx)[i]? <;>
    simp
  rintro rfl; rfl

/-- Each label item has a record, at its position. -/
theorem mem_labelRecords (p : Program A) {si ii : Nat} {s : Section A} {l : String}
    (hs : p.sections[si]? = some s) (hi : s.items[ii]? = some (.kraken (.label l))) :
    ∃ d, (l, d) ∈ labelRecords p ∧ d.pos = .item si ii ∧ d.sec = s.name := by
  obtain ⟨al, hal⟩ := mem_fragmentLabels s.name si 0 s.items.zipIdx
    (List.mem_zipIdx_iff_getElem?.mpr hi)
  have hm : (l, Pos.item si ii, s.name, al) ∈
      p.sections.zipIdx.flatMap fun (s, si) => fragmentLabels s.name si 0 s.items.zipIdx :=
    List.mem_flatMap.mpr ⟨(s, si), List.mem_zipIdx_iff_getElem?.mpr hs, hal⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨{ pos := .item si ii, sec := s.name, rank := k, align := al }, ?_, rfl, rfl⟩
  simp only [labelRecords, List.mem_map]
  exact ⟨((l, Pos.item si ii, s.name, al), k), List.mem_zipIdx_iff_getElem?.mpr hk, rfl⟩

end Check

/-- **The label pass** reports nothing exactly when `LabelsOk` holds. -/
theorem labelDefs_snd_eq_nil_iff (p : Program A) : (labelDefs p).2 = [] ↔ LabelsOk p := by
  rw [labelDefs, labelScan_iff, labelRecords_names]
  constructor
  · rintro ⟨hnd, -, h⟩
    refine ⟨hnd, fun l hl => ?_⟩
    rw [← labelRecords_names] at hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    exact h y hy
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun _ _ => by simp, fun y hy => h y.1 ?_⟩
    rw [← labelRecords_names]
    exact List.mem_map_of_mem hy

/-- On distinct labels, the checker's label table maps each label to its record. -/
theorem labelDefs_get {p : Program A} (h : p.labelNames.Nodup) (l : String) (d : LabelDef) :
    (labelDefs p).1[l]? = some d ↔ (l, d) ∈ labelRecords p := by
  rw [labelDefs, labelScan_get _ _ _ (by rw [labelRecords_names]; exact h) (fun _ _ => by simp)]
  simp

theorem eq_of_mem_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: t, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') h.1
    · exact eq_of_mem_of_nodup_map h.2 ha' hb' he

/-- **A program without label errors defines each label once**: two label items of the same
label are the same item. -/
theorem Program.label_unique_of_labelsOk {p : Program A} (h : LabelsOk p) {si ii si' ii' : Nat}
    {s s' : Section A} {l : String} (hs : p.sections[si]? = some s)
    (hi : s.items[ii]? = some (.kraken (.label l))) (hs' : p.sections[si']? = some s')
    (hi' : s'.items[ii']? = some (.kraken (.label l))) : si' = si ∧ ii' = ii := by
  obtain ⟨d, hd, hp, -⟩ := mem_labelRecords p hs hi
  obtain ⟨d', hd', hp', -⟩ := mem_labelRecords p hs' hi'
  have hnd : ((labelRecords p).map (·.1)).Nodup := by rw [labelRecords_names]; exact h.nodup
  have := eq_of_mem_of_nodup_map hnd hd hd' rfl
  simp only [Prod.mk.injEq, true_and] at this
  rw [← this, hp] at hp'
  simp only [Pos.item.injEq] at hp'
  exact ⟨hp'.1.symm, hp'.2.symm⟩

/-- **A well-formed program defines each label once**: two label items of the same label are
the same item. The checker refuses a second definition (`duplicateLabel`). -/
theorem Program.label_unique {p : Program A} (h : p.check = []) {si ii si' ii' : Nat}
    {s s' : Section A} {l : String} (hs : p.sections[si]? = some s)
    (hi : s.items[ii]? = some (.kraken (.label l))) (hs' : p.sections[si']? = some s')
    (hi' : s'.items[ii']? = some (.kraken (.label l))) : si' = si ∧ ii' = ii := by
  simp only [Program.check, List.append_eq_nil_iff] at h
  exact label_unique_of_labelsOk ((labelDefs_snd_eq_nil_iff p).mp h.1.1.1.1.2) hs hi hs' hi'

theorem fst_mem_of_mem_zipIdx {α : Type} {l : List α} {x : α × Nat} (h : x ∈ l.zipIdx) : x.1 ∈ l :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

theorem map_zipIdx_fst {α β : Type} (f : α × Nat → β) (h : ∀ a i j, f (a, i) = f (a, j)) :
    ∀ (l : List α) (k : Nat), (l.zipIdx k).map f = l.map (fun a => f (a, 0))
  | [], _ => rfl
  | a :: l, k => by
    simp only [List.zipIdx_cons, List.map_cons, map_zipIdx_fst f h l (k + 1), h a k 0]

/-! ## Files -/

theorem forall_mem_zipIdx_fst {α : Type} {P : α → Prop} (l : List α) (k : Nat) :
    (∀ x ∈ l.zipIdx k, P x.1) ↔ ∀ a ∈ l, P a := by
  rw [← List.forall_mem_map (f := Prod.fst) (P := P), List.zipIdx_map_fst]

/-- **The file pass** reports nothing exactly when every file name is acceptable. -/
theorem fileErrors_eq_nil_iff (p : Program A) :
    fileErrors p = [] ↔ ∀ f ∈ p.files, FileNameOk f := by
  rw [fileErrors, List.filterMap_eq_nil_iff,
    ← forall_mem_zipIdx_fst (P := FileNameOk) p.files 0]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  obtain ⟨f, i⟩ := x
  simp only [FileNameOk]
  by_cases h1 : f = "" <;> by_cases h2 : f.endsWith "/" = true <;>
    by_cases h3 : '\x00' ∈ f.toList <;> simp [h1, h2, h3, String.isEmpty_iff]

/-! ## Sections -/

theorem customSectionErrors_eq_nil (pos : Pos) (n : String) (f : SectionFlags) :
    customSectionErrors pos n f = [] ↔ validName n = true ∧ reservedSection n = false ∧
      FamilyFlagsOk n f ∧ f.Consistent := by
  simp [customSectionErrors]

theorem sectionStep_of_not_custom {seen : Std.HashMap String SectionFlags} {s : Section A}
    {si : Nat} (h : s.name.isCustom = false) : sectionStep seen (s, si) = (seen, []) := by
  obtain ⟨name, items⟩ := s
  cases name <;> first | rfl | simp [SectionName.isCustom] at h

/-- What the section pass requires of one custom section, apart from consistency. -/
abbrev CustomOk (s : Section A) : Prop :=
  validName s.name.name = true ∧ reservedSection s.name.name = false ∧
    FamilyFlagsOk s.name.name s.name.flags ∧ s.name.flags.Consistent

/-- The section scan from the table `seen`. -/
theorem sectionScan_iff :
    ∀ (xs : List (Section A × Nat)) (seen : Std.HashMap String SectionFlags),
      (scan sectionStep seen xs).2 = [] ↔
        (∀ x ∈ xs, x.1.name.isCustom = true →
          CustomOk x.1 ∧ ∀ f, seen[x.1.name.name]? = some f → f = x.1.name.flags) ∧
        (∀ x ∈ xs, ∀ y ∈ xs, x.1.name.isCustom = true → y.1.name.isCustom = true →
          x.1.name.name = y.1.name.name → x.1.name.flags = y.1.name.flags)
  | [], _ => by simp [scan]
  | (s, si) :: xs, seen => by
    rw [scan_cons_snd_eq_nil]
    by_cases hc : s.name.isCustom = true
    · obtain ⟨name, items⟩ := s
      cases name with
      | custom n f =>
        have key : ∀ (seen' : Std.HashMap String SectionFlags),
            (∀ m g, seen'[m]? = some g ↔ (m = n ∧ g = f) ∨ (m ≠ n ∧ seen[m]? = some g)) →
            (∀ g, seen[n]? = some g → g = f) →
            ((scan sectionStep seen' xs).2 = [] ↔
              (∀ x ∈ xs, x.1.name.isCustom = true →
                CustomOk x.1 ∧ ∀ g, seen[x.1.name.name]? = some g → g = x.1.name.flags) ∧
              (∀ x ∈ xs, x.1.name.isCustom = true → x.1.name.name = n → x.1.name.flags = f) ∧
              (∀ x ∈ xs, ∀ y ∈ xs, x.1.name.isCustom = true → y.1.name.isCustom = true →
                x.1.name.name = y.1.name.name → x.1.name.flags = y.1.name.flags)) := by
          intro seen' hseen hnf
          rw [sectionScan_iff xs seen']
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun x hx hxc => ⟨(h1 x hx hxc).1, fun g hg => ?_⟩,
              fun x hx hxc hxn => ?_, h2⟩
            · by_cases hm : x.1.name.name = n
              · rw [hm] at hg
                rw [hnf g hg]
                exact (h1 x hx hxc).2 f ((hseen _ _).mpr (Or.inl ⟨hm, rfl⟩))
              · exact (h1 x hx hxc).2 g ((hseen _ _).mpr (Or.inr ⟨hm, hg⟩))
            · exact ((h1 x hx hxc).2 f ((hseen _ _).mpr (Or.inl ⟨hxn, rfl⟩))).symm
          · rintro ⟨h1, h2, h3⟩
            refine ⟨fun x hx hxc => ⟨(h1 x hx hxc).1, fun g hg => ?_⟩, h3⟩
            rcases (hseen _ _).mp hg with ⟨hm, rfl⟩ | ⟨hm, hg'⟩
            · exact (h2 x hx hxc hm).symm
            · exact (h1 x hx hxc).2 g hg'
        have hx : (sectionStep seen ({ name := .custom n f, items }, si)).2 = [] ↔
            CustomOk ({ name := .custom n f, items } : Section A) ∧
              ∀ g, seen[n]? = some g → g = f := by
          cases h : seen[n]? <;> simp [sectionStep, h, customSectionErrors_eq_nil, CustomOk,
            SectionName.name, SectionName.flags]
        have hseen' : (∀ g, seen[n]? = some g → g = f) → ∀ m g,
            (sectionStep seen ({ name := .custom n f, items }, si)).1[m]? = some g ↔
              (m = n ∧ g = f) ∨ (m ≠ n ∧ seen[m]? = some g) := by
          intro hf m g
          cases h : seen[n]? with
          | none =>
            simp only [sectionStep, h, Std.HashMap.getElem?_insert, beq_iff_eq]
            by_cases hm : m = n
            · subst hm; simp [eq_comm]
            · simp [hm, Ne.symm hm]
          | some f' =>
            have := hf f' h
            subst this
            simp only [sectionStep, h]
            by_cases hm : m = n
            · subst hm; simp [h, eq_comm]
            · simp [hm]
        rw [hx]
        constructor
        · rintro ⟨⟨hn, hf⟩, hrest⟩
          obtain ⟨h1, h2, h3⟩ := (key _ (hseen' hf) hf).mp hrest
          refine ⟨fun x' hx' hxc => ?_, fun x' hx' y hy hxc hyc hname => ?_⟩
          · rcases List.mem_cons.mp hx' with rfl | hx'
            · exact ⟨hn, hf⟩
            · exact h1 x' hx' hxc
          · rcases List.mem_cons.mp hx' with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy
            · rfl
            · exact (h2 y hy hyc hname.symm).symm
            · exact h2 x' hx' hxc hname
            · exact h3 x' hx' y hy hxc hyc hname
        · rintro ⟨h1, h2⟩
          have hx0 := h1 _ List.mem_cons_self rfl
          refine ⟨hx0, (key _ (hseen' hx0.2) hx0.2).mpr ⟨fun x' hx' hxc =>
            h1 x' (List.mem_cons_of_mem _ hx') hxc, fun x' hx' hxc hxn => ?_,
            fun x' hx' y hy => h2 x' (List.mem_cons_of_mem _ hx') y (List.mem_cons_of_mem _ hy)⟩⟩
          exact h2 x' (List.mem_cons_of_mem _ hx') _ List.mem_cons_self hxc rfl hxn
      | _ => simp [SectionName.isCustom] at hc
    · have hc' : s.name.isCustom = false := by simpa using hc
      rw [sectionStep_of_not_custom hc', sectionScan_iff xs seen]
      constructor
      · rintro ⟨-, h1, h2⟩
        refine ⟨fun x hx hxc => ?_, fun x hx y hy hxc hyc => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hc'] at hxc
          · exact h1 x hx hxc
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hc'] at hxc
          · rcases List.mem_cons.mp hy with rfl | hy
            · simp [hc'] at hyc
            · exact h2 x hx y hy hxc hyc
      · rintro ⟨h1, h2⟩
        exact ⟨rfl, fun x hx => h1 x (List.mem_cons_of_mem _ hx),
          fun x hx y hy => h2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

/-- **The section pass** reports nothing exactly when `SectionsOk` holds. -/
theorem sectionErrors_eq_nil_iff (p : Program A) : sectionErrors p = [] ↔ SectionsOk p := by
  rw [sectionErrors, sectionScan_iff]
  simp only [Std.HashMap.getElem?_empty, reduceCtorEq, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs hc => ?_, fun s hs t ht hsc htc hn => ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      exact h1 (s, i) (List.mem_zipIdx_iff_getElem?.mpr hi) hc
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
      exact h2 (s, i) (List.mem_zipIdx_iff_getElem?.mpr hi) (t, j)
        (List.mem_zipIdx_iff_getElem?.mpr hj) hsc htc hn
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => h1 x.1 (fst_mem_of_mem_zipIdx hx),
      fun x hx y hy => h2 x.1 (fst_mem_of_mem_zipIdx hx) y.1 (fst_mem_of_mem_zipIdx hy)⟩

/-! ## Line information -/

/-- The next instruction or `.loc` of the items is an instruction in an allocated code
section. -/
def locTargetOk (ys : List (SectionName × Item A)) : Bool :=
  match ys.find? (isLocOrInstr ·.2) with
  | some (sec, .kraken (.instr _)) => sec.isCode && sec.flags.alloc
  | _ => false

theorem forall_drop_cons {α : Type} (P : List α → Prop) (x : α) (ys : List α) :
    (∀ i < (x :: ys).length, P ((x :: ys).drop i)) ↔ P (x :: ys) ∧ ∀ i < ys.length, P (ys.drop i) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simp; omega)⟩
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact h i (by simpa using hi)

/-- Every `.loc` of the items is followed as `locFollowed` requires. -/
def AllFollowed (ys : List (SectionName × Item A)) : Prop :=
  ∀ i < ys.length, locFollowed (ys.drop i) = true

theorem allFollowed_cons (y : SectionName × Item A) (ys : List (SectionName × Item A)) :
    AllFollowed (y :: ys) ↔ locFollowed (y :: ys) = true ∧ AllFollowed ys :=
  forall_drop_cons (fun ys => locFollowed ys = true) y ys

/-- The `.loc` scan from the pending `.loc`, with its final check. -/
theorem locScan_iff :
    ∀ (xs : List (Pos × SectionName × Item A)) (pending : Option Pos),
      (scan locStep pending xs).2 ++
          (match (scan locStep pending xs).1 with
            | some lp => [⟨lp, .locNotConsumed⟩]
            | none => []) = [] ↔
        (pending.isSome = true → locTargetOk (xs.map (·.2)) = true) ∧ AllFollowed (xs.map (·.2))
  | [], pending => by
    cases pending <;> simp [scan, locTargetOk, AllFollowed]
  | (pos, sec, it) :: xs, pending => by
    have ih := locScan_iff xs
    simp only [scan, List.append_assoc, List.append_eq_nil_iff] at ih ⊢
    rw [List.map_cons, allFollowed_cons]
    show _ ↔ (pending.isSome = true → locTargetOk ((sec, it) :: xs.map (·.2)) = true) ∧
      locFollowed ((sec, it) :: xs.map (·.2)) = true ∧ _
    cases it with
    | loc f l c =>
      rw [show (locStep pending (pos, sec, .loc f l c)).1 = some pos from rfl, ih (some pos)]
      have h1 : locTargetOk ((sec, (.loc f l c : Item A)) :: xs.map (·.2)) = false := by
        simp [locTargetOk, isLocOrInstr]
      have h2 : locFollowed ((sec, (.loc f l c : Item A)) :: xs.map (·.2)) =
          locTargetOk (xs.map (·.2)) := rfl
      rw [h1, h2]
      cases pending <;> simp [locStep]
    | kraken d =>
      cases d with
      | instr i =>
        rw [show (locStep pending (pos, sec, .kraken (.instr i))).1 = none from rfl, ih none]
        have h1 : locTargetOk ((sec, (.kraken (.instr i) : Item A)) :: xs.map (·.2)) =
            (sec.isCode && sec.flags.alloc) := by
          simp [locTargetOk, isLocOrInstr]
        have h2 : locFollowed ((sec, (.kraken (.instr i) : Item A)) :: xs.map (·.2)) = true := rfl
        rw [h1, h2]
        cases pending with
        | none => simp [locStep]
        | some lp =>
          cases hc : sec.isCode <;> cases ha : sec.flags.alloc <;> simp [locStep, hc, ha]
      | _ =>
        simp only [locStep, true_and]
        rw [ih pending]
        simp [locFollowed, locTargetOk, isLocOrInstr]
    | _ =>
      simp only [locStep, true_and]
      rw [ih pending]
      simp [locFollowed, locTargetOk, isLocOrInstr]

theorem items_map_snd (p : Program A) : (items p).map (·.2) = p.flatItems := by
  simp only [items, List.map_flatMap, List.map_map]
  rw [flatMap_zipIdx_fst _ (fun _ _ _ => by simp [Function.comp_def])]
  simp only [Program.flatItems, Function.comp_def]
  congr 1; funext s
  exact map_zipIdx_fst _ (fun _ _ _ => rfl) _ _

/-- **The line-information pass** reports nothing exactly when every `.loc` is followed by an
instruction, in an allocated code section, before the next `.loc`. -/
theorem locErrors_eq_nil_iff (p : Program A) :
    locErrors p = [] ↔ ∀ i < p.flatItems.length, locFollowed (p.flatItems.drop i) = true := by
  refine (show locErrors p = [] ↔ _ from locScan_iff (items p) none).trans ?_
  rw [items_map_snd]
  simp [AllFollowed]

/-! ## Items -/


theorem itemErrorsAt_eq_nil (nfiles : Nat) (sec : SectionName) (pos : Pos) (it : Item A) :
    itemErrorsAt A nfiles sec.isCode sec.isNobits sec pos it = [] ↔ ItemOk A nfiles sec it := by
  unfold itemErrorsAt ItemOk
  rw [List.append_eq_nil_iff]
  apply and_congr
  · cases sec.isNobits <;> by_cases h : it.AllowedInNobits <;> simp [h]
  · cases it with
    | kraken d =>
      cases d with
      | instr i => simp
      | _ => simp
    | align k f => simp
    | zero n => simp
    | loc f l c => simp [Nat.pos_iff_ne_zero, and_assoc]
    | cfi c =>
      cases c <;> simp [CfiOperandsOk, Int32Ok, cfiOffsets, cfiCfaOffsets,
        Option.ne_none_iff_isSome, and_assoc]
    | comment t => simp
    | comm l => simp

/-- The checker's CFI state represents the specification's. -/
def CfiRel (st : CfiScan) : Option Cfi.State → Prop
  | none => st.open_ = none
  | some c => st.open_.isSome = true ∧ st.cfa = c ∧ st.depth = c.saved.length

theorem cfiStep_spec (pos : Pos) (ii : Nat) {st : CfiScan} {σ : Option Cfi.State}
    (h : CfiRel st σ) (c : CfiDirective) :
    ((cfiStep A pos ii st c).2 = [] ↔ (cfiAccept A σ c).isSome = true) ∧
      ∀ σ', cfiAccept A σ c = some σ' → CfiRel (cfiStep A pos ii st c).1 σ' := by
  cases σ with
  | none =>
    simp only [CfiRel] at h
    cases c <;> simp [cfiStep, cfiAccept, h, CfiRel, Cfi.step]
  | some cs =>
    obtain ⟨ho, hcfa, hd⟩ := h
    obtain ⟨o, d, cfa⟩ := st
    simp only at ho hcfa hd
    subst hcfa hd
    obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp ho
    obtain ⟨x, saved⟩ := cfa
    cases saved <;> cases c <;> simp [cfiStep, cfiAccept, CfiRel, ProcOk, Cfi.resolve, Cfi.step,
      CfiDirective.isRelative, and_assoc]
    all_goals (intro σ' _ _ _ h; subst h; simp)

theorem itemScan_iff (nfiles : Nat) (sec : SectionName) (si : Nat) :
    ∀ (xs : List (Item A × Nat)) (st : CfiScan) (σ : Option Cfi.State), CfiRel st σ →
      ((scan (itemStep A nfiles sec.isCode sec.isNobits sec si) st xs).2 = [] ∧
          (scan (itemStep A nfiles sec.isCode sec.isNobits sec si) st xs).1.open_ = none ↔
        (∀ x ∈ xs, ItemOk A nfiles sec x.1) ∧ cfiRun A σ (xs.map (·.1)) = some none)
  | [], st, σ, h => by
    cases σ with
    | none => simpa [scan, cfiRun, CfiRel] using h
    | some c =>
      obtain ⟨ho, -, -⟩ := h
      have : st.open_ ≠ none := fun he => by simp [he] at ho
      simp [scan, cfiRun, this]
  | (it, ii) :: xs, st, σ, h => by
    rw [scan_cons_snd_eq_nil, scan_cons_fst, List.forall_mem_cons, List.map_cons]
    cases it with
    | cfi c =>
      have hs := cfiStep_spec (A := A) (Pos.item si ii) ii h c
      simp only [itemStep, List.append_eq_nil_iff, itemErrorsAt_eq_nil, cfiRun]
      by_cases hacc : (cfiAccept A σ c).isSome = true
      · obtain ⟨σ', hσ'⟩ := Option.isSome_iff_exists.mp hacc
        rw [hσ', Option.bind_some]
        have ih := itemScan_iff nfiles sec si xs _ σ' (hs.2 σ' hσ')
        have h2 : (cfiStep A (Pos.item si ii) ii st c).2 = [] := hs.1.mpr hacc
        simp only [h2, and_true]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, (ih.mp ⟨h2, h3⟩).1⟩, (ih.mp ⟨h2, h3⟩).2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := ih.mpr ⟨h2, h3⟩
          exact ⟨⟨h1, this.1⟩, this.2⟩
      · have h2 : ¬ (cfiStep A (Pos.item si ii) ii st c).2 = [] := fun e => hacc (hs.1.mp e)
        have h3 : cfiAccept A σ c = none := by simpa using hacc
        simp [h2, h3]
    | _ =>
      simp only [itemStep, itemErrorsAt_eq_nil, cfiRun]
      have ih := itemScan_iff nfiles sec si xs st σ h
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, (ih.mp ⟨h2, h3⟩).1⟩, (ih.mp ⟨h2, h3⟩).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := ih.mpr ⟨h2, h3⟩
        exact ⟨⟨h1, this.1⟩, this.2⟩

/-- **The item pass on one fragment** reports nothing exactly when `FragmentOk` holds. -/
theorem sectionItemErrors_eq_nil (nfiles : Nat) (s : Section A) (si : Nat) :
    sectionItemErrors A nfiles s si = [] ↔ FragmentOk A nfiles s := by
  have key := itemScan_iff nfiles s.name si s.items.zipIdx
    { cfa := { cfa := A.cfiInitialCfaOffset } } none rfl
  rw [List.zipIdx_map_fst, forall_mem_zipIdx_fst (P := ItemOk A nfiles s.name)] at key
  unfold sectionItemErrors
  dsimp only
  simp only [List.append_eq_nil_iff]
  have hmerge : ((if (s.name.flags.merge && !mergeContentsOk s.name s.items) = true then
      [(⟨.section si, .mergeContents s.name.name⟩ : CheckError)] else []) = []) ↔
      (s.name.flags.merge = true → mergeContentsOk s.name s.items = true) := by
    cases s.name.flags.merge <;> cases mergeContentsOk s.name s.items <;> simp
  rw [hmerge, mergeContentsOk_iff']
  split
  · rename_i ii heq
    simp only [reduceCtorEq, and_false, false_iff]
    rintro ⟨-, hi, hc⟩
    have := (key.mpr ⟨hi, hc⟩).2
    rw [heq] at this
    cases this
  · rename_i heq
    simp only [and_true]
    rw [show ((scan (itemStep A nfiles s.name.isCode s.name.isNobits s.name si) { cfa := { cfa := A.cfiInitialCfaOffset } }
      s.items.zipIdx).2 = []) ↔ _ from (iff_of_eq (by rw [heq]; simp)).trans key]
    constructor
    · rintro ⟨hm, hi, hc⟩; exact ⟨hm, hi, hc⟩
    · rintro ⟨hm, hi, hc⟩; exact ⟨hm, hi, hc⟩

/-- **The item pass** reports nothing exactly when every fragment is as `FragmentOk` requires. -/
theorem itemErrors_eq_nil_iff (p : Program A) :
    itemErrors p = [] ↔ ∀ s ∈ p.sections, FragmentOk A p.files.length s := by
  rw [itemErrors, List.flatMap_eq_nil_iff]
  constructor
  · intro h s hs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact (sectionItemErrors_eq_nil _ s i).mp (h (s, i) (List.mem_zipIdx_iff_getElem?.mpr hi))
  · rintro h ⟨s, i⟩ hx
    exact (sectionItemErrors_eq_nil _ s i).mpr
      (h s (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)))


/-! ## Lists -/

theorem pair_sublist_iff {α : Type} {a b : α} :
    ∀ {l : List α}, List.Sublist [a, b] l ↔ ∃ i j : Nat, i < j ∧ l[i]? = some a ∧ l[j]? = some b
  | [] => by simp
  | x :: l => by
    constructor
    · intro h
      cases h with
      | cons _ h =>
        obtain ⟨i, j, hij, hi, hj⟩ := pair_sublist_iff.mp h
        exact ⟨i + 1, j + 1, by omega, by simpa using hi, by simpa using hj⟩
      | cons_cons _ h =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.singleton_sublist.mp h)
        exact ⟨0, j + 1, by omega, by simp, by simpa using hj⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact (List.singleton_sublist.mpr (List.mem_of_getElem? (by simpa using hj))).cons_cons _
      | succ i =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact (pair_sublist_iff.mpr ⟨i, j', by omega, by simpa using hi, by simpa using hj⟩).cons _

theorem eq_of_mem_of_nodup_keys {α β : Type} {l : List (α × β)} (h : (l.map (·.1)).Nodup)
    {a : α} {b b' : β} (hb : (a, b) ∈ l) (hb' : (a, b') ∈ l) : b = b' := by
  have := eq_of_mem_of_nodup_map h hb hb' rfl
  simp only [Prod.mk.injEq, true_and] at this
  exact this

/-! ## Labels, from the records -/

theorem mem_labels_iff (p : Program A) (l : String) (sec : SectionName) :
    (l, sec) ∈ p.labels ↔ ∃ d, (l, d) ∈ labelRecords p ∧ d.sec = sec := by
  rw [← labelRecords_sec, List.mem_map]
  constructor
  · rintro ⟨⟨l', d⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨d, h, rfl⟩
  · rintro ⟨d, h, rfl⟩
    exact ⟨(l, d), h, rfl⟩

/-- The alignment established after some items, from `a`. -/
def alignAfterAll (a : Nat) (xs : List (Item A)) : Nat := xs.foldl alignAfter a

theorem le_alignAfterAll_iff (k : Nat) (pre : List (Item A)) :
    k ≤ alignAfterAll 0 pre ↔ AlignedAfter k pre := by
  rw [alignAfterAll, List.foldl_eq_foldr_reverse, AlignedAfter]
  generalize pre.reverse = r
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.foldr_cons, List.takeWhile_cons]
    generalize List.foldr (fun x y => alignAfter y x) 0 r = v at ih ⊢
    cases x with
    | kraken d =>
      cases d <;> simp [alignAfter, Item.keepsAlign, Item.AlignsTo, ih]
    | zero n =>
      cases n <;> simp [alignAfter, Item.keepsAlign, Item.AlignsTo, ih]
    | align j f =>
      simp only [alignAfter, Item.keepsAlign, ite_true, List.mem_cons, exists_eq_or_imp]
      rw [or_left_comm, ← ih]
      simp only [Item.AlignsTo]
      omega
    | _ => simp [alignAfter, Item.keepsAlign, Item.AlignsTo, ih]

theorem mem_labelAlignsFrom (l : String) (a : Nat) :
    ∀ (b : Nat) (its : List (Item A)), (l, a) ∈ labelAlignsFrom b its ↔
      ∃ i, i < its.length ∧ (its[i]?.bind Item.label?) = some l ∧ a = alignAfterAll b (its.take i)
  | b, [] => by simp [labelAlignsFrom]
  | b, it :: its => by
    have ih := mem_labelAlignsFrom l a (alignAfter b it) its
    have hsplit : (∃ i, i < (it :: its).length ∧ ((it :: its)[i]?.bind Item.label?) = some l ∧
          a = alignAfterAll b ((it :: its).take i)) ↔
        (it.label? = some l ∧ a = b) ∨ ∃ i, i < its.length ∧ (its[i]?.bind Item.label?) = some l ∧
          a = alignAfterAll (alignAfter b it) (its.take i) := by
      constructor
      · rintro ⟨i, hi, hl, ha⟩
        cases i with
        | zero => exact .inl ⟨by simpa using hl, by simpa [alignAfterAll] using ha⟩
        | succ i =>
          exact .inr ⟨i, by simpa using hi, by simpa using hl, by simpa [alignAfterAll] using ha⟩
      · rintro (⟨hl, ha⟩ | ⟨i, hi, hl, ha⟩)
        · exact ⟨0, by simp, by simpa using hl, by simpa [alignAfterAll] using ha⟩
        · exact ⟨i + 1, by simpa using hi, by simpa using hl, by simpa [alignAfterAll] using ha⟩
    rw [hsplit, ← ih]
    cases it with
    | kraken d =>
      cases d with
      | label l' =>
        simp only [labelAlignsFrom, List.mem_cons, Prod.mk.injEq, Item.label?, Option.some.injEq,
          alignAfter]
        constructor
        · rintro (⟨rfl, rfl⟩ | h)
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr h
        · rintro (⟨rfl, rfl⟩ | h)
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr h
      | _ => simp [labelAlignsFrom, Item.label?]
    | _ => simp [labelAlignsFrom, Item.label?]

/-- `LabelAligned` is the checker's alignment (`Program.labelAligns`). -/
theorem labelAligned_iff (p : Program A) (n : String) (k : Nat) :
    LabelAligned p n k ↔ ∃ y ∈ p.labelAligns, y.1 = n ∧ k ≤ y.2 := by
  simp only [LabelAligned, Program.labelAligns, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, i, hi, hl, ha⟩
    exact ⟨(n, alignAfterAll 0 (s.items.take i)), ⟨s, hs, (mem_labelAlignsFrom _ _ 0 _).mpr
      ⟨i, hi, hl, rfl⟩⟩, rfl, (le_alignAfterAll_iff _ _).mpr ha⟩
  · rintro ⟨⟨l, a⟩, ⟨s, hs, hm⟩, rfl, hk⟩
    obtain ⟨i, hi, hl, rfl⟩ := (mem_labelAlignsFrom _ _ 0 _).mp hm
    exact ⟨s, hs, i, hi, hl, (le_alignAfterAll_iff _ _).mp hk⟩

theorem mem_labelAligns_iff (p : Program A) (l : String) (a : Nat) :
    (l, a) ∈ p.labelAligns ↔ ∃ d, (l, d) ∈ labelRecords p ∧ d.align = a := by
  rw [← labelRecords_align, List.mem_map]
  constructor
  · rintro ⟨⟨l', d⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨d, h, rfl⟩
  · rintro ⟨d, h, rfl⟩
    exact ⟨(l, d), h, rfl⟩

theorem mem_labelNames_iff (p : Program A) (l : String) :
    l ∈ p.labelNames ↔ ∃ d, (l, d) ∈ labelRecords p := by
  rw [← labelRecords_names, List.mem_map]
  constructor
  · rintro ⟨⟨l', d⟩, h, rfl⟩; exact ⟨d, h⟩
  · rintro ⟨d, h⟩; exact ⟨(l, d), h, rfl⟩

theorem labelRecords_getElem_rank (p : Program A) {l : String} {d : LabelDef}
    (h : (l, d) ∈ labelRecords p) : (labelRecords p)[d.rank]? = some (l, d) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  rw [labelRecords_rank p hi]; exact hi

theorem labelDefs_contains {p : Program A} (h : p.labelNames.Nodup) (l : String) :
    (labelDefs p).1.contains l = true ↔ l ∈ p.labelNames := by
  rw [mem_labelNames_iff, Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact exists_congr fun d => labelDefs_get h l d

/-- The label `e` is `n`, or defined after `n` in the same section, as the size `n .. e`
requires, in terms of the label records. -/
theorem sizeLabel_iff {p : Program A} (h : p.labelNames.Nodup) {n e : String} {d : LabelDef}
    (hn : (n, d) ∈ labelRecords p) :
    (∃ de, (e, de) ∈ labelRecords p ∧ de.sec = d.sec ∧ d.rank ≤ de.rank) ↔
      e = n ∨ List.Sublist [(n, d.sec), (e, d.sec)] p.labels := by
  have hnd : ((labelRecords p).map (·.1)).Nodup := by rw [labelRecords_names]; exact h
  rw [pair_sublist_iff, ← labelRecords_sec]
  constructor
  · rintro ⟨de, he, hs, hr⟩
    by_cases hen : e = n
    · exact Or.inl hen
    · right
      have h1 := labelRecords_getElem_rank p hn
      have h2 := labelRecords_getElem_rank p he
      refine ⟨d.rank, de.rank, ?_, by simp [h1], by simp [h2, hs]⟩
      rcases Nat.lt_or_eq_of_le hr with hr | hr
      · exact hr
      · rw [hr] at h1; rw [h1] at h2; simp at h2; exact absurd h2.1.symm hen
  · rintro (rfl | ⟨i, j, hij, hi, hj⟩)
    · exact ⟨d, hn, rfl, Nat.le_refl _⟩
    · simp only [List.getElem?_map] at hi hj
      cases hri : (labelRecords p)[i]? with
      | none => simp [hri] at hi
      | some ri =>
        cases hrj : (labelRecords p)[j]? with
        | none => simp [hrj] at hj
        | some rj =>
          simp only [hri, hrj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi hj
          obtain ⟨ln, ld⟩ := ri
          obtain ⟨le, ldd⟩ := rj
          simp only at hi hj
          obtain ⟨rfl, hs⟩ := hi
          obtain ⟨rfl, hs'⟩ := hj
          have := eq_of_mem_of_nodup_keys hnd hn (List.mem_of_getElem? hri)
          subst this
          refine ⟨ldd, List.mem_of_getElem? hrj, hs', ?_⟩
          rw [labelRecords_rank p hri, labelRecords_rank p hrj]
          omega

/-! ## The symbol table -/

/-- What the symbol pass requires of a symbol's name, binding and visibility, with the section
names `secNames`. -/
def SymNameOk (secNames : List String) (s : Symbol) : Prop :=
  validName s.name = true ∧ s.name ∉ reservedNames ∧ isLocalLabel s.name = false ∧
    s.name ∉ secNames ∧ (s.binding = .local → s.visibility = .default)

theorem symbolStep_snd_eq_nil (secNames : List String) (defs : Std.HashMap String LabelDef)
    (syms : Std.HashMap String Symbol) (s : Symbol) (i : Nat) :
    (symbolStep secNames defs syms (s, i)).2 = [] ↔ syms.contains s.name = false ∧
      SymNameOk secNames s ∧ definitionErrors defs (.symbol i) s = [] := by
  simp only [symbolStep, List.append_eq_nil_iff, SymNameOk]
  cases syms.contains s.name <;> cases validName s.name <;> cases isLocalLabel s.name <;>
    simp [and_assoc, and_comm, and_left_comm]

theorem symScan_iff (secNames : List String) (defs : Std.HashMap String LabelDef) :
    ∀ (xs : List (Symbol × Nat)) (syms : Std.HashMap String Symbol),
      (scan (symbolStep secNames defs) syms xs).2 = [] ↔
        (xs.map (·.1.name)).Nodup ∧ (∀ x ∈ xs, syms.contains x.1.name = false) ∧
          ∀ x ∈ xs, SymNameOk secNames x.1 ∧ definitionErrors defs (.symbol x.2) x.1 = []
  | [], _ => by simp [scan]
  | (s, i) :: xs, syms => by
    rw [scan_cons_snd_eq_nil, symbolStep_snd_eq_nil]
    by_cases hc : syms.contains s.name = true
    · simp only [hc, Bool.true_eq_false, false_and, false_iff, not_and]
      intro _ hfresh
      exact absurd hc (by simp [hfresh (s, i) (by simp)])
    · have hc' : syms.contains s.name = false := by simpa using hc
      have hst : (symbolStep secNames defs syms (s, i)).1 = syms.insert s.name s := by
        simp [symbolStep, hc']
      rw [hst, symScan_iff secNames defs xs]
      constructor
      · rintro ⟨⟨-, hn, hd⟩, hnd, hfresh, hrest⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨y, hy, he⟩ => by
            have := hfresh y hy
            simp [Std.HashMap.contains_insert, he] at this, hnd⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hc'
          · have := hfresh y hy
            rw [Std.HashMap.contains_insert] at this
            simp only [Bool.or_eq_false_iff] at this
            exact this.2
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hn, hd⟩
          · exact hrest y hy
      · rintro ⟨hnd, hfresh, hrest⟩
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        refine ⟨⟨hc', hrest (s, i) (by simp)⟩, hnd.2, fun y hy => ?_,
          fun y hy => hrest y (by simp [hy])⟩
        rw [Std.HashMap.contains_insert]
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun he => hnd.1 ⟨y, hy, he.symm⟩, hfresh y (by simp [hy])⟩

theorem symScan_get (secNames : List String) (defs : Std.HashMap String LabelDef) :
    ∀ (xs : List (Symbol × Nat)) (syms : Std.HashMap String Symbol),
      (xs.map (·.1.name)).Nodup → (∀ x ∈ xs, syms.contains x.1.name = false) → ∀ l s,
        (scan (symbolStep secNames defs) syms xs).1[l]? = some s ↔
          (s ∈ xs.map (·.1) ∧ s.name = l) ∨ (l ∉ xs.map (·.1.name) ∧ syms[l]? = some s)
  | [], _, _, _, _, _ => by simp [scan]
  | (s, i) :: xs, syms, hnd, hfresh, l, s' => by
    rw [scan_cons_fst]
    have hc : syms.contains s.name = false := hfresh (s, i) (by simp)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hst : (symbolStep secNames defs syms (s, i)).1 = syms.insert s.name s := by
      simp [symbolStep, hc]
    rw [hst, symScan_get secNames defs xs _ hnd.2 (fun y hy => by
      rw [Std.HashMap.contains_insert]
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun he => hnd.1 ⟨y, hy, he.symm⟩, hfresh y (by simp [hy])⟩)]
    rw [Std.HashMap.getElem?_insert]
    have hfx : ∀ y ∈ xs, y.1.name ≠ s.name := fun y hy he => hnd.1 ⟨y, hy, he⟩
    by_cases h : s.name = l
    · subst h
      have hn : ¬ ∃ a, a ∈ xs ∧ a.1.name = s.name := fun ⟨y, hy, he⟩ => hfx y hy he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, List.map_cons, List.mem_cons,
        List.mem_map, not_or]
      constructor
      · rintro (⟨⟨y, hy, rfl⟩, he⟩ | ⟨-, rfl⟩)
        · exact absurd he (hfx y hy)
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · rintro (⟨rfl | ⟨y, hy, rfl⟩, he⟩ | ⟨⟨h, -⟩, -⟩)
        · exact Or.inr ⟨hn, rfl⟩
        · exact absurd he (hfx y hy)
        · exact absurd trivial h
    · have h1 : (s.name == l) = false := by simpa using h
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, List.mem_map,
        not_or]
      constructor
      · rintro (⟨h', he⟩ | ⟨h', h''⟩)
        · exact Or.inl ⟨Or.inr h', he⟩
        · exact Or.inr ⟨⟨Ne.symm h, h'⟩, h''⟩
      · rintro (⟨rfl | h', he⟩ | ⟨⟨-, h'⟩, h''⟩)
        · exact absurd he h
        · exact Or.inl ⟨h', he⟩
        · exact Or.inr ⟨h', h''⟩

/-- On distinct labels, the checker's errors for a symbol are those `SymbolOk` rules out. -/
theorem symbolOk_iff {p : Program A} (h : p.labelNames.Nodup) (pos : Pos) (s : Symbol) :
    SymbolOk p s ↔ SymNameOk (symbolSectionNames p) s ∧
      definitionErrors (labelDefs p).1 pos s = [] := by
  unfold SymbolOk SymNameOk
  simp only [and_assoc, labelAligned_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have hnd : ((labelRecords p).map (·.1)).Nodup := by rw [labelRecords_names]; exact h
  rcases s with ⟨n, b, v, t, _ | ⟨sz, k⟩ | ⟨size, align⟩⟩
  · cases b <;> simp [definitionErrors]
  · simp only [definitionErrors]
    cases hd : (labelDefs p).1[n]? with
    | none =>
      simp only [reduceCtorEq, iff_false, not_exists, not_and]
      intro x hx hxn
      obtain ⟨d, hd', -⟩ := (mem_labels_iff p x.1 x.2).mp hx
      rw [hxn] at hd'
      rw [(labelDefs_get h n d).mpr hd'] at hd
      cases hd
    | some d =>
      have hdm := (labelDefs_get h n d).mp hd
      simp only [List.append_eq_nil_iff, and_assoc]
      have hx : ∀ x ∈ p.labels, x.1 = n → x.2 = d.sec := by
        intro x hx hxn
        obtain ⟨d', hd', hs⟩ := (mem_labels_iff p x.1 x.2).mp hx
        rw [hxn] at hd'
        rw [← hs, eq_of_mem_of_nodup_keys hnd hd' hdm]
      have hy : ∀ y ∈ p.labelAligns, y.1 = n → y.2 = d.align := by
        intro y hy hyn
        obtain ⟨d', hd', hs⟩ := (mem_labelAligns_iff p y.1 y.2).mp hy
        rw [hyn] at hd'
        rw [← hs, eq_of_mem_of_nodup_keys hnd hd' hdm]
      have hxm : (n, d.sec) ∈ p.labels := (mem_labels_iff p n d.sec).mpr ⟨d, hdm, rfl⟩
      have hym : (n, d.align) ∈ p.labelAligns := (mem_labelAligns_iff p n d.align).mpr ⟨d, hdm, rfl⟩
      have lhs : (∃ x ∈ p.labels, x.1 = n ∧ t.AllowedIn x.2 ∧ k ≤ maxLog2Align ∧
            (∃ y ∈ p.labelAligns, y.1 = n ∧ k ≤ y.2) ∧ SizeOk p n x.2 sz) ↔
          t.AllowedIn d.sec ∧ (k ≤ maxLog2Align ∧ k ≤ d.align) ∧ SizeOk p n d.sec sz := by
        constructor
        · rintro ⟨x, hxl, hxn, ht, hk, ⟨y, hyl, hyn, hky⟩, hs⟩
          rw [hx x hxl hxn] at ht hs
          rw [hy y hyl hyn] at hky
          exact ⟨ht, ⟨hk, hky⟩, hs⟩
        · rintro ⟨ht, ⟨hk, hky⟩, hs⟩
          exact ⟨(n, d.sec), hxm, rfl, ht, hk, ⟨(n, d.align), hym, rfl, hky⟩, hs⟩
      rw [lhs]
      have ha : ((if k > maxLog2Align then [(⟨pos, .alignTooLarge k⟩ : CheckError)]
          else if d.align < k then [⟨pos, .symbolMisaligned n⟩] else []) = []) ↔
          k ≤ maxLog2Align ∧ k ≤ d.align := by
        split
        · simp only [reduceCtorEq, false_iff, not_and]; intro; omega
        · split
          · simp only [reduceCtorEq, false_iff, not_and]; intro; omega
          · simp only [true_iff]; omega
      rw [ha]
      refine and_congr (by simp) (and_congr_right fun _ => ?_)
      cases sz with
      | bytes b => simp [SizeOk]
      | untilLabel e =>
        simp only [SizeOk]
        rw [← sizeLabel_iff h hdm]
        cases he : (labelDefs p).1[e]? with
        | none =>
          simp only [reduceCtorEq, iff_false, not_exists, not_and]
          intro de hde
          rw [(labelDefs_get h e de).mpr hde] at he
          cases he
        | some de =>
          have hdem := (labelDefs_get h e de).mp he
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, ite_eq_right_iff,
            reduceCtorEq, imp_false, not_or, Decidable.not_not, Nat.not_lt]
          constructor
          · rintro ⟨de', hde', hs, hr⟩
            rw [eq_of_mem_of_nodup_keys hnd hdem hde']
            exact ⟨hs, hr⟩
          · rintro ⟨hs, hr⟩
            exact ⟨de, hdem, hs, hr⟩
  · simp only [definitionErrors, List.append_eq_nil_iff]
    rw [← labelDefs_contains h n] 
    cases b <;> cases t <;> simp [Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      ← Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo, and_assoc]

/-! ## Items -/

theorem mem_items {p : Program A} {pos : Pos} {sec : SectionName} {it : Item A} :
    (pos, sec, it) ∈ items p ↔ ∃ si ii s, p.sections[si]? = some s ∧ s.items[ii]? = some it ∧
      pos = .item si ii ∧ sec = s.name := by
  simp only [items, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s, si⟩, hs, ⟨it', ii⟩, hi, rfl, rfl, rfl⟩
    exact ⟨si, ii, s, List.mem_zipIdx_iff_getElem?.mp hs, List.mem_zipIdx_iff_getElem?.mp hi,
      rfl, rfl⟩
  · rintro ⟨si, ii, s, hs, hi, rfl, rfl⟩
    exact ⟨(s, si), List.mem_zipIdx_iff_getElem?.mpr hs, (it, ii),
      List.mem_zipIdx_iff_getElem?.mpr hi, rfl, rfl, rfl⟩

theorem filterMap_zipIdx_fst {α β : Type} (f : α × Nat → Option β)
    (h : ∀ a i j, f (a, i) = f (a, j)) :
    ∀ (l : List α) (k : Nat), (l.zipIdx k).filterMap f = l.filterMap (fun a => f (a, 0))
  | [], _ => rfl
  | a :: l, k => by
    simp only [List.zipIdx_cons, List.filterMap_cons, filterMap_zipIdx_fst f h l (k + 1), h a k 0]

theorem items_filterMap {β : Type} (p : Program A) (f : Item A → Option β) :
    (items p).filterMap (fun x => f x.2.2) = p.sections.flatMap fun s => s.items.filterMap f := by
  simp only [items, List.filterMap_flatMap, List.filterMap_map]
  rw [flatMap_zipIdx_fst _ (fun _ _ _ => rfl)]
  congr 1; funext s
  exact filterMap_zipIdx_fst _ (fun _ _ _ => rfl) _ _

theorem label?_eq_some {it : Item A} {l : String} : it.label? = some l ↔ it = .kraken (.label l) := by
  cases it with
  | kraken d => cases d <;> simp [Item.label?]
  | _ => simp [Item.label?]

theorem comm?_eq_some {it : Item A} {l : String} : it.comm? = some l ↔ it = .comm l := by
  cases it <;> simp [Item.comm?]

theorem mem_labels_iff_get {p : Program A} {l : String} {sec : SectionName} :
    (l, sec) ∈ p.labels ↔ ∃ si ii : Nat, ∃ s : Section A, p.sections[si]? = some s ∧
      s.items[ii]? = some (Item.kraken (.label l)) ∧ sec = s.name := by
  simp only [Program.labels, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq, label?_eq_some]
  constructor
  · rintro ⟨s, hs, it, hi, l', rfl, rfl, rfl⟩
    obtain ⟨si, hsi⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨ii, hii⟩ := List.mem_iff_getElem?.mp hi
    exact ⟨si, ii, s, hsi, hii, rfl⟩
  · rintro ⟨si, ii, s, hs, hi, rfl⟩
    exact ⟨s, List.mem_of_getElem? hs, _, List.mem_of_getElem? hi, l, rfl, rfl, rfl⟩

/-! ## `.comm` items -/

theorem commScan_iff (syms : Std.HashMap String Symbol) :
    ∀ (xs : List (Pos × SectionName × Item A)) (placed : Std.HashSet String),
      (scan (commStep syms) placed xs).2 = [] ↔
        (xs.filterMap (·.2.2.comm?)).Nodup ∧
          ∀ l ∈ xs.filterMap (·.2.2.comm?), placed.contains l = false ∧
            syms[l]?.any (·.isCommon) = true
  | [], _ => by simp [scan]
  | (pos, sec, it) :: xs, placed => by
    rw [scan_cons_snd_eq_nil]
    cases it with
    | comm l =>
      simp only [List.filterMap_cons, Item.comm?, List.nodup_cons, List.forall_mem_cons]
      by_cases hc : placed.contains l = true
      · simp [commStep, hc]
      · have hc' : placed.contains l = false := by simpa using hc
        have hst : (commStep syms placed (pos, sec, (.comm l : Item A))).1 = placed.insert l := by
          simp [commStep, hc']
        rw [hst, commScan_iff syms xs]
        simp only [commStep, hc', Bool.false_eq_true, ↓reduceIte, List.append_nil,
          ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true]
        constructor
        · rintro ⟨hl, hnd, hrest⟩
          refine ⟨⟨fun hm => ?_, hnd⟩, ⟨trivial, ?_⟩, fun y hy => ⟨?_, (hrest y hy).2⟩⟩
          · have := (hrest l hm).1
            simp [Std.HashSet.contains_insert] at this
          · simpa using hl
          · have := (hrest y hy).1
            rw [Std.HashSet.contains_insert] at this
            simp only [Bool.or_eq_false_iff] at this
            exact this.2
        · rintro ⟨⟨hnot, hnd⟩, ⟨-, hl⟩, hrest⟩
          refine ⟨by simpa using hl, hnd, fun y hy => ⟨?_, (hrest y hy).2⟩⟩
          rw [Std.HashSet.contains_insert]
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun he => hnot (he ▸ hy), (hrest y hy).1⟩
    | _ =>
      simp only [commStep, List.filterMap_cons, Item.comm?, true_and]
      exact commScan_iff syms xs placed
    
/-! ## The symbol pass -/


/-- On distinct label and symbol names, the symbol pass's table maps each name to its symbol. -/
theorem symbolTable_get {p : Program A} (hnd : (p.symbols.map (·.name)).Nodup) (l : String)
    (s : Symbol) :
    (scan (symbolStep (symbolSectionNames p) (labelDefs p).1) {} p.symbols.zipIdx).1[l]? =
        some s ↔ s ∈ p.symbols ∧ s.name = l := by
  rw [symScan_get _ _ _ _ (by rw [map_zipIdx_fst _ (fun _ _ _ => rfl)]; exact hnd)
    (fun _ _ => by simp)]
  simp only [List.zipIdx_map_fst, Std.HashMap.getElem?_empty, reduceCtorEq, and_false, or_false]

theorem any_table_iff {p : Program A} (hnd : (p.symbols.map (·.name)).Nodup) (l : String)
    (f : Symbol → Bool) :
    ((scan (symbolStep (symbolSectionNames p) (labelDefs p).1) {} p.symbols.zipIdx).1[l]?.any f
      = true) ↔ ∃ s ∈ p.symbols, s.name = l ∧ f s = true := by
  rw [Option.any_eq_true]
  constructor
  · rintro ⟨s, hs, hf⟩
    obtain ⟨hm, hn⟩ := (symbolTable_get hnd l s).mp hs
    exact ⟨s, hm, hn, hf⟩
  · rintro ⟨s, hm, hn, hf⟩
    exact ⟨s, (symbolTable_get hnd l s).mpr ⟨hm, hn⟩, hf⟩

/-- On distinct labels, the checker's label table has each label item's position. -/
theorem labelDefs_pos {p : Program A} (h : p.labelNames.Nodup) {pos : Pos} {sec : SectionName}
    {l : String} (hx : (pos, sec, (.kraken (.label l) : Item A)) ∈ items p) :
    (labelDefs p).1[l]?.map (·.pos) = some pos := by
  obtain ⟨si, ii, s, hs, hi, rfl, rfl⟩ := mem_items.mp hx
  obtain ⟨d, hd, hp, -⟩ := mem_labelRecords p hs hi
  rw [(labelDefs_get h l d).mpr hd]
  simp [hp]

/-- **The symbol pass** reports nothing exactly when `SymbolsOk` holds, on distinct labels
(`LabelsOk`). -/
theorem symbolErrors_eq_nil_iff {p : Program A} (h : p.labelNames.Nodup) :
    symbolErrors p (labelDefs p).1 = [] ↔ SymbolsOk p := by
  unfold symbolErrors
  dsimp only
  simp only [List.append_eq_nil_iff]
  rw [symScan_iff, map_zipIdx_fst _ (fun _ _ _ => rfl), commScan_iff]
  have hsym : (∀ x ∈ p.symbols.zipIdx, SymNameOk (symbolSectionNames p) x.1 ∧
      definitionErrors (labelDefs p).1 (.symbol x.2) x.1 = []) ↔ ∀ s ∈ p.symbols, SymbolOk p s := by
    constructor
    · intro hx s hs
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      exact (symbolOk_iff h (.symbol i) s).mpr (hx (s, i) (List.mem_zipIdx_iff_getElem?.mpr hi))
    · intro hx x hxm
      exact (symbolOk_iff h (.symbol x.2) x.1).mp (hx x.1 (fst_mem_of_mem_zipIdx hxm))
  have hcomm : (items p).filterMap (·.2.2.comm?) = p.commItems := items_filterMap p Item.comm?
  have hlab : ∀ (hnd : (p.symbols.map (·.name)).Nodup),
      ((items p).filterMap (fun
        | (pos, _, .kraken (.label l)) =>
          if (!isLocalLabel l && ((labelDefs p).1[l]?.map (·.pos)) == some pos &&
              !((scan (symbolStep (symbolSectionNames p) (labelDefs p).1) {}
                p.symbols.zipIdx).1[l]?.any isAtLabel)) = true then
            some (⟨pos, .labelNotSymbol l⟩ : CheckError)
          else none
        | _ => none) = []) ↔
        ∀ l ∈ p.labelNames, isLocalLabel l = false → ∃ s ∈ p.symbols, s.name = l ∧ isAtLabel s = true := by
    intro hnd
    rw [List.filterMap_eq_nil_iff]
    constructor
    · intro hx l hl hloc
      obtain ⟨sec, hls⟩ : ∃ sec, (l, sec) ∈ p.labels := by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl; exact ⟨x.2, hx⟩
      obtain ⟨si, ii, s, hs, hi, rfl⟩ := mem_labels_iff_get.mp hls
      have hm : (Pos.item si ii, s.name, (.kraken (.label l) : Item A)) ∈ items p :=
        mem_items.mpr ⟨si, ii, s, hs, hi, rfl, rfl⟩
      have := hx _ hm
      simp only [labelDefs_pos h hm, hloc, Bool.not_false, beq_self_eq_true, Bool.true_and,
        Bool.not_eq_true', ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_false] at this
      exact (any_table_iff hnd l isAtLabel).mp (by simpa using this)
    · rintro hx ⟨pos, sec, it⟩ hm
      cases it with
      | kraken d =>
        cases d with
        | label l =>
          simp only [labelDefs_pos h hm, beq_self_eq_true, Bool.and_true]
          have hl : l ∈ p.labelNames := by
            obtain ⟨si, ii, s, hs, hi, rfl, rfl⟩ := mem_items.mp hm
            obtain ⟨d, hd, -, -⟩ := mem_labelRecords p hs hi
            exact (mem_labelNames_iff p l).mpr ⟨d, hd⟩
          cases hloc : isLocalLabel l
          · have := (any_table_iff hnd l isAtLabel).mpr (hx l hl hloc)
            simp [this]
          · simp
        | _ => rfl
      | _ => rfl
  constructor
  · rintro ⟨⟨⟨hnd, -, hs⟩, hl⟩, hcnd, hc⟩
    rw [hcomm] at hcnd hc
    exact ⟨hnd, hsym.mp hs, (hlab hnd).mp hl, fun l hl' =>
      (any_table_iff hnd l _).mp (hc l hl').2, hcnd⟩
  · rintro ⟨hnd, hs, hl, hc, hcnd⟩
    rw [hcomm]
    exact ⟨⟨⟨hnd, fun _ _ => by simp, hsym.mpr hs⟩, (hlab hnd).mpr hl⟩, hcnd,
      fun l hl' => ⟨by simp, (any_table_iff hnd l _).mpr (hc l hl')⟩⟩

/-! ## References -/


/-! ## The reference pass's tables -/

theorem declared_get :
    ∀ (xs : List Symbol) (m : Std.HashMap String Symbol), (xs.map (·.name)).Nodup →
      (∀ x ∈ xs, m.contains x.name = false) → ∀ l s,
        (xs.foldl (fun m s => if m.contains s.name then m else m.insert s.name s) m)[l]? = some s ↔
          (s ∈ xs ∧ s.name = l) ∨ (l ∉ xs.map (·.name) ∧ m[l]? = some s)
  | [], _, _, _, _, _ => by simp
  | x :: xs, m, hnd, hfresh, l, s => by
    have hc : m.contains x.name = false := hfresh x (by simp)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.foldl_cons, hc, Bool.false_eq_true, ↓reduceIte]
    rw [declared_get xs _ hnd.2 (fun y hy => by
      rw [Std.HashMap.contains_insert]
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun he => hnd.1 ⟨y, hy, he.symm⟩, hfresh y (by simp [hy])⟩)]
    rw [Std.HashMap.getElem?_insert]
    have hfx : ∀ y ∈ xs, y.name ≠ x.name := fun y hy he => hnd.1 ⟨y, hy, he⟩
    by_cases h : x.name = l
    · subst h
      have hn : ¬ ∃ a, a ∈ xs ∧ a.name = x.name := fun ⟨y, hy, he⟩ => hfx y hy he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, List.map_cons, List.mem_cons,
        List.mem_map, not_or]
      constructor
      · rintro (⟨hy, he⟩ | ⟨-, rfl⟩)
        · exact absurd he (hfx s hy)
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · rintro (⟨rfl | hy, he⟩ | ⟨⟨h, -⟩, -⟩)
        · exact Or.inr ⟨hn, rfl⟩
        · exact absurd he (hfx s hy)
        · exact absurd trivial h
    · have h1 : (x.name == l) = false := by simpa using h
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, List.mem_map,
        not_or]
      constructor
      · rintro (⟨h', he⟩ | ⟨h', h''⟩)
        · exact Or.inl ⟨Or.inr h', he⟩
        · exact Or.inr ⟨⟨Ne.symm h, h'⟩, h''⟩
      · rintro (⟨rfl | h', he⟩ | ⟨⟨-, h'⟩, h''⟩)
        · exact absurd he h
        · exact Or.inl ⟨h', he⟩
        · exact Or.inr ⟨h', h''⟩

theorem declaredSymbols_get {p : Program A} (hnd : (p.symbols.map (·.name)).Nodup) (l : String)
    (s : Symbol) : (declaredSymbols p)[l]? = some s ↔ s ∈ p.symbols ∧ s.name = l := by
  rw [declaredSymbols, declared_get _ _ hnd (fun _ _ => by simp)]
  simp

theorem declaredSymbols_contains {p : Program A} (hnd : (p.symbols.map (·.name)).Nodup)
    (l : String) : (declaredSymbols p).contains l = true ↔ l ∈ p.symbols.map (·.name) := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  simp only [declaredSymbols_get hnd, List.mem_map]

theorem declaredSymbols_any {p : Program A} (hnd : (p.symbols.map (·.name)).Nodup) (l : String)
    (f : Symbol → Bool) :
    ((declaredSymbols p)[l]?.any f = true) ↔ ∃ s ∈ p.symbols, s.name = l ∧ f s = true := by
  rw [Option.any_eq_true]
  simp only [declaredSymbols_get hnd]
  exact ⟨fun ⟨s, ⟨hs, he⟩, hf⟩ => ⟨s, hs, he, hf⟩, fun ⟨s, hs, he, hf⟩ => ⟨s, ⟨hs, he⟩, hf⟩⟩

theorem labelDefs_any {p : Program A} (h : p.labelNames.Nodup) (l : String)
    (f : SectionName → Bool) :
    ((labelDefs p).1[l]?.any (fun d => f d.sec) = true) ↔ ∃ x ∈ p.labels, x.1 = l ∧ f x.2 = true := by
  rw [Option.any_eq_true]
  simp only [labelDefs_get h]
  constructor
  · rintro ⟨d, hd, hf⟩
    exact ⟨(l, d.sec), (mem_labels_iff p l d.sec).mpr ⟨d, hd, rfl⟩, rfl, hf⟩
  · rintro ⟨⟨l', sec⟩, hx, rfl, hf⟩
    obtain ⟨d, hd, rfl⟩ := (mem_labels_iff p l' sec).mp hx
    exact ⟨d, hd, hf⟩

theorem foldl_add_sum {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (a : Nat), xs.foldl (fun acc it => acc + g it) a = a + (xs.map g).sum
  | [], a => by simp
  | x :: xs, a => by simp [foldl_add_sum g xs, Nat.add_assoc]

theorem sectionBounds_getD_aux (n : String) :
    ∀ (secs : List (Section A)) (m : Std.HashMap String Nat),
      (secs.foldl (fun m s =>
          m.insert s.name.name (m.getD s.name.name 0 +
            s.items.foldl (fun acc it => acc + itemBound A it) 0)) m).getD n 0 =
        m.getD n 0 + ((secs.filter (·.name.name == n)).map fun s =>
          (s.items.map (itemBound A)).sum).sum
  | [], m => by simp
  | s :: secs, m => by
    rw [List.foldl_cons, sectionBounds_getD_aux n secs, Std.HashMap.getD_insert, foldl_add_sum]
    by_cases h : s.name.name = n
    · subst h; simp [Nat.add_assoc]
    · have h1 : (s.name.name == n) = false := by simpa using h
      simp [h1]

theorem sectionBounds_getD (p : Program A) (n : String) :
    (sectionBounds p).getD n 0 = p.sectionBound n := by
  rw [sectionBounds, sectionBounds_getD_aux]
  simp [Program.sectionBound, itemBound_eq_sizeBound]

/-- The tables of the reference pass. -/
abbrev refTables (p : Program A) : RefTables :=
  { defs := (labelDefs p).1, declared := declaredSymbols p, bounds := sectionBounds p }

section
variable {p : Program A} (hl : p.labelNames.Nodup) (hs : (p.symbols.map (·.name)).Nodup)
include hl hs

theorem undef_eq_nil (pos : Pos) (ls : List String) :
    (refTables p).undef pos ls = [] ↔ ∀ l ∈ ls, RefOk p l := by
  simp only [RefTables.undef, List.flatMap_eq_nil_iff, List.append_eq_nil_iff, RefOk]
  refine forall_congr' fun l => imp_congr_right fun _ => ?_
  rw [← labelDefs_contains hl, ← declaredSymbols_contains hs]
  cases (labelDefs p).1.contains l <;> cases (declaredSymbols p).contains l <;> simp

omit hl in
theorem modErrs_eq_nil (pos : Pos) (ls : List (String × Bool)) :
    (refTables p).modErrs A pos ls = [] ↔ ∀ m ∈ ls, ModRefOk A p m.1 m.2 := by
  simp only [RefTables.modErrs, List.flatMap_eq_nil_iff, List.append_eq_nil_iff, ModRefOk,
    and_assoc]
  refine forall_congr' fun ⟨l, tls⟩ => imp_congr_right fun _ => ?_
  refine and_congr ?_ (by by_cases h : ModifierNameOk A l <;> simp [h])
  cases hd : (declaredSymbols p)[l]? with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro s hm he
    rw [(declaredSymbols_get hs l s).mpr ⟨hm, he⟩] at hd
    cases hd
  | some s =>
    obtain ⟨hm, he⟩ := (declaredSymbols_get hs l s).mp hd
    simp only
    constructor
    · intro h
      refine ⟨s, hm, he, ?_⟩
      cases tls <;> cases ht : s.type <;> simp_all
    · rintro ⟨s', hm', he', ht⟩
      have : s' = s := eq_of_mem_of_nodup_map hs hm' hm (he'.trans he.symm)
      subst this
      cases tls <;> cases h : s'.type <;> simp_all

theorem isTlsName_iff (l : String) : (refTables p).isTlsName l = true ↔ IsTlsName p l := by
  simp only [RefTables.isTlsName, Bool.or_eq_true, IsTlsName]
  rw [labelDefs_any hl l SectionName.isTls]
  rw [declaredSymbols_any hs l (·.type == .tlsObject)]
  simp

theorem plainTls_eq_nil (pos : Pos) (ls : List String) :
    (refTables p).plainTls pos ls = [] ↔ ∀ l ∈ ls, ¬ IsTlsName p l := by
  simp only [RefTables.plainTls, List.filterMap_eq_nil_iff]
  refine forall_congr' fun l => imp_congr_right fun _ => ?_
  rw [← isTlsName_iff hl hs]
  cases (refTables p).isTlsName l <;> simp

theorem pltErrs_eq_nil (pos : Pos) (sec : SectionName) (ls : List (String × Bool)) :
    (refTables p).pltErrs pos sec ls = [] ↔ ∀ m ∈ ls, PltRefOk p sec m.1 m.2 := by
  simp only [RefTables.pltErrs, List.filterMap_eq_nil_iff, PltRefOk]
  refine forall_congr' fun ⟨l, jmp⟩ => imp_congr_right fun _ => ?_
  cases hd : (declaredSymbols p)[l]? with
  | none =>
    simp only [true_iff]
    intro s hm he
    rw [(declaredSymbols_get hs l s).mpr ⟨hm, he⟩] at hd
    cases hd
  | some s =>
    obtain ⟨hm, he⟩ := (declaredSymbols_get hs l s).mp hd
    have hany := labelDefs_any hl l (fun sec' => sec'.name == sec.name)
    simp only at hany ⊢
    constructor
    · intro h s' hm' he'
      have : s' = s := eq_of_mem_of_nodup_map hs hm' hm (he'.trans he.symm)
      subst this
      revert h
      cases hb : s'.binding <;> cases hv : s'.visibility <;> cases jmp <;>
        simp [hany]
    · intro h
      have h' := h s hm he
      revert h'
      cases hb : s.binding <;> cases hv : s.visibility <;> cases jmp <;>
        simp [hany]

omit hs in
theorem sameSection_eq_nil (pos : Pos) (a b : String) :
    (refTables p).sameSection pos a b = [] ↔ SameSection p a b := by
  have hnd : ((labelRecords p).map (·.1)).Nodup := by rw [labelRecords_names]; exact hl
  simp only [RefTables.sameSection, SameSection]
  constructor
  · intro h
    cases ha : (labelDefs p).1[a]? with
    | none => rw [ha] at h; cases h
    | some da =>
      cases hb : (labelDefs p).1[b]? with
      | none => rw [ha, hb] at h; cases h
      | some db =>
        rw [ha, hb] at h
        simp only [beq_iff_eq, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at h
        exact ⟨(a, da.sec), (mem_labels_iff p a da.sec).mpr ⟨da, (labelDefs_get hl a da).mp ha, rfl⟩,
          rfl, (b, db.sec), (mem_labels_iff p b db.sec).mpr ⟨db, (labelDefs_get hl b db).mp hb, rfl⟩,
          rfl, h⟩
  · rintro ⟨⟨a', sa⟩, hx, rfl, ⟨b', sb⟩, hy, rfl, hab⟩
    obtain ⟨da, hda, rfl⟩ := (mem_labels_iff p a' sa).mp hx
    obtain ⟨db, hdb, rfl⟩ := (mem_labels_iff p b' sb).mp hy
    rw [(labelDefs_get hl a' da).mpr hda, (labelDefs_get hl b' db).mpr hdb]
    simp only at hab
    simp [hab]

end

theorem fits_eq_nil (pos : Pos) (n bound : Nat) : RefTables.fits pos n bound = [] ↔ WordFits n bound := by
  simp only [RefTables.fits, WordFits]
  by_cases h : 8 ≤ n <;> by_cases h' : bound < 2 ^ (8 * n - 1) <;> simp [h, h']

theorem ite_isEmpty_eq_nil {α : Type} (u v : List α) :
    (if (!u.isEmpty) = true then u else v) = [] ↔ u = [] ∧ v = [] := by
  cases u <;> simp

section
variable {p : Program A} (hl : p.labelNames.Nodup) (hs : (p.symbols.map (·.name)).Nodup)
include hl hs

theorem instrErrors_eq_nil (pos : Pos) (sec : SectionName) (i : A.Instr) :
    (refTables p).instrErrors A pos sec i = [] ↔ InstrRefsOk A p sec i := by
  simp only [RefTables.instrErrors, List.append_eq_nil_iff, undef_eq_nil hl hs,
    modErrs_eq_nil hs, pltErrs_eq_nil hl hs, plainTls_eq_nil hl hs, List.flatMap_eq_nil_iff,
    List.filterMap_eq_nil_iff, Option.map_eq_none_iff, InstrRefsOk]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨fun l hl => ⟨h1 l hl, (instrNameError_eq_none_iff l).mp (h6 l hl)⟩, h2, h3,
      fun d hd => (sameSection_eq_nil hl pos d.1 d.2).mp (h4 d hd), h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨⟨fun l hl => (h1 l hl).1, h2⟩, h3⟩,
      fun d hd => (sameSection_eq_nil hl pos d.1 d.2).mpr (h4 d hd)⟩, h5⟩,
      fun l hl => (instrNameError_eq_none_iff l).mpr (h1 l hl).2⟩

theorem wordErrors_eq_nil (pos : Pos) (sec : SectionName) (n : Nat) (e : A.Const) :
    (refTables p).wordErrors A pos sec n e = [] ↔ WordOk A p sec n e := by
  unfold RefTables.wordErrors WordOk
  split
  · rename_i h; simp [h]
  · rename_i v h; simp [h]
  · rename_i l a h
    simp only [h, List.append_eq_nil_iff, undef_eq_nil hl hs, plainTls_eq_nil hl hs,
      List.forall_mem_singleton]
  · rename_i l a h
    simp only [h]
    rw [ite_isEmpty_eq_nil, List.append_eq_nil_iff, undef_eq_nil hl hs, plainTls_eq_nil hl hs]
    simp only [List.forall_mem_singleton, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    cases hd : (labelDefs p).1[l]? with
    | none =>
      simp only [true_iff]
      intro hm
      obtain ⟨d, hd', -⟩ := (mem_labels_iff p l sec).mp hm
      rw [(labelDefs_get hl l d).mpr hd'] at hd
      cases hd
    | some d =>
      have hdm := (labelDefs_get hl l d).mp hd
      have hnd : ((labelRecords p).map (·.1)).Nodup := by rw [labelRecords_names]; exact hl
      have hiff : (l, sec) ∈ p.labels ↔ d.sec = sec := by
        rw [mem_labels_iff]
        constructor
        · rintro ⟨d', hd', rfl⟩; rw [eq_of_mem_of_nodup_keys hnd hdm hd']
        · rintro rfl; exact ⟨d, hdm, rfl⟩
      simp only [beq_iff_eq, sectionBounds_getD]
      rw [hiff]
      by_cases hs' : d.sec = sec
      · simp [hs', fits_eq_nil]
      · simp [hs']
  · rename_i m tls l a h
    simp only [h, modErrs_eq_nil hs, List.forall_mem_singleton]
  · rename_i a b h
    simp only [h]
    rw [ite_isEmpty_eq_nil, undef_eq_nil hl hs]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [ite_isEmpty_eq_nil, sameSection_eq_nil hl]
    refine and_congr_right fun hss => ?_
    obtain ⟨⟨a', sa⟩, hx, rfl, -⟩ := hss
    obtain ⟨da, hda, rfl⟩ := (mem_labels_iff p a' sa).mp hx
    have hnd : ((labelRecords p).map (·.1)).Nodup := by rw [labelRecords_names]; exact hl
    rw [(labelDefs_get hl a' da).mpr hda]
    simp only [Option.map_some, Option.getD_some, sectionBounds_getD, fits_eq_nil]
    constructor
    · rintro hw ⟨a'', s''⟩ hx' he
      simp only at he
      subst he
      obtain ⟨d'', hd'', rfl⟩ := (mem_labels_iff p a'' s'').mp hx'
      rw [eq_of_mem_of_nodup_keys hnd hda hd''] at hw
      exact hw
    · intro hw
      exact hw (a', da.sec) hx rfl

theorem itemErrors_ref_eq_nil (pos : Pos) (sec : SectionName) (it : Item A) :
    (refTables p).itemErrors A (pos, sec, it) = [] ↔ ItemRefsOk A p sec it := by
  cases it with
  | kraken d =>
    cases d with
    | instr i => exact instrErrors_eq_nil hl hs pos sec i
    | word n e => exact wordErrors_eq_nil hl hs pos sec n e
    | _ => simp [RefTables.itemErrors, ItemRefsOk]
  | _ => simp [RefTables.itemErrors, ItemRefsOk]

/-- **The reference pass** reports nothing exactly when every item's references are as
`ItemRefsOk` requires, on distinct label and symbol names. -/
theorem referenceErrors_eq_nil_iff :
    referenceErrors p (labelDefs p).1 = [] ↔
      ∀ s ∈ p.sections, ∀ it ∈ s.items, ItemRefsOk A p s.name it := by
  rw [referenceErrors, List.flatMap_eq_nil_iff]
  constructor
  · intro h s hsm it hit
    obtain ⟨si, hsi⟩ := List.mem_iff_getElem?.mp hsm
    obtain ⟨ii, hii⟩ := List.mem_iff_getElem?.mp hit
    exact (itemErrors_ref_eq_nil hl hs (.item si ii) s.name it).mp
      (h _ (mem_items.mpr ⟨si, ii, s, hsi, hii, rfl, rfl⟩))
  · rintro h ⟨pos, sec, it⟩ hm
    obtain ⟨si, ii, s, hsi, hii, rfl, rfl⟩ := mem_items.mp hm
    exact (itemErrors_ref_eq_nil hl hs _ s.name it).mpr
      (h s (List.mem_of_getElem? hsi) it (List.mem_of_getElem? hii))

end

/-! ## The specification -/

/-- **The structural checker accepts exactly the well-formed programs.** -/
theorem Program.check_eq_nil_iff (p : Program A) : p.check = [] ↔ p.WellFormed := by
  simp only [Program.check, List.append_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hsec, hit⟩, hlab⟩, hsym⟩, href⟩, hfile⟩, hloc⟩
    have hL := (labelDefs_snd_eq_nil_iff p).mp hlab
    have hS := (symbolErrors_eq_nil_iff hL.nodup).mp hsym
    exact ⟨(sectionErrors_eq_nil_iff p).mp hsec, (itemErrors_eq_nil_iff p).mp hit, hL, hS,
      (referenceErrors_eq_nil_iff hL.nodup hS.nodup).mp href, (fileErrors_eq_nil_iff p).mp hfile,
      (locErrors_eq_nil_iff p).mp hloc⟩
  · rintro ⟨hsec, hit, hL, hS, href, hfile, hloc⟩
    exact ⟨⟨⟨⟨⟨⟨(sectionErrors_eq_nil_iff p).mpr hsec, (itemErrors_eq_nil_iff p).mpr hit⟩,
      (labelDefs_snd_eq_nil_iff p).mpr hL⟩, (symbolErrors_eq_nil_iff hL.nodup).mpr hS⟩,
      (referenceErrors_eq_nil_iff hL.nodup hS.nodup).mpr href⟩, (fileErrors_eq_nil_iff p).mpr hfile⟩,
      (locErrors_eq_nil_iff p).mpr hloc⟩

/-- `Program.wellFormed` decides `Program.WellFormed`. -/
theorem Program.wellFormed_iff (p : Program A) : p.wellFormed = true ↔ p.WellFormed := by
  rw [Program.wellFormed, List.isEmpty_iff, Program.check_eq_nil_iff]

/-- Well-formedness is decided by running the checker. -/
instance (p : Program A) : Decidable p.WellFormed :=
  decidable_of_iff _ (Program.check_eq_nil_iff p)

end VerifiedAsm
