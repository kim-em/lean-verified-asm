/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Names
public import VerifiedAsm.Program.Rules
public import VerifiedAsm.Program.Cfi
public import Std.Data.HashMap.Basic
public import Std.Data.HashMap.Lemmas

/-!
# Structural checks

`Program.check` returns every structural error of a program, each with its position. A program
with no errors (`Program.wellFormed`) satisfies the specification below, which is what the
printer relies on for its output to be accepted by `as` and to produce exactly the sections,
symbols, data and relocations the program describes. Instruction encodability and the
code-model rules are separate checks (milestones 3 and 4).

**Specification.** A program `p` is structurally well formed when the following hold. They are
stated formally as `Program.WellFormed` (`VerifiedAsm.Program.WellFormed`), and
`Program.check_eq_nil_iff` proves `p.check = [] ↔ p.WellFormed`.

* **Sections.** Custom section names are valid names (`Names.validName`) and are not reserved
  (`reservedSection`: the standard names, names `as` or the linker give special types,
  such as `.note…`, `.init_array…`, `.debug…`, `.rel…`, `.gnu…`); a custom name in a standard
  family (`.text.…`, `.data.…`, `.rodata.…`, `.bss.…`, `.tdata.…`, `.tbss.…`, to which `as`
  gives implied flags) has exactly the family's flags (for `.rodata.…`, merge flags may be
  added); every occurrence of a custom name has the same flags; flags are consistent (`merge`
  exactly when `entsize > 0`, `entsize < 2 ^ 31`, `strings` only with `merge`, `merge` not with
  `exec`, `nobits` neither with `exec` nor `merge`).
* **Mergeable sections.** They contain only bytes, zero fill, labels, comments, `.comm` items and alignments dividing
  the entry size; each fragment's contents, counting alignment padding, are a whole number of
  entries; labels are at entry boundaries; in string sections (`strings`), a non-empty fragment
  ends with a zero entry.
* **Items.** `@nobits` sections contain only zero fill, alignment, labels, comments and `.comm` items. Instructions, `.loc`
  and CFI appear only in code (`exec`) sections, and `.loc` only in allocated ones, as does the
  next instruction after a `.loc` in program order (which `as` attaches it to); every `.loc`
  is followed by an instruction before the next `.loc`. `.loc` names
  a file of `p.files` (numbered from 1), with line from 1 (`as` emits no row for line 0) and below `2 ^ 31` (`as` reads it as signed) and
  column below `2 ^ 32`. Alignments are at most `2 ^ maxLog2Align`; `.zero` counts are below
  `2 ^ 63`. Within each section fragment, `.cfi_startproc`/`.cfi_endproc` alternate, starting
  with `startproc` and ending closed; other CFI directives are between them;
  `.cfi_restore_state` follows a matching `.cfi_remember_state` of the same procedure; CFI
  register numbers are below `2 ^ 16`, and not the column of the return-address signing state
  (`Arch.cfiRaStateReg`, whose only rule is `.cfi_negate_ra_state`'s toggle), and offsets in
  `[-2 ^ 31, 2 ^ 31)`; `.cfi_negate_ra_state` appears only on architectures with that state;
  `.cfi_offset` offsets
  and negative `.cfi_def_cfa`/`.cfi_def_cfa_offset` offsets are multiples of
  `Arch.cfiOffsetAlign` (`as` rejects an unaligned register save offset, and factors an
  unaligned negative CFA offset and rounds it silently). A relative directive
  (`.cfi_adjust_cfa_offset`, `.cfi_rel_offset`) is also checked as the absolute one `as` writes
  for it (`Cfi.resolve`, with the CFA offset tracked from `Arch.cfiInitialCfaOffset` at each
  `.cfi_startproc` through `def_cfa`, `def_cfa_offset`, adjustments and remember/restore): the
  resulting offset is in range, and aligned as above: the register save offset of
  `.cfi_rel_offset` always (`as` rejects it otherwise, as for `.cfi_offset`), the CFA offset of
  `.cfi_adjust_cfa_offset` when negative (`as` would round it). A comment's text is one line of printable
  characters (`commentOk`); comments may appear in any section. A `.comm` item (`Item.comm`)
  names a common symbol of `p` (`Definition.common`), at most one per symbol, and may appear in
  any section.
* **Instructions.** The architecture's printer renders them faithfully (`Arch.instrIssues` is
  empty); the names they refer to are plain (`Names.isPlain`), or, when the printer quotes
  names (`Arch.quotesInstrNames`, x86-64), do not end in `\` (`instrNameError`); both labels of
  a label difference `a - b` in an operand (`Arch.instrDiffs`) are defined in the same section.
  (Whether the value fits the operand is encodability.)
* **Data words.** Their shape is supported (`Arch.wordShape`): a constant that fits the width,
  `sym + a`, `sym + a - .`, `l₁ - l₂` with both labels defined in the same section, or a
  modified symbol. A word `as` resolves itself (`l₁ - l₂`, or `sym + a - .` with `sym` defined
  in the word's section) of fewer than 8 bytes has a section size bound (`sectionBounds`, of the
  labels' section; plus `|a|`) below `2 ^ (8 · width - 1)`, so its value fits.
* **Labels.** Each label is a valid name, not a reserved name (`reservedNames`:
  `_GLOBAL_OFFSET_TABLE_`), is defined at most once in the program, and differs from every
  section name. A label that is not a local label (`.L…`) is the label of a symbol
  defined at it.
* **References.** Every name an instruction or data word refers to is defined in `p` or is a
  symbol of `p`, and is not reserved; a name under a relocation modifier is a symbol of `p`
  whose name `as` reads there (`ModifierNameOk`), of type `tlsObject` exactly when the modifier is a TLS one (`@tpoff`, `@gottpoff`,
  `@tlsgd`, `@tlsld`, `@dtpoff`); a name under `@PLT` (`Arch.instrPltRefs`) is a global or weak
  symbol, and the target of a direct `jmp` under `@PLT` is not a global (non-weak) symbol of
  non-default visibility defined in the jump's section; a thread-local name (a label in a TLS
  section or a `tlsObject` symbol) appears only under a TLS modifier or in a label difference,
  in each operand where it appears (`Arch.instrPlainRefs`).
* **Symbols.** Names are valid, unique, not reserved, not local labels (`.L…`), and not section
  names (`Program.symbolSectionNames`: the program's, the standard ones, and `.note.GNU-stack`
  and `.note.gnu.property`, which the printer emits). Local symbols have default visibility and are defined here. A symbol defined at a label has exactly
  one such label; its type matches its section (`function` in a code section, `tlsObject`
  exactly in TLS sections); its alignment is at most `2 ^ maxLog2Align` and, if more
  than one byte, is established by an alignment item before the label, with only labels, `.loc`, CFI, comments,
  `.comm` items, empty zero fill and other alignment items in between; a size `bytes n` has
  `n < 2 ^ 64`, and a size `untilLabel e` names the symbol's own label (size 0) or a label `e`
  defined after it, in program order, in a section of the same name and flags. A common symbol has no label, is not
  weak, has type `object`, a size below `2 ^ 64` (`2 ^ 63` if local: it is allocated), and an
  alignment that is a power of two of at
  most `2 ^ maxLog2Align` bytes.
* **Files.** File names are non-empty, do not end in `/`, and contain no NUL.

Integer data items fit their width by construction (`Item.int` takes a proof of `intOk`), since
the item only holds bytes.
-/

@[expose] public section

namespace VerifiedAsm

open Names

/-- Where an error is. Section and item indices count from 0 in `Program.sections` and
`Section.items`; symbol and file indices in `Program.symbols` and `Program.files`. -/
inductive Pos where
  | «section» (sec : Nat)
  | item (sec idx : Nat)
  | symbol (idx : Nat)
  | file (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What is wrong. -/
inductive ErrorKind where
  | invalidSectionName (name : String)
  | reservedSectionName (name : String)
  /-- A custom name in a standard family (`.text.…`, …) with other flags than the family's. -/
  | sectionFamilyFlags (name : String)
  | inconsistentSectionFlags (name : String)
  | invalidSectionFlags (name : String)
  /-- Contents of a mergeable section that are not whole entries (see the specification). -/
  | mergeContents (name : String)
  /-- An item other than zero fill, alignment, a label, a comment or a `.comm` item in a
  `@nobits` section. -/
  | itemInNobits
  | instrOutsideCode
  | locOutsideCode
  | badLocFile (file : Nat)
  /-- A `.loc` line of 0 (`as` emits no row) or from `2 ^ 31`, or a column from `2 ^ 32`. -/
  | badLocLine
  | cfiOutsideCode
  | cfiUnbalanced
  /-- `.cfi_restore_state` without a matching `.cfi_remember_state`. -/
  | cfiRestoreWithoutRemember
  /-- A CFI offset out of range or not a multiple of `Arch.cfiOffsetAlign` where it must be: an
  operand, or the offset the assembler computes for a relative directive (`Cfi.resolve`). -/
  | badCfiOffset (offset : Int)
  /-- A CFI register number of `2 ^ 16` or more. -/
  | badCfiRegister (reg : Nat)
  /-- `.cfi_negate_ra_state` on an architecture without the return-address signing state
  (`Arch.cfiRaStateReg` is `none`: x86-64). -/
  | cfiNegateRaState
  /-- A CFI rule for the return-address signing state's column (`Arch.cfiRaStateReg`: AArch64's
  34), which only `.cfi_negate_ra_state` may change. -/
  | cfiRaStateRegister (reg : Nat)
  /-- A comment whose text is not one line of printable characters (`commentOk`). -/
  | badComment (text : String)
  /-- A `.zero` count of `2 ^ 63` or more, which `as` reads as negative. -/
  | zeroTooLarge (n : Nat)
  | alignTooLarge (log2 : Nat)
  /-- An instruction or data word the architecture's printer cannot render faithfully. -/
  | form (issue : FormIssue)
  | wordOutOfRange (bytes : Nat) (value : Int)
  /-- `a - b` in a data word or instruction operand with `a` and `b` not defined in the same
  section. -/
  | diffSections (a b : String)
  /-- A data word of the given width that `as` resolves within its section, whose value may not
  fit the width (the section's size bound allows it). -/
  | wordMayOverflow (bytes : Nat)
  | invalidLabelName (l : String)
  | duplicateLabel (l : String)
  | labelIsSectionName (l : String)
  /-- A label that is neither local (`.L…`) nor the label of a symbol defined at it. -/
  | labelNotSymbol (l : String)
  | undefinedReference (l : String)
  /-- A name under a relocation modifier that is not a symbol-table entry. -/
  | modifierNotSymbol (l : String)
  /-- A TLS modifier on a symbol that is not a `tlsObject`, or another modifier on one that is
  (`tls` says which). -/
  | modifierSymbolType (l : String) (tls : Bool)
  /-- `sym@PLT` with `sym` local, or a direct `jmp sym@PLT` to a global (not weak) `sym` of
  non-default visibility defined in the jump's section: `as` resolves the reference itself or
  makes it section-relative, dropping the PLT relocation. -/
  | pltTarget (l : String)
  /-- A reference without a TLS modifier to a thread-local name (a label in a TLS section or a
  `tlsObject` symbol): its address is per thread, so only label differences within TLS sections
  and TLS modifiers are meaningful (`as` accepts the reference; the linker does not). -/
  | plainTlsReference (l : String)
  /-- A pending `.loc` consumed by an instruction in a section that takes no line information
  (`as` carries `.loc` across section switches to the next instruction). -/
  | locConsumedOutsideCode
  /-- A `.loc` no instruction consumes: another `.loc` comes first (`as` then emits this row at
  the later directive's address, not at an instruction), or no instruction follows (`as` drops
  the row). -/
  | locNotConsumed
  /-- A name `as` gives a special meaning (`reservedNames`), as a label, symbol or reference. -/
  | reservedName (l : String)
  /-- An instruction refers to a name needing quotes, which the architecture's printer does not
  quote (`Arch.quotesInstrNames` is `false`). -/
  | quotedNameInInstr (l : String)
  /-- An instruction refers to a name ending in `\`, printed `"…\\"`: GNU `as` (2.41 and 2.46,
  x86-64) reads its closing `\"` as an escaped quote in an instruction operand ("unbalanced
  double quotes in operand"). Data words may refer to such names. -/
  | backslashNameInInstr (l : String)
  /-- A name under a relocation modifier that `as` does not read there (`ModifierNameOk`): with
  a printer that quotes names (`Arch.quotesInstrNames`), one containing `,` or `;` (GNU `as`
  2.41 and 2.46 on x86-64 report junk after the quoted name, in instructions and data words
  alike); otherwise one that is neither plain (`Names.isPlain`) nor plain but for a leading `$`
  (`Names.isDollarPlain`). -/
  | quotedNameUnderModifier (l : String)
  | invalidSymbolName (name : String)
  | duplicateSymbol (name : String)
  | localLabelSymbol (name : String)
  | symbolIsSectionName (name : String)
  | localUndefined (name : String)
  | localVisibility (name : String)
  /-- A symbol defined at a label whose label is not defined. -/
  | missingLabel (name : String)
  | typeSectionMismatch (name : String)
  | symbolMisaligned (name : String)
  | badSizeLabel (name end_ : String)
  | sizeTooLarge (name : String)
  | commonHasLabel (name : String)
  | weakCommon (name : String)
  | commonNotObject (name : String)
  | badCommonAlign (name : String) (align : Nat)
  /-- A `.comm` item (`Item.comm`) naming no common symbol of the table. -/
  | commNotCommon (name : String)
  /-- A second `.comm` item for the same common symbol. -/
  | duplicateComm (name : String)
  | badFileName (name : String)
  -- Code-model errors (`Program.checkCodeModel`, in `X86Asm.Program.CodeModel`).
  /-- A reference to a preemptible symbol other than through the GOT or PLT (or an absolute
  64-bit word in writable data): it would bind to the local definition, or need a text
  relocation. -/
  | preemptibleDirect (l : String)
  /-- An absolute reference under `pie`/`pic` that needs a dynamic relocation the code model
  does not allow: any in code or read-only data, or one narrower than 64 bits. -/
  | absoluteInPic (l : String)
  /-- A relocated reference to a symbol in a field of fewer than 4 bytes, or a narrow
PC-relative one `as` resolves itself whose displacement the checker cannot bound within the
field. -/
  | narrowReference (l : String)
  /-- A TLS modifier the code model or the symbol does not allow (`@tpoff` on a preemptible
  symbol or in `pic`; `@gottpoff` in `pic` without the opt-in or on an undefined weak symbol;
  `@tlsgd` on an undefined weak symbol; `@tlsld` outside `pic`; `@dtpoff` in an executable's
  code or in a data word of an executable section; see `Program.checkCodeModel`). -/
  | tlsModel (l : String) (m : String)
  /-- `@tlsgd`/`@tlsld` outside the psABI's general- and local-dynamic sequences. -/
  | tlsSequence (l : String)
  /-- A direct (PC-relative or absolute) reference to a nullable symbol (an undefined weak
  symbol, which may have address zero), other than a 64-bit word in writable data, or a
  `sym@PLT` branch to one (`ld` resolves it to the image base when `sym` is hidden). -/
  | nullableDirect (l : String)
  /-- `@PLT` outside a direct `call`/`jmp` target: `sym@PLT(%rip)` is the address of the local
  PLT entry, not of the function. -/
  | pltOutsideBranch (l : String)
  /-- `@gottpoff` other than in `movq sym@gottpoff(%rip), %r64`, the form the linker can relax to
  local-exec without changing the flags. -/
  | gottpoffForm (l : String)
  /-- An x86-64 GOT, PLT or TLS reference under modifier `m` (`PLT` also for a direct branch to a
  global symbol) from a non-allocated section, which GNU `ld` refuses there
  (`SectionName.makesEntries`, `X86Asm.Ref.gotPltTls`). -/
  | nonAllocEntry (l : String) (m : String)
  /-- A relocation (an encoder fixup or a data word's relocation) of a kind the code model does
  not allow for its symbol (`CodeModel.kindOk`; see `X86Asm.Link.Relocs`). -/
  | relocKind (l : String) (kind : String)
  /-- A symbolic `(%eip)` operand under `pie`/`pic`: the address is truncated to 32 bits, so it
  is wrong once the image is mapped above 4 GiB. -/
  | eipReference (l : String)
  /-- A reference to a weak symbol that `as` resolves itself (a same-section `w - .` word or
  label difference `w - .Lx`): a strong definition elsewhere may replace `w` at static link
  time, and the folded value would still reach the weak one. -/
  | replaceableFolded (l : String)
  /-- A `sym@PLT` branch with a nonzero addend: it would jump into the PLT stub. -/
  | pltAddend (l : String)
  /-- A direct reference that relies on a copy relocation or a canonical PLT entry, in a field
  of at most 32 bits, with an addend beyond the range theorem's bound (the x86-64 checker's
  `Check.addendBound`, `2 ^ 22`): the relocation need not fit (`ld`: "relocation truncated to
  fit"). -/
  | addendRange (l : String)
  /-- A reference `as` folds (a label difference, or a PC-relative reference to a label of its
  own section) involving a label in a mergeable (`SHF_MERGE`) section: `ld` may merge or move
  its entries independently, so the folded value need not hold after linking. -/
  | mergeFolded (l : String)
  /-- A label difference `a - b` that `as` folds into an instruction field (an immediate or
  displacement) which the checker cannot show holds it: `as` rejects the value ("value of 256
  too large for field of 1 byte"). -/
  | foldedOutOfRange (a b : String)
  /-- An instruction with a symbolic operand that the encoder cannot encode, so its relocations
  are not known (`X86Asm.Link.Relocs`). -/
  | unencodedReference (l : String)
  -- Landing-pad errors (`Program.checkLandingPadsWith`, in `VerifiedAsm.Program.LandingPads`).
  /-- A requested landing-pad target (a label an indirect branch under branch tracking reaches)
  that is not defined in an allocated code section followed (past zero-size items) by an
  instruction the caller's landing-pad test accepts (x86-64 CET: `endbr64`). -/
  | missingLandingPad (l : String)
  /-- An error of one of the architecture's own checker rules, described by `what` (an
  architecture other than x86-64 reports its rules with this constructor rather than x86-named
  ones; the core's checker never gives it). -/
  | arch (what : String)
  deriving DecidableEq, Repr, Inhabited

/-- An error and its position. -/
structure CheckError where
  pos : Pos
  kind : ErrorKind
  deriving DecidableEq, Repr, Inhabited

instance : ToString CheckError where
  toString e := s!"{repr e.pos}: {repr e.kind}"

namespace Check

/-! ## Scans

The passes that carry state from one element to the next (the first flags of each custom
section name, the open CFI procedure, the symbols seen so far, the pending `.loc`) are written
as scans: a step function returns the next state and the errors at one element, and `scan` runs
it over a list. `Program.WellFormed` (`VerifiedAsm.Program.WellFormed`) states, for each pass,
when its scan reports nothing. -/

/-- Run the state machine `step` over `xs` from the state `s`: the final state, and the errors of
every step in order. -/
def scan {σ α : Type} (step : σ → α → σ × List CheckError) : σ → List α → σ × List CheckError
  | s, [] => (s, [])
  | s, x :: xs =>
    let r := step s x
    let t := scan step r.1 xs
    (t.1, r.2 ++ t.2)

/-- `scan` appending the errors to an accumulator `acc`, so that the compiled code is a loop. -/
def scanInto {σ α : Type} (step : σ → α → σ × List CheckError) :
    σ → List α → Array CheckError → σ × Array CheckError
  | s, [], acc => (s, acc)
  | s, x :: xs, acc =>
    let r := step s x
    scanInto step r.1 xs (acc ++ r.2)

theorem scanInto_eq {σ α : Type} (step : σ → α → σ × List CheckError) (s : σ) (xs : List α)
    (acc : Array CheckError) :
    scanInto step s xs acc = ((scan step s xs).1, acc ++ (scan step s xs).2) := by
  induction xs generalizing s acc with
  | nil => simp [scanInto, scan]
  | cons x xs ih =>
    simp only [scanInto, scan, ih, Prod.mk.injEq, true_and]
    apply Array.ext'
    simp

/-- `scan` with a step `stepInto` that appends its errors to the accumulator itself. -/
def scanWith {σ α : Type} (stepInto : σ → α → Array CheckError → σ × Array CheckError) :
    σ → List α → Array CheckError → σ × Array CheckError
  | s, [], acc => (s, acc)
  | s, x :: xs, acc =>
    let r := stepInto s x acc
    scanWith stepInto r.1 xs r.2

theorem scanWith_eq {σ α : Type} (step : σ → α → σ × List CheckError)
    (stepInto : σ → α → Array CheckError → σ × Array CheckError)
    (h : ∀ s x acc, stepInto s x acc = ((step s x).1, acc ++ (step s x).2)) (s : σ) (xs : List α)
    (acc : Array CheckError) :
    scanWith stepInto s xs acc = ((scan step s xs).1, acc ++ (scan step s xs).2) := by
  induction xs generalizing s acc with
  | nil => simp [scanWith, scan]
  | cons x xs ih =>
    simp only [scanWith, scan, h, ih, Prod.mk.injEq, true_and]
    apply Array.ext'
    simp

/-- Push `e` if `b`. -/
@[inline] def pushIf (acc : Array CheckError) (b : Bool) (e : CheckError) : Array CheckError :=
  if b then acc.push e else acc

theorem pushIf_eq (acc : Array CheckError) (b : Bool) (e : CheckError) :
    pushIf acc b e = acc ++ (if b then [e] else []) := by
  unfold pushIf; cases b <;> simp

theorem foldl_into {α : Type} (f : α → List CheckError)
    (g : Array CheckError → α → Array CheckError) (hg : ∀ acc x, g acc x = acc ++ f x) :
    ∀ (l : List α) (acc : Array CheckError), l.foldl g acc = acc ++ l.flatMap f
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, hg, foldl_into f g hg l]
    apply Array.ext'
    simp

/-- `scan` through an accumulator (`scanInto`). -/
def scanTR {σ α : Type} (step : σ → α → σ × List CheckError) (s : σ) (xs : List α) :
    σ × List CheckError :=
  let r := scanInto step s xs #[]
  (r.1, r.2.toList)

@[csimp] theorem scan_eq_scanTR : @scan = @scanTR := by
  funext σ α step s xs; simp [scanTR, scanInto_eq]

/-! ## Sections -/

/-- The errors of a custom section's name and flags, other than inconsistency with another
occurrence of the name. -/
def customSectionErrors (pos : Pos) (n : String) (f : SectionFlags) : List CheckError :=
  (if !validName n then [⟨pos, .invalidSectionName n⟩] else []) ++
  (if reservedSection n then [⟨pos, .reservedSectionName n⟩] else []) ++
  (if !decide (FamilyFlagsOk n f) then [⟨pos, .sectionFamilyFlags n⟩] else []) ++
  (if !decide f.Consistent then [⟨pos, .invalidSectionFlags n⟩] else [])

/-- One section of the section pass; the state maps each custom name seen to the flags of its
first occurrence. -/
def sectionStep {A : Arch} (seen : Std.HashMap String SectionFlags) :
    Section A × Nat → Std.HashMap String SectionFlags × List CheckError
  | (s, si) =>
    match s.name with
    | .custom n f =>
      let pos := Pos.section si
      match seen[n]? with
      | some f' =>
        (seen, customSectionErrors pos n f ++
          (if f' != f then [⟨pos, .inconsistentSectionFlags n⟩] else []))
      | none => (seen.insert n f, customSectionErrors pos n f)
    | _ => (seen, [])

variable {A : Arch}

/-- Every item of the program with its position and section. -/
def items (p : Program A) : List (Pos × SectionName × Item A) :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.map fun (it, ii) => (Pos.item si ii, s.name, it)

/-- Section-level errors. -/
def sectionErrors (p : Program A) : List CheckError :=
  (scan sectionStep {} p.sections.zipIdx).2

/-! ## Items -/

/-- The state of the merge-contents scan of a fragment: the offset, the length of the trailing
run of zero bytes, and whether every item so far is acceptable. -/
structure MergeScan where
  off : Nat := 0
  zeros : Nat := 0
  ok : Bool := true

/-- One item of the merge-contents scan of a fragment with entry size `e`: the item must be one
`MergeItemOk` allows, and a label must be at an entry boundary. Alignment padding (zero bytes,
as merge sections are not code) is counted; only the length of the trailing run of zero bytes
is tracked, so large `.zero` runs cost nothing. -/
def mergeStep (e : Nat) (st : MergeScan) (it : Item A) : MergeScan :=
  let st' : MergeScan := match it with
    | .kraken (.byteArray b) =>
      let tz := (b.toList.reverse.takeWhile (· == 0)).length
      { st with off := st.off + b.size, zeros := if tz == b.size then st.zeros + tz else tz }
    | .zero n => { st with off := st.off + n, zeros := st.zeros + n }
    | .kraken (.label _) => if st.off % e != 0 then { st with ok := false } else st
    | .align k _ =>
      -- Too large an alignment is refused (`MergeItemOk`); don't compute `2 ^ k`.
      if k ≤ maxLog2Align then
        let pad := alignPadding k st.off
        { st with off := st.off + pad, zeros := st.zeros + pad }
      else st
    | _ => st
  { st' with ok := st'.ok && decide (MergeItemOk e it) }

/-- `mergeStep` over items, stopping at the first refused item (the result is then known). -/
def mergeRun (e : Nat) : MergeScan → List (Item A) → MergeScan
  | st, [] => st
  | st, it :: its => if st.ok then mergeRun e (mergeStep e st it) its else st

/-- Whether the contents of a mergeable section fragment are whole entries (see the
specification; `VerifiedAsm.MergeOk` states it over the fragment's bytes). -/
def mergeContentsOk (s : SectionName) (items : List (Item A)) : Bool :=
  let e := s.flags.entsize
  e == 0 ||
    let r := mergeRun e {} items
    r.ok && r.off % e == 0 && (!s.flags.strings || r.off == 0 || e ≤ r.zeros)

/-- An upper bound on the size of each section (by name, over all its fragments;
`Item.sizeBound`). -/
def sectionBounds (p : Program A) : Std.HashMap String Nat :=
  p.sections.foldl (init := {}) fun m s =>
    let n := s.items.foldl (init := 0) fun acc it => acc + it.sizeBound A
    m.insert s.name.name (m.getD s.name.name 0 + n)

/-- The offsets of a CFI directive's operands, which must be in 32 bits (`Int32Ok`). -/
def cfiOffsets : CfiDirective → List Int
  | .defCfa _ o | .defCfaOffset o | .offset _ o | .relOffset _ o => [o]
  | .adjustCfaOffset d => [d]
  | _ => []

/-- The CFA offsets a CFI directive sets, which must be aligned when negative
(`CfaOffsetAligned`). -/
def cfiCfaOffsets : CfiDirective → List Int
  | .defCfa _ o | .defCfaOffset o => [o]
  | _ => []

/-- The errors of a CFI directive `c` at `pos` that do not depend on the directives before it, in
a section that is code if `code`. -/
def cfiErrors (A : Arch) (code : Bool) (pos : Pos) (c : CfiDirective) : List CheckError :=
  (if !code then [⟨pos, .cfiOutsideCode⟩] else []) ++
  c.regs.flatMap (fun r =>
    (if !decide (CfiRegOk r) then [⟨pos, .badCfiRegister r⟩] else []) ++
    (if A.cfiRaStateReg == some r then [⟨pos, .cfiRaStateRegister r⟩] else [])) ++
  (if c == .negateRaState && A.cfiRaStateReg.isNone then [⟨pos, .cfiNegateRaState⟩] else []) ++
  (cfiOffsets c).flatMap (fun o =>
    if !decide (Int32Ok o) then [⟨pos, .badCfiOffset o⟩] else []) ++
  (cfiCfaOffsets c).flatMap (fun o =>
    if !decide (CfaOffsetAligned A o) then [⟨pos, .badCfiOffset o⟩] else [])

/-- `cfiErrors` pushed into the accumulator `acc`. -/
def cfiErrorsInto (A : Arch) (code : Bool) (pos : Pos) (c : CfiDirective)
    (acc : Array CheckError) : Array CheckError :=
  let acc := pushIf acc (!code) ⟨pos, .cfiOutsideCode⟩
  let acc := c.regs.foldl (init := acc) fun acc r =>
    pushIf (pushIf acc (!decide (CfiRegOk r)) ⟨pos, .badCfiRegister r⟩)
      (A.cfiRaStateReg == some r) ⟨pos, .cfiRaStateRegister r⟩
  let acc := pushIf acc (c == .negateRaState && A.cfiRaStateReg.isNone) ⟨pos, .cfiNegateRaState⟩
  let acc := (cfiOffsets c).foldl (init := acc) fun acc o =>
    pushIf acc (!decide (Int32Ok o)) ⟨pos, .badCfiOffset o⟩
  (cfiCfaOffsets c).foldl (init := acc) fun acc o =>
    pushIf acc (!decide (CfaOffsetAligned A o)) ⟨pos, .badCfiOffset o⟩

theorem cfiErrorsInto_eq (A : Arch) (code : Bool) (pos : Pos) (c : CfiDirective)
    (acc : Array CheckError) : cfiErrorsInto A code pos c acc = acc ++ cfiErrors A code pos c := by
  unfold cfiErrorsInto cfiErrors
  simp only [pushIf_eq]
  rw [foldl_into _ _ (fun _ _ => rfl), foldl_into _ _ (fun _ _ => rfl),
    foldl_into (fun r => (if !decide (CfiRegOk r) then [(⟨pos, .badCfiRegister r⟩ : CheckError)]
      else []) ++ (if A.cfiRaStateReg == some r then [⟨pos, .cfiRaStateRegister r⟩] else []))
      _ (fun _ _ => by apply Array.ext'; simp)]
  apply Array.ext'
  simp

/-- The errors of an item that do not depend on the items before it, in a section named `sec`
(`code` and `nobits` its `isCode` and `isNobits`, computed once per fragment) of a program with
`nfiles` files. -/
def itemErrorsAt (A : Arch) (nfiles : Nat) (code nobits : Bool) (sec : SectionName) (pos : Pos)
    (it : Item A) : List CheckError :=
  (if nobits && !decide it.AllowedInNobits then [⟨pos, .itemInNobits⟩] else []) ++
  match it with
  | .kraken (.instr i) =>
    (if !code then [⟨pos, .instrOutsideCode⟩] else []) ++
      (A.instrIssues i).map fun issue => ⟨pos, .form issue⟩
  | .align k _ => if k > maxLog2Align then [⟨pos, .alignTooLarge k⟩] else []
  | .zero n => if !decide (ZeroCountOk n) then [⟨pos, .zeroTooLarge n⟩] else []
  | .loc f l c =>
    (if !sec.takesLines then [⟨pos, .locOutsideCode⟩] else []) ++
    (if !decide (LocFileOk nfiles f) then [⟨pos, .badLocFile f⟩] else []) ++
    (if !decide (LocLineOk l c) then [⟨pos, .badLocLine⟩] else [])
  | .cfi c => cfiErrors A code pos c
  | .comment t => if !commentOk t then [⟨pos, .badComment t⟩] else []
  | _ => []

/-- The CFI state of the item pass within a section fragment: the open `.cfi_startproc`, if any,
the depth of remembered CFI states, and the CFA offset the assembler tracks (`Cfi.State`). -/
structure CfiScan where
  open_ : Option Nat := none
  depth : Nat := 0
  cfa : Cfi.State

/-- One CFI directive `c`, the item `ii` at `pos`, of the item pass: the errors that depend on the
directives before it. -/
def cfiStep (A : Arch) (pos : Pos) (ii : Nat) (st : CfiScan) (c : CfiDirective) :
    CfiScan × List CheckError :=
  -- A relative directive: the absolute one the assembler writes for it must pass the checks of
  -- its kind too.
  let relErrs : List CheckError :=
    if st.open_.isSome && c.isRelative then
      match Cfi.resolve st.cfa.cfa c with
      | .defCfaOffset o =>
        if !decide (Int32Ok o ∧ CfaOffsetAligned A o) then [⟨pos, .badCfiOffset o⟩] else []
      | .offset _ o =>
        if !decide (Int32Ok o ∧ CfiOffsetAligned A o) then [⟨pos, .badCfiOffset o⟩] else []
      | _ => []
    else []
  let r : CfiScan × List CheckError := match c, st.open_ with
    | .startproc, none => ({ open_ := some ii, depth := 0, cfa := { cfa := A.cfiInitialCfaOffset } }, [])
    | .startproc, some _ => (st, [⟨pos, .cfiUnbalanced⟩])
    | .endproc, some _ => ({ st with open_ := none }, [])
    | _, none => (st, [⟨pos, .cfiUnbalanced⟩])
    | .rememberState, some _ => ({ st with depth := st.depth + 1 }, [])
    | .restoreState, some _ =>
      if st.depth == 0 then (st, [⟨pos, .cfiRestoreWithoutRemember⟩])
      else ({ st with depth := st.depth - 1 }, [])
    | .offset _ o, some _ =>
      (st, if !decide (CfiOffsetAligned A o) then [⟨pos, .badCfiOffset o⟩] else [])
    | _, some _ => (st, [])
  let st' := if r.1.open_.isSome then { r.1 with cfa := Cfi.step r.1.cfa c } else r.1
  (st', relErrs ++ r.2)

/-- `cfiStep` pushing its errors into the accumulator `acc`. -/
def cfiStepInto (A : Arch) (pos : Pos) (ii : Nat) (st : CfiScan) (c : CfiDirective)
    (acc : Array CheckError) : CfiScan × Array CheckError :=
  let acc :=
    if st.open_.isSome && c.isRelative then
      match Cfi.resolve st.cfa.cfa c with
      | .defCfaOffset o => pushIf acc (!decide (Int32Ok o ∧ CfaOffsetAligned A o)) ⟨pos, .badCfiOffset o⟩
      | .offset _ o => pushIf acc (!decide (Int32Ok o ∧ CfiOffsetAligned A o)) ⟨pos, .badCfiOffset o⟩
      | _ => acc
    else acc
  let r : CfiScan × Array CheckError := match c, st.open_ with
    | .startproc, none =>
      ({ open_ := some ii, depth := 0, cfa := { cfa := A.cfiInitialCfaOffset } }, acc)
    | .startproc, some _ => (st, acc.push ⟨pos, .cfiUnbalanced⟩)
    | .endproc, some _ => ({ st with open_ := none }, acc)
    | _, none => (st, acc.push ⟨pos, .cfiUnbalanced⟩)
    | .rememberState, some _ => ({ st with depth := st.depth + 1 }, acc)
    | .restoreState, some _ =>
      if st.depth == 0 then (st, acc.push ⟨pos, .cfiRestoreWithoutRemember⟩)
      else ({ st with depth := st.depth - 1 }, acc)
    | .offset _ o, some _ => (st, pushIf acc (!decide (CfiOffsetAligned A o)) ⟨pos, .badCfiOffset o⟩)
    | _, some _ => (st, acc)
  let st' := if r.1.open_.isSome then { r.1 with cfa := Cfi.step r.1.cfa c } else r.1
  (st', r.2)

theorem cfiStepInto_eq (A : Arch) (pos : Pos) (ii : Nat) (st : CfiScan) (c : CfiDirective)
    (acc : Array CheckError) :
    cfiStepInto A pos ii st c acc = ((cfiStep A pos ii st c).1, acc ++ (cfiStep A pos ii st c).2) := by
  obtain ⟨o, d, cfa⟩ := st
  cases o <;> cases c <;> simp only [cfiStepInto, cfiStep, pushIf_eq] <;>
    (try split) <;> (try split) <;> (try split) <;> simp_all <;> (apply Array.ext' <;> simp)

/-- One item of the item pass, in fragment `si` of a section named `sec` (`code`, `nobits`: see
`itemErrorsAt`). -/
def itemStep (A : Arch) (nfiles : Nat) (code nobits : Bool) (sec : SectionName) (si : Nat)
    (st : CfiScan) : Item A × Nat → CfiScan × List CheckError
  | (it, ii) =>
    let pos := Pos.item si ii
    let e := itemErrorsAt A nfiles code nobits sec pos it
    match it with
    | .cfi c =>
      let r := cfiStep A pos ii st c
      (r.1, e ++ r.2)
    | _ => (st, e)

/-- `itemStep` pushing its errors into the accumulator `acc`. -/
def itemStepInto (A : Arch) (nfiles : Nat) (code nobits : Bool) (sec : SectionName) (si : Nat)
    (st : CfiScan) : Item A × Nat → Array CheckError → CfiScan × Array CheckError
  | (it, ii), acc =>
    let pos := Pos.item si ii
    match it with
    | .cfi c =>
      let acc := pushIf acc (nobits && !decide (Item.AllowedInNobits (.cfi c : Item A)))
        ⟨pos, .itemInNobits⟩
      cfiStepInto A pos ii st c (cfiErrorsInto A code pos c acc)
    | _ => (st, acc ++ itemErrorsAt A nfiles code nobits sec pos it)

theorem itemStepInto_eq (A : Arch) (nfiles : Nat) (code nobits : Bool) (sec : SectionName)
    (si : Nat) (st : CfiScan) (x : Item A × Nat) (acc : Array CheckError) :
    itemStepInto A nfiles code nobits sec si st x acc =
      ((itemStep A nfiles code nobits sec si st x).1,
        acc ++ (itemStep A nfiles code nobits sec si st x).2) := by
  obtain ⟨it, ii⟩ := x
  cases it with
  | cfi c =>
    simp only [itemStepInto, itemStep, itemErrorsAt, cfiStepInto_eq, cfiErrorsInto_eq, pushIf_eq,
      Prod.mk.injEq, true_and]
    apply Array.ext'
    simp
  | _ => rfl

/-- The item errors of fragment `si`, `s`, of a program with `nfiles` files. -/
def sectionItemErrors (A : Arch) (nfiles : Nat) (s : Section A) (si : Nat) : List CheckError :=
  let merge : List CheckError :=
    if s.name.flags.merge && !mergeContentsOk s.name s.items then
      [⟨.section si, .mergeContents s.name.name⟩] else []
  let code := s.name.isCode
  let nobits := s.name.isNobits
  let r := scan (itemStep A nfiles code nobits s.name si)
    { cfa := { cfa := A.cfiInitialCfaOffset } } s.items.zipIdx
  merge ++ r.2 ++ match r.1.open_ with
    | some ii => [⟨.item si ii, .cfiUnbalanced⟩]
    | none => []

/-- Errors of individual items, other than words and references. -/
def itemErrors (p : Program A) : List CheckError :=
  let nfiles := p.files.length
  p.sections.zipIdx.flatMap fun (s, si) => sectionItemErrors A nfiles s si

/-- `sectionItemErrors` appended to the accumulator `acc`. -/
def sectionItemErrorsInto (A : Arch) (nfiles : Nat) (s : Section A) (si : Nat)
    (acc : Array CheckError) : Array CheckError :=
  let acc := if s.name.flags.merge && !mergeContentsOk s.name s.items then
    acc.push ⟨.section si, .mergeContents s.name.name⟩ else acc
  let r := scanWith (itemStepInto A nfiles s.name.isCode s.name.isNobits s.name si)
    { cfa := { cfa := A.cfiInitialCfaOffset } } s.items.zipIdx acc
  match r.1.open_ with
  | some ii => r.2.push ⟨.item si ii, .cfiUnbalanced⟩
  | none => r.2

theorem sectionItemErrorsInto_eq (A : Arch) (nfiles : Nat) (s : Section A) (si : Nat)
    (acc : Array CheckError) :
    sectionItemErrorsInto A nfiles s si acc = acc ++ sectionItemErrors A nfiles s si := by
  unfold sectionItemErrorsInto sectionItemErrors
  simp only [scanWith_eq _ _ (itemStepInto_eq A nfiles _ _ _ si)]
  apply Array.ext'
  split <;> split <;> simp_all

/-- `itemErrors` with one accumulator for every fragment, so that the compiled code is a loop
that never copies the errors. -/
def itemErrorsTR (p : Program A) : List CheckError :=
  (go p.files.length p.sections 0 #[]).toList
where
  go (nfiles : Nat) : List (Section A) → Nat → Array CheckError → Array CheckError
    | [], _, acc => acc
    | s :: ss, si, acc => go nfiles ss (si + 1) (sectionItemErrorsInto A nfiles s si acc)

theorem itemErrorsTR.go_eq (nfiles : Nat) (ss : List (Section A)) (si : Nat)
    (acc : Array CheckError) :
    (itemErrorsTR.go nfiles ss si acc).toList =
      acc.toList ++ (ss.zipIdx si).flatMap fun (s, si) => sectionItemErrors A nfiles s si := by
  induction ss generalizing si acc with
  | nil => simp [go]
  | cons s ss ih => simp [go, ih, sectionItemErrorsInto_eq, List.zipIdx_cons]

@[csimp] theorem itemErrors_eq_itemErrorsTR : @itemErrors = @itemErrorsTR := by
  funext A p; simp [itemErrors, itemErrorsTR, itemErrorsTR.go_eq]

/-! ## Labels -/

/-- A label definition: where, in which section, its rank among the program's labels, and the
alignment (as a power of two) established just before it: the largest alignment item among the
labels, `.loc`, CFI, comments, `.comm` items, empty zero fill and alignment items immediately
preceding it in its fragment. -/
structure LabelDef where
  pos : Pos
  sec : SectionName
  rank : Nat
  align : Nat

/-- The alignment established after an item, `a` before it (see `LabelDef`): an alignment
item raises it, other items that keep it (`Item.keepsAlign`) leave it, the rest reset it. -/
def alignAfter (a : Nat) (it : Item A) : Nat :=
  match it with
  | .align j _ => max a j
  | _ => if it.keepsAlign then a else 0

/-- The label definitions of fragment `si`, a section named `sec`, from the alignment `a`: name,
position, section and alignment. -/
def fragmentLabels (sec : SectionName) (si : Nat) :
    Nat → List (Item A × Nat) → List (String × Pos × SectionName × Nat)
  | _, [] => []
  | a, (it, ii) :: its =>
    let a' := alignAfter a it
    match it with
    | .kraken (.label l) => (l, Pos.item si ii, sec, a') :: fragmentLabels sec si a' its
    | _ => fragmentLabels sec si a' its

/-- `fragmentLabels` with the labels so far in an accumulator, so that the compiled code is a
loop. -/
def fragmentLabelsTR (sec : SectionName) (si : Nat) (a : Nat) (xs : List (Item A × Nat)) :
    List (String × Pos × SectionName × Nat) :=
  go a xs #[]
where
  go : Nat → List (Item A × Nat) → Array (String × Pos × SectionName × Nat) →
      List (String × Pos × SectionName × Nat)
    | _, [], acc => acc.toList
    | a, (it, ii) :: its, acc =>
      let a' := alignAfter a it
      match it with
      | .kraken (.label l) => go a' its (acc.push (l, Pos.item si ii, sec, a'))
      | _ => go a' its acc

theorem fragmentLabelsTR.go_eq (sec : SectionName) (si : Nat) (a : Nat)
    (xs : List (Item A × Nat)) (acc : Array (String × Pos × SectionName × Nat)) :
    fragmentLabelsTR.go sec si a xs acc = acc.toList ++ fragmentLabels sec si a xs := by
  induction xs generalizing a acc with
  | nil => simp [go, fragmentLabels]
  | cons x xs ih =>
    obtain ⟨it, ii⟩ := x
    cases it with
    | kraken d => cases d <;> simp [go, fragmentLabels, ih]
    | _ => simp [go, fragmentLabels, ih]

@[csimp] theorem fragmentLabels_eq_fragmentLabelsTR :
    @fragmentLabels = @fragmentLabelsTR := by
  funext A sec si a xs; simp [fragmentLabelsTR, fragmentLabelsTR.go_eq]

/-- Every label definition of the program, in program order, with its rank. -/
def labelRecords (p : Program A) : List (String × LabelDef) :=
  ((p.sections.zipIdx.flatMap fun (s, si) => fragmentLabels s.name si 0 s.items.zipIdx).zipIdx).map
    fun ((l, pos, sec, align), rank) => (l, { pos, sec, rank, align })

/-- The errors of a label definition `l` at `pos` other than a duplicate. -/
def labelNameErrors (secNames : List String) (pos : Pos) (l : String) : List CheckError :=
  (if !validName l then [⟨pos, .invalidLabelName l⟩] else []) ++
  (if reservedNames.contains l then [⟨pos, .reservedName l⟩] else []) ++
  (if secNames.contains l then [⟨pos, .labelIsSectionName l⟩] else [])

/-- One label of the label pass; the state maps each label seen to its first definition. -/
def labelStep (secNames : List String) (defs : Std.HashMap String LabelDef) :
    String × LabelDef → Std.HashMap String LabelDef × List CheckError
  | (l, d) =>
    if defs.contains l then (defs, labelNameErrors secNames d.pos l ++ [⟨d.pos, .duplicateLabel l⟩])
    else (defs.insert l d, labelNameErrors secNames d.pos l)

/-- The defined labels (first definitions) and label errors. -/
def labelDefs (p : Program A) : Std.HashMap String LabelDef × List CheckError :=
  scan (labelStep p.sectionNames) {} (labelRecords p)

/-! ## Symbols -/

/-- The errors of a symbol's definition, with the program's labels `defs`. -/
def definitionErrors (defs : Std.HashMap String LabelDef) (pos : Pos) (s : Symbol) :
    List CheckError :=
  let n := s.name
  match s.definition with
  | none => if s.binding == .local then [⟨pos, .localUndefined n⟩] else []
  | some (.common size align) =>
    (if defs.contains n then [⟨pos, .commonHasLabel n⟩] else []) ++
    (if s.binding == .weak then [⟨pos, .weakCommon n⟩] else []) ++
    (if s.type != .object then [⟨pos, .commonNotObject n⟩] else []) ++
    (if !decide (CommonSizeOk s.binding size) then [⟨pos, .sizeTooLarge n⟩] else []) ++
    (if !decide (CommonAlignOk align) then [⟨pos, .badCommonAlign n align⟩] else [])
  | some (.atLabel size k) =>
    match defs[n]? with
    | none => [⟨pos, .missingLabel n⟩]
    | some d =>
      (if !decide (s.type.AllowedIn d.sec) then [⟨pos, .typeSectionMismatch n⟩] else []) ++
      (if k > maxLog2Align then [⟨pos, .alignTooLarge k⟩]
        else if d.align < k then [⟨pos, .symbolMisaligned n⟩] else []) ++
      match size with
      | .bytes b => if !decide (SizeFits b) then [⟨pos, .sizeTooLarge n⟩] else []
      | .untilLabel e =>
        match defs[e]? with
        | some de => if de.sec != d.sec || de.rank < d.rank then [⟨pos, .badSizeLabel n e⟩] else []
        | none => [⟨pos, .badSizeLabel n e⟩]

/-- One symbol of the symbol pass; the state maps each name seen to its first symbol. -/
def symbolStep (secNames : List String) (defs : Std.HashMap String LabelDef)
    (syms : Std.HashMap String Symbol) : Symbol × Nat → Std.HashMap String Symbol × List CheckError
  | (s, i) =>
    let pos := Pos.symbol i
    let n := s.name
    let dup := syms.contains n
    (if dup then syms else syms.insert n s,
      (if !validName n then [⟨pos, .invalidSymbolName n⟩] else []) ++
      (if reservedNames.contains n then [⟨pos, .reservedName n⟩] else []) ++
      (if isLocalLabel n then [⟨pos, .localLabelSymbol n⟩] else []) ++
      (if secNames.contains n then [⟨pos, .symbolIsSectionName n⟩] else []) ++
      (if dup then [⟨pos, .duplicateSymbol n⟩] else []) ++
      (if s.binding == .local && s.visibility != .default then [⟨pos, .localVisibility n⟩]
        else []) ++
      definitionErrors defs pos s)

/-- One item of the `.comm` scan: each `.comm` item names a common symbol, which has at most one;
the state is the set of symbols placed so far. -/
def commStep (syms : Std.HashMap String Symbol) (placed : Std.HashSet String) :
    Pos × SectionName × Item A → Std.HashSet String × List CheckError
  | (pos, _, .comm l) =>
    (if placed.contains l then placed else placed.insert l,
      (if !(syms[l]?.any (·.isCommon)) then [⟨pos, .commNotCommon l⟩] else []) ++
      (if placed.contains l then [⟨pos, .duplicateComm l⟩] else []))
  | _ => (placed, [])

/-- Symbol and label errors. -/
def symbolErrors (p : Program A) (defs : Std.HashMap String LabelDef) : List CheckError :=
  let r := scan (symbolStep p.symbolSectionNames defs) {} p.symbols.zipIdx
  let syms := r.1
  r.2 ++
  -- Labels that are not local must be symbols defined at them.
  (items p).filterMap (fun
    | (pos, _, .kraken (.label l)) =>
      if !isLocalLabel l && (defs[l]?.map (·.pos)) == some pos && !(syms[l]?.any Symbol.isAtLabel) then
        some ⟨pos, .labelNotSymbol l⟩
      else none
    | _ => none) ++
  (scan (commStep syms) {} (items p)).2

/-! ## References -/

/-- Why an instruction may not refer to the name `l`, if it may not (`InstrNameOk`): the
printer does not quote names, or the name ends in `\`. When the printer quotes names
(`Arch.quotesInstrNames`), GNU `as` 2.41 and 2.46, x86-64, read every other valid name quoted in
every operand position: `"$1"(%rip)`, `$"a b"`, `call "%rax"`, `je "9"`, `"x"@PLT`,
`"é"@GOTPCREL(%rip)`, `%fs:"a\\b"@tpoff`. Names are checked to be valid separately. -/
def instrNameError (A : Arch) (l : String) : Option ErrorKind :=
  if decide (InstrNameOk A l) then none
  else if A.quotesInstrNames then some (.backslashNameInInstr l)
  else some (.quotedNameInInstr l)

/-- What the reference pass looks names up in: the label table (first definitions), the symbol
table (first symbol of each name) and the section size bounds. -/
structure RefTables where
  defs : Std.HashMap String LabelDef
  declared : Std.HashMap String Symbol
  bounds : Std.HashMap String Nat

namespace RefTables

/-- Errors of names an instruction or data word refers to: undefined, or reserved. -/
def undef (t : RefTables) (pos : Pos) (ls : List String) : List CheckError :=
  ls.flatMap fun l =>
    (if t.defs.contains l || t.declared.contains l then [] else [⟨pos, .undefinedReference l⟩]) ++
    (if reservedNames.contains l then [⟨pos, .reservedName l⟩] else [])

/-- Errors of names under relocation modifiers (`tls` for a TLS one). -/
def modErrs (A : Arch) (t : RefTables) (pos : Pos) (ls : List (String × Bool)) :
    List CheckError :=
  ls.flatMap fun (l, tls) =>
    (match t.declared[l]? with
      | none => [⟨pos, .modifierNotSymbol l⟩]
      | some s => if (s.type == .tlsObject) == tls then [] else [⟨pos, .modifierSymbolType l tls⟩]) ++
    (if decide (ModifierNameOk A l) then [] else [⟨pos, .quotedNameUnderModifier l⟩]) ++
    (if reservedNames.contains l then [⟨pos, .reservedName l⟩] else [])

/-- Errors of names under `@PLT` in section `sec` (`jmp` for a direct `jmp`). `as` 2.41 keeps
`R_X86_64_PLT32` for every form except these: a local symbol (resolved, or `R_X86_64_PC32`
against its section), and a direct `jmp` (not `call`, nor a `(%rip)` operand) to a global,
non-weak symbol of non-default visibility defined in the jump's own section (resolved; in
another section, or weak, the relocation is kept). -/
def pltErrs (t : RefTables) (pos : Pos) (sec : SectionName) (ls : List (String × Bool)) :
    List CheckError :=
  ls.filterMap fun (l, jmp) => match t.declared[l]? with
    | some s =>
      -- `PltTargetOk s jmp (inSec)`, looking the label up only when `inSec` matters
      -- (`pltTargetOk_iff`).
      if decide (PltTargetOk s jmp True) ||
          (decide (PltTargetOk s jmp False) && !(t.defs[l]?.any (·.sec.name == sec.name))) then none
      else some ⟨pos, .pltTarget l⟩
    | none => none  -- `modifierNotSymbol`

/-- A thread-local name: a label in a TLS section or a `tlsObject` symbol. -/
def isTlsName (t : RefTables) (l : String) : Bool :=
  (t.defs[l]?.any (·.sec.isTls)) || (t.declared[l]?.any (·.type == .tlsObject))

/-- Errors of names referred to without a TLS modifier that are thread-local. -/
def plainTls (t : RefTables) (pos : Pos) (ls : List String) : List CheckError :=
  ls.filterMap fun l => if t.isTlsName l then some ⟨pos, .plainTlsReference l⟩ else none

/-- The error of a label difference `a - b` whose labels are not defined in the same section. -/
def sameSection (t : RefTables) (pos : Pos) (a b : String) : List CheckError :=
  match t.defs[a]?, t.defs[b]? with
  | some da, some db => if da.sec == db.sec then [] else [⟨pos, .diffSections a b⟩]
  | _, _ => [⟨pos, .diffSections a b⟩]

/-- The error of a word of `n` bytes whose value `as` computes, bounded by `bound`, if it may
not fit (`WordFits`). -/
def fits (pos : Pos) (n : Nat) (bound : Nat) : List CheckError :=
  if decide (WordFits n bound) then [] else [⟨pos, .wordMayOverflow n⟩]

/-- The reference errors of an instruction `i` at `pos` in section `sec`. -/
def instrErrors (A : Arch) (t : RefTables) (pos : Pos) (sec : SectionName) (i : A.Instr) :
    List CheckError :=
  t.undef pos (A.instrRefs i) ++ t.modErrs A pos (A.instrModRefs i) ++
    t.pltErrs pos sec (A.instrPltRefs i) ++
    (A.instrDiffs i).flatMap (fun (a, b) => t.sameSection pos a b) ++
    -- Plain references, classified per occurrence.
    t.plainTls pos (A.instrPlainRefs i) ++
    (A.instrRefs i).filterMap fun l => (instrNameError A l).map (⟨pos, ·⟩)

/-- The errors of a data word of `n` bytes with value `e` at `pos` in section `sec`. -/
def wordErrors (A : Arch) (t : RefTables) (pos : Pos) (sec : SectionName) (n : Nat)
    (e : A.Const) : List CheckError :=
  match A.wordShape n e with
  | none => [⟨pos, .form .wordShape⟩]
  | some (.constant v) => if intFits n v then [] else [⟨pos, .wordOutOfRange n v⟩]
  | some (.abs l _) => t.undef pos [l] ++ t.plainTls pos [l]
  | some (.pcRel l a) =>
    let u := t.undef pos [l] ++ t.plainTls pos [l]
    -- `as` resolves a PC-relative word to a label of its own section, even a global one.
    if !u.isEmpty then u
    else match t.defs[l]? with
      | some d => if d.sec == sec then fits pos n (t.bounds.getD sec.name 0 + a.natAbs) else []
      | none => []
  | some (.modified _ tls l _) => t.modErrs A pos [(l, tls)]
  | some (.diff a b) =>
    let u := t.undef pos [a, b]
    if !u.isEmpty then u
    else
      let s := t.sameSection pos a b
      -- The difference is bounded by the size of the labels' own section.
      let labelSec := (t.defs[a]?.map (·.sec.name)).getD sec.name
      if !s.isEmpty then s else fits pos n (t.bounds.getD labelSec 0)

/-- The reference errors of an item. -/
def itemErrors (A : Arch) (t : RefTables) : Pos × SectionName × Item A → List CheckError
  | (pos, sec, .kraken (.instr i)) => t.instrErrors A pos sec i
  | (pos, sec, .kraken (.word n e)) => t.wordErrors A pos sec n e
  | _ => []

end RefTables

/-- The symbol table of the reference pass: the first symbol of each name. -/
def declaredSymbols (p : Program A) : Std.HashMap String Symbol :=
  p.symbols.foldl (init := {}) fun m s => if m.contains s.name then m else m.insert s.name s

/-- Errors of instruction and data-word references and shapes. -/
def referenceErrors (p : Program A) (defs : Std.HashMap String LabelDef) : List CheckError :=
  (items p).flatMap
    (RefTables.itemErrors A { defs, declared := declaredSymbols p, bounds := sectionBounds p })

/-- File-name errors. -/
def fileErrors (p : Program A) : List CheckError :=
  p.files.zipIdx.filterMap fun (f, i) =>
    if !decide (FileNameOk f) then some ⟨.file i, .badFileName f⟩ else none

/-! ## Line information -/

/-- One item of the `.loc` scan; the state is the pending `.loc`, if any. -/
def locStep (pending : Option Pos) : Pos × SectionName × Item A → Option Pos × List CheckError
  | (pos, sec, it) =>
    match it with
    | .loc .. => (some pos, match pending with
      | some lp => [⟨lp, .locNotConsumed⟩]
      | none => [])
    | .kraken (.instr _) => (none, match pending with
      | some lp =>
        if !sec.takesLines then [⟨lp, .locConsumedOutsideCode⟩] else []
      | none => [])
    | _ => (pending, [])

/-- `.loc` consumption: `as` attaches a pending `.loc` to the next instruction in program order,
in whatever section; that section must take line information (allocated code). Every `.loc`
must be consumed so: a second `.loc` emits the pending row at its own address (after any
padding or in another section), and a `.loc` after the last instruction is dropped. -/
def locErrors (p : Program A) : List CheckError :=
  let r := scan locStep none (items p)
  r.2 ++ match r.1 with
    | some lp => [⟨lp, .locNotConsumed⟩]
    | none => []

end Check

/-- All structural errors of a program (see the module documentation for the specification, and
`Program.check_eq_nil_iff` in `VerifiedAsm.Program.WellFormed` for its statement as a
proposition). Errors are grouped by kind of check: sections, items, labels, symbols, references,
files, line information. -/
def Program.check {A : Arch} (p : Program A) : List CheckError :=
  let (defs, labelErrs) := Check.labelDefs p
  Check.sectionErrors p ++ Check.itemErrors p ++ labelErrs ++ Check.symbolErrors p defs ++
    Check.referenceErrors p defs ++ Check.fileErrors p ++ Check.locErrors p

/-- The program has no structural errors. -/
def Program.wellFormed {A : Arch} (p : Program A) : Bool := p.check.isEmpty

end VerifiedAsm
