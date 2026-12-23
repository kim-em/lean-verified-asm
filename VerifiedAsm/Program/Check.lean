/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Names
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

**Specification.** A program `p` is structurally well formed when:

* **Sections.** Custom section names are valid names (`Names.validName`) and are not reserved
  (`Check.reservedSection`: the standard names, names `as` or the linker give special types,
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
  any section. A TLS-descriptor call marker (`Item.tlsdescCall`) appears only on architectures
  with one (`Arch.hasTlsdescCall`), and only in code sections (where it may be is the
  architecture's code-model checker's).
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
* **Labels.** Each label is a valid name, not a reserved name (`Check.reservedNames`:
  `_GLOBAL_OFFSET_TABLE_`), is defined at most once in the program, and differs from every
  section name. A label that is not a local label (`.L…`) is the label of a symbol
  defined at it.
* **References.** Every name an instruction or data word refers to is defined in `p` or is a
  symbol of `p`, and is not reserved; a name under a relocation modifier, or named by a
  TLS-descriptor call marker (as under a TLS modifier), is a symbol of `p`
  whose name `as` reads there (`modifierNameOk`), of type `tlsObject` exactly when the modifier is a TLS one (`@tpoff`, `@gottpoff`,
  `@tlsgd`, `@tlsld`, `@dtpoff`); a name under `@PLT` (`Arch.instrPltRefs`) is a global or weak
  symbol, and the target of a direct `jmp` under `@PLT` is not a global (non-weak) symbol of
  non-default visibility defined in the jump's section; a thread-local name (a label in a TLS
  section or a `tlsObject` symbol) appears only under a TLS modifier or in a label difference,
  in each operand where it appears (`Arch.instrPlainRefs`).
* **Symbols.** Names are valid, unique, not reserved, not local labels (`.L…`), and not section
  names. Local
  symbols have default visibility and are defined here. A symbol defined at a label has exactly
  one such label; its type matches its section (`function` in a code section, `tlsObject`
  exactly in TLS sections); its alignment, if any, is at most `2 ^ maxLog2Align` and is
  established by an alignment item before the label, with only labels, `.loc`, CFI, comments,
  `.comm` items and other alignment items in between; a size `bytes n` has `n < 2 ^ 64`, and a size `untilLabel e`
  names a label `e` defined later in the same section. A common symbol has no label, is not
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

/-- The largest alignment accepted, as a power of two (64 KiB). -/
def maxLog2Align : Nat := 16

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
  /-- An item other than zero fill, alignment or a label in a `@nobits` section. -/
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
  /-- A TLS-descriptor call marker (`Item.tlsdescCall`) on an architecture without one
  (`Arch.hasTlsdescCall` is `false`: x86-64). -/
  | tlsdescCallUnsupported
  /-- A TLS-descriptor call marker outside a code section. -/
  | tlsdescCallOutsideCode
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
  /-- A name under a relocation modifier that `as` does not read there (`modifierNameOk`): with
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

/-- Prefixes of names that `as` or the linker treat specially (special types, or sections they
generate), which custom sections may not use. -/
def reservedPrefixes : List String :=
  [".note", ".init", ".fini", ".preinit", ".ctors", ".dtors", ".debug", ".zdebug", ".line",
   ".stab", ".eh_frame", ".gcc_except_table", ".rel", ".gnu", ".symtab", ".strtab",
   ".shstrtab", ".dyn", ".got", ".plt", ".interp", ".hash", ".comment", ".group", ".lbss",
   ".ldata", ".lrodata", ".sbss", ".sdata", ".tm_clone_table", ".jcr", ".data1", ".rodata1",
   ".persistent", ".noinit", ".ctf", ".sframe", ".ltext"]

/-- Symbol names `as` treats specially: a reference to `_GLOBAL_OFFSET_TABLE_` becomes a GOT-relative
relocation (`R_X86_64_GOTPC…`) whatever the expression says. -/
def reservedNames : List String := ["_GLOBAL_OFFSET_TABLE_"]

/-- Names no custom section may take. -/
def reservedSection (n : String) : Bool :=
  SectionName.standardNames.contains n || reservedPrefixes.any (fun (q : String) => n.startsWith q)

/-- The standard families: names `f` or `f.…`, and the flags they must have. -/
def familyFlagsOk (n : String) (f : SectionFlags) : Bool :=
  let inFamily (p : String) := n == p || n.startsWith (p ++ ".")
  let plain := { f with merge := false, strings := false, entsize := 0 }
  if inFamily ".text" then f == SectionName.text.flags
  else if inFamily ".data" then f == SectionName.data.flags
  else if inFamily ".rodata" then plain == SectionName.rodata.flags
  else if inFamily ".bss" then f == SectionName.bss.flags
  else if inFamily ".tdata" then f == SectionName.tdata.flags
  else if inFamily ".tbss" then f == SectionName.tbss.flags
  else true

/-- Flags consistency (see the module documentation). -/
def flagsOk (f : SectionFlags) : Bool :=
  (f.merge == (f.entsize > 0)) && f.entsize < 2 ^ 31 && (!f.strings || f.merge) &&
    (!f.nobits || (!f.exec && !f.merge)) && !(f.merge && f.exec)

/-- A label definition: where, in which section, its rank in program order, and the alignment
(as a power of two) established just before it: the largest alignment item among the labels,
`.loc`, CFI, empty zero fill and alignment items immediately preceding it in its fragment. -/
structure LabelDef where
  pos : Pos
  sec : SectionName
  rank : Nat
  align : Nat

variable {A : Arch}

/-- Every item of the program with its position and section. -/
def items (p : Program A) : List (Pos × SectionName × Item A) :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.map fun (it, ii) => (Pos.item si ii, s.name, it)

/-- Section-level errors. -/
def sectionErrors (p : Program A) : List CheckError := Id.run do
  let mut errs := #[]
  let mut seen : Std.HashMap String SectionFlags := {}
  for (s, si) in p.sections.zipIdx do
    let .custom n f := s.name | continue
    let pos := Pos.section si
    if !validName n then errs := errs.push ⟨pos, .invalidSectionName n⟩
    if reservedSection n then errs := errs.push ⟨pos, .reservedSectionName n⟩
    if !familyFlagsOk n f then errs := errs.push ⟨pos, .sectionFamilyFlags n⟩
    if !flagsOk f then errs := errs.push ⟨pos, .invalidSectionFlags n⟩
    match seen[n]? with
    | some f' => if f' != f then errs := errs.push ⟨pos, .inconsistentSectionFlags n⟩
    | none => seen := seen.insert n f
  return errs.toList

/-- Whether the contents of a mergeable section fragment are whole entries (see the
specification). Alignment padding (zero bytes, as merge sections are not code) is counted; only
the length of the trailing run of zero bytes is tracked, so large `.zero` runs cost nothing. -/
def mergeErrors (s : SectionName) (items : List (Item A)) : Bool := Id.run do
  let e := s.flags.entsize
  if e == 0 then return true
  let mut off := 0
  let mut ok := true
  -- The number of zero bytes at the end of the contents so far.
  let mut zeros := 0
  for it in items do
    match it with
    | .kraken (.byteArray b) =>
      off := off + b.size
      let tz := (b.toList.reverse.takeWhile (· == 0)).length
      zeros := if tz == b.size then zeros + tz else tz
    | .zero n => off := off + n; zeros := zeros + n
    | .kraken (.label _) => if off % e != 0 then ok := false
    | .align k _ =>
      -- Too large an alignment is an error anyway (`alignTooLarge`); don't compute `2 ^ k`.
      if k > maxLog2Align then return false
      if e % 2 ^ k != 0 then ok := false
      let pad := (2 ^ k - off % 2 ^ k) % 2 ^ k
      off := off + pad; zeros := zeros + pad
    | .comment _ | .comm _ => pure ()
    | _ => ok := false
  if off % e != 0 then ok := false
  if s.flags.strings && off > 0 && zeros < e then ok := false
  return ok

/-- An upper bound on the size of each section (by name, over all its fragments): instructions
count `Arch.maxInstrSize`, alignments `2 ^ k - 1`, data their exact size. -/
def sectionBounds (p : Program A) : Std.HashMap String Nat :=
  p.sections.foldl (init := {}) fun m s =>
    let n := s.items.foldl (init := 0) fun acc it => acc + match it with
      | .kraken (.instr _) => A.maxInstrSize
      | .kraken (.byteArray b) => b.size
      | .kraken (.word w _) => w
      | .kraken (.label _) => 0
      | .zero n => n
      | .align k _ => if k ≤ maxLog2Align then 2 ^ k - 1 else 0  -- else `alignTooLarge`
      | .loc .. | .cfi _ | .comment _ | .comm _ | .tlsdescCall _ => 0
    m.insert s.name.name (m.getD s.name.name 0 + n)

/-- Errors of individual items, other than words and references. -/
def itemErrors (p : Program A) : List CheckError := Id.run do
  let mut errs := #[]
  for (s, si) in p.sections.zipIdx do
    let code := s.name.isCode
    let nobits := s.name.isNobits
    if s.name.flags.merge && !mergeErrors s.name s.items then
      errs := errs.push ⟨.section si, .mergeContents s.name.name⟩
    -- The open `.cfi_startproc`, if any, the depth of remembered CFI states, and the CFA
    -- offset the assembler tracks (`Cfi.State`).
    let mut open_ : Option Nat := none
    let mut depth := 0
    let mut cfa : Cfi.State := { cfa := A.cfiInitialCfaOffset }
    for (it, ii) in s.items.zipIdx do
      let pos := Pos.item si ii
      if nobits then
        match it with
        | .zero _ | .align .. | .kraken (.label _) | .comment _ | .comm _ => pure ()
        | _ => errs := errs.push ⟨pos, .itemInNobits⟩
      match it with
      | .kraken (.instr i) =>
        if !code then errs := errs.push ⟨pos, .instrOutsideCode⟩
        for issue in A.instrIssues i do errs := errs.push ⟨pos, .form issue⟩
      | .align k _ => if k > maxLog2Align then errs := errs.push ⟨pos, .alignTooLarge k⟩
      | .zero n => if n ≥ 2 ^ 63 then errs := errs.push ⟨pos, .zeroTooLarge n⟩
      | .loc f l c =>
        if !code || !s.name.flags.alloc then errs := errs.push ⟨pos, .locOutsideCode⟩
        if f == 0 || f > p.files.length then errs := errs.push ⟨pos, .badLocFile f⟩
        if l == 0 || l ≥ 2 ^ 31 || c ≥ 2 ^ 32 then errs := errs.push ⟨pos, .badLocLine⟩
      | .cfi c =>
        if !code then errs := errs.push ⟨pos, .cfiOutsideCode⟩
        let (offs, negAligned) : List Int × List Int := match c with
          | .defCfa _ o => ([o], [o])
          | .defCfaOffset o => ([o], [o])
          | .offset _ o | .relOffset _ o => ([o], [])
          | .adjustCfaOffset d => ([d], [])
          | _ => ([], [])
        for r in c.regs do
          if r ≥ 2 ^ 16 then errs := errs.push ⟨pos, .badCfiRegister r⟩
          if A.cfiRaStateReg == some r then errs := errs.push ⟨pos, .cfiRaStateRegister r⟩
        if c == .negateRaState && A.cfiRaStateReg.isNone then
          errs := errs.push ⟨pos, .cfiNegateRaState⟩
        for o in offs do
          if o < -2 ^ 31 || o ≥ 2 ^ 31 then errs := errs.push ⟨pos, .badCfiOffset o⟩
        -- `as` encodes negative CFA offsets factored by the data alignment, rounding.
        for o in negAligned do
          if o < 0 && o % (A.cfiOffsetAlign : Int) != 0 then
            errs := errs.push ⟨pos, .badCfiOffset o⟩
        -- A relative directive: the absolute one the assembler writes for it must pass the
        -- checks of its kind too.
        if open_.isSome && c.isRelative then
          match Cfi.resolve cfa.cfa c with
          | .defCfaOffset o =>
            if o < -2 ^ 31 || o ≥ 2 ^ 31 || (o < 0 && o % (A.cfiOffsetAlign : Int) != 0) then
              errs := errs.push ⟨pos, .badCfiOffset o⟩
          | .offset _ o =>
            if o < -2 ^ 31 || o ≥ 2 ^ 31 || o % (A.cfiOffsetAlign : Int) != 0 then
              errs := errs.push ⟨pos, .badCfiOffset o⟩
          | _ => pure ()
        match c, open_ with
        | .startproc, none =>
          open_ := some ii; depth := 0; cfa := { cfa := A.cfiInitialCfaOffset }
        | .startproc, some _ => errs := errs.push ⟨pos, .cfiUnbalanced⟩
        | .endproc, some _ => open_ := none
        | _, none => errs := errs.push ⟨pos, .cfiUnbalanced⟩
        | .rememberState, some _ => depth := depth + 1
        | .restoreState, some _ =>
          if depth == 0 then errs := errs.push ⟨pos, .cfiRestoreWithoutRemember⟩
          else depth := depth - 1
        | .offset _ o, some _ =>
          if o % (A.cfiOffsetAlign : Int) != 0 then errs := errs.push ⟨pos, .badCfiOffset o⟩
        | _, some _ => pure ()
        if open_.isSome then cfa := Cfi.step cfa c
      | .comment t => if !commentOk t then errs := errs.push ⟨pos, .badComment t⟩
      | .tlsdescCall _ =>
        if !A.hasTlsdescCall then errs := errs.push ⟨pos, .tlsdescCallUnsupported⟩
        else if !code then errs := errs.push ⟨pos, .tlsdescCallOutsideCode⟩
      | _ => pure ()
    if let some ii := open_ then errs := errs.push ⟨.item si ii, .cfiUnbalanced⟩
  return errs.toList

/-- The state of the label scan: the labels defined so far (first definitions), the errors,
the alignment established so far in the current fragment, and that fragment. -/
structure LabelScan where
  defs : Std.HashMap String LabelDef := {}
  errs : Array CheckError := #[]
  align : Nat := 0
  frag : Option Nat := none

/-- The errors of a label definition `l` at `pos` other than a duplicate. -/
def labelNameErrors (secNames : List String) (pos : Pos) (l : String)
    (errs : Array CheckError) : Array CheckError :=
  let errs := if !validName l then errs.push ⟨pos, .invalidLabelName l⟩ else errs
  let errs := if reservedNames.contains l then errs.push ⟨pos, .reservedName l⟩ else errs
  if secNames.contains l then errs.push ⟨pos, .labelIsSectionName l⟩ else errs

/-- One item of the label scan. -/
def labelStep (secNames : List String) (st : LabelScan) :
    (Pos × SectionName × Item A) × Nat → LabelScan
  | ((pos, sec, it), rank) =>
    let fragHere := match pos with | .item si _ => some si | _ => none
    let align := if fragHere != st.frag then 0 else st.align
    let align := match it with
      | .align j _ => max align j
      | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ | .zero 0 => align
      | _ => 0
    match it with
    | .kraken (.label l) =>
      let errs := labelNameErrors secNames pos l st.errs
      if st.defs.contains l then
        { defs := st.defs, errs := errs.push ⟨pos, .duplicateLabel l⟩, align, frag := fragHere }
      else
        { defs := st.defs.insert l { pos, sec, rank, align }, errs, align, frag := fragHere }
    | _ => { st with align, frag := fragHere }

/-- The defined labels (first definitions) and label errors. -/
def labelDefs (p : Program A) : Std.HashMap String LabelDef × List CheckError :=
  let secNames := p.sections.map (·.name.name) ++ SectionName.standardNames
  let st := (items p).zipIdx.foldl (labelStep secNames) {}
  (st.defs, st.errs.toList)

/-- The label an item of the scan defines. -/
def itemLabel : (Pos × SectionName × Item A) × Nat → Option String
  | ((_, _, .kraken (.label l)), _) => some l
  | _ => none

theorem size_labelNameErrors (secNames : List String) (pos : Pos) (l : String)
    (errs : Array CheckError) : errs.size ≤ (labelNameErrors secNames pos l errs).size := by
  unfold labelNameErrors
  split <;> split <;> split <;> simp <;> omega

theorem size_labelStep (secNames : List String) (st : LabelScan)
    (x : (Pos × SectionName × Item A) × Nat) :
    st.errs.size ≤ (labelStep secNames st x).errs.size := by
  obtain ⟨⟨pos, sec, it⟩, rank⟩ := x
  cases it with
  | kraken d =>
    cases d with
    | label l =>
      have := size_labelNameErrors secNames pos l st.errs
      simp only [labelStep]
      split <;> simp <;> omega
    | _ => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem size_labelScan (secNames : List String) :
    ∀ (xs : List ((Pos × SectionName × Item A) × Nat)) (st : LabelScan),
      st.errs.size ≤ (xs.foldl (labelStep secNames) st).errs.size
  | [], _ => Nat.le_refl _
  | x :: xs, st => Nat.le_trans (size_labelStep secNames st x) (size_labelScan secNames xs _)

/-- **A scan with no errors saw no label twice**: its labels are distinct, and none is in the
map it started from. -/
theorem labelScan_nodup (secNames : List String) :
    ∀ (xs : List ((Pos × SectionName × Item A) × Nat)) (st : LabelScan),
      (xs.foldl (labelStep secNames) st).errs.size = 0 →
      (xs.filterMap itemLabel).Nodup ∧ ∀ y ∈ xs.filterMap itemLabel, st.defs.contains y = false
  | [], _, _ => by simp
  | x :: xs, st, h => by
    obtain ⟨⟨pos, sec, it⟩, rank⟩ := x
    simp only [List.foldl_cons] at h
    have h0 := size_labelScan secNames xs (labelStep secNames st ((pos, sec, it), rank))
    obtain ⟨ih1, ih2⟩ := labelScan_nodup secNames xs _ h
    cases it with
    | kraken d =>
      cases d with
      | label lb =>
        simp only [labelStep] at h h0 ih2
        by_cases hc : st.defs.contains lb
        · simp only [hc, ↓reduceIte, Array.size_push] at h h0; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ih2
          have hrest : ∀ y ∈ xs.filterMap itemLabel, y ≠ lb ∧ st.defs.contains y = false := by
            intro y hy
            have := ih2 y hy
            rw [Std.HashMap.contains_insert] at this
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
            exact ⟨fun e => this.1 e.symm, this.2⟩
          refine ⟨?_, ?_⟩
          · simp only [List.filterMap_cons, itemLabel]
            exact List.nodup_cons.mpr ⟨fun hm => (hrest lb hm).1 rfl, ih1⟩
          · simp only [List.filterMap_cons, itemLabel, List.mem_cons]
            rintro y (rfl | hy)
            · simpa using hc
            · exact (hrest y hy).2
      | _ => exact ⟨ih1, ih2⟩
    | _ => exact ⟨ih1, ih2⟩

/-- **A program with no label errors defines each label once**, in item order. -/
theorem labelDefs_nodup (p : Program A) (h : (labelDefs p).2 = []) :
    ((items p).zipIdx.filterMap itemLabel).Nodup := by
  refine (labelScan_nodup (p.sections.map (·.name.name) ++ SectionName.standardNames) _ {} ?_).1
  simpa [labelDefs] using h

/-- Symbol and label errors. -/
def symbolErrors (p : Program A) (defs : Std.HashMap String LabelDef) : List CheckError := Id.run do
  let mut errs := #[]
  let secNames := p.sections.map (·.name.name) ++ SectionName.standardNames ++
    [".note.GNU-stack", ".note.gnu.property"]
  let mut syms : Std.HashMap String Symbol := {}
  for (s, i) in p.symbols.zipIdx do
    let pos := Pos.symbol i
    let n := s.name
    if !validName n then errs := errs.push ⟨pos, .invalidSymbolName n⟩
    if reservedNames.contains n then errs := errs.push ⟨pos, .reservedName n⟩
    if isLocalLabel n then errs := errs.push ⟨pos, .localLabelSymbol n⟩
    if secNames.contains n then errs := errs.push ⟨pos, .symbolIsSectionName n⟩
    if syms.contains n then errs := errs.push ⟨pos, .duplicateSymbol n⟩
    else syms := syms.insert n s
    if s.binding == .local && s.visibility != .default then
      errs := errs.push ⟨pos, .localVisibility n⟩
    match s.definition with
    | none => if s.binding == .local then errs := errs.push ⟨pos, .localUndefined n⟩
    | some (.common size align) =>
      if defs.contains n then errs := errs.push ⟨pos, .commonHasLabel n⟩
      if s.binding == .weak then errs := errs.push ⟨pos, .weakCommon n⟩
      if s.type != .object then errs := errs.push ⟨pos, .commonNotObject n⟩
      -- A local common symbol is allocated in `.bss` (`.local` + `.comm`), whose size `as` reads as
      -- signed; a global one is only a size in the symbol table.
      let limit := if s.binding == .local then 2 ^ 63 else 2 ^ 64
      if size ≥ limit then errs := errs.push ⟨pos, .sizeTooLarge n⟩
      if align == 0 || align &&& (align - 1) != 0 || align > 2 ^ maxLog2Align then
        errs := errs.push ⟨pos, .badCommonAlign n align⟩
    | some (.atLabel size k) =>
      match defs[n]? with
      | none => errs := errs.push ⟨pos, .missingLabel n⟩
      | some d =>
        let typeOk := match s.type with
          | .function => d.sec.isCode && !d.sec.isTls
          | .tlsObject => d.sec.isTls
          | .object | .notype => !d.sec.isTls
        if !typeOk then errs := errs.push ⟨pos, .typeSectionMismatch n⟩
        if k > maxLog2Align then errs := errs.push ⟨pos, .alignTooLarge k⟩
        else if d.align < k then errs := errs.push ⟨pos, .symbolMisaligned n⟩
        match size with
        | .bytes b => if b ≥ 2 ^ 64 then errs := errs.push ⟨pos, .sizeTooLarge n⟩
        | .untilLabel e =>
          match defs[e]? with
          | some de =>
            if de.sec != d.sec || de.rank < d.rank then errs := errs.push ⟨pos, .badSizeLabel n e⟩
          | none => errs := errs.push ⟨pos, .badSizeLabel n e⟩
  -- Labels that are not local must be symbols defined at them.
  for (pos, _, it) in items p do
    if let .kraken (.label l) := it then
      if !isLocalLabel l && (defs[l]?.map (·.pos)) == some pos then
        match syms[l]? with
        | some { definition := some (.atLabel ..), .. } => pure ()
        | _ => errs := errs.push ⟨pos, .labelNotSymbol l⟩
  -- `.comm` items: each names a common symbol, which has at most one.
  let mut placed : Std.HashSet String := {}
  for (pos, _, it) in items p do
    if let .comm l := it then
      if !(syms[l]?.any (·.isCommon)) then errs := errs.push ⟨pos, .commNotCommon l⟩
      if placed.contains l then errs := errs.push ⟨pos, .duplicateComm l⟩
      else placed := placed.insert l
  return errs.toList

/-- Why an instruction may not refer to the name `l`, if it may not. It may refer to a plain
name; when the printer quotes names (`Arch.quotesInstrNames`), also to any name not ending in
`\` (GNU `as` 2.41 and 2.46, x86-64, read every other valid name quoted in every operand
position: `"$1"(%rip)`, `$"a b"`, `call "%rax"`, `je "9"`, `"x"@PLT`, `"é"@GOTPCREL(%rip)`,
`%fs:"a\\b"@tpoff`). Names are checked to be valid separately. -/
def instrNameError (A : Arch) (l : String) : Option ErrorKind :=
  if isPlain l then none
  else if !A.quotesInstrNames then some (.quotedNameInInstr l)
  else if l.endsWith "\\" then some (.backslashNameInInstr l)
  else none

/-- Whether `as` reads the name `l` under a relocation modifier (`l@GOTPCREL`, `.long l@tpoff`):
a plain name, or one plain but for a leading `$` (`"$foo"@GOTPCREL`); when the printer quotes
names (`Arch.quotesInstrNames`), any name without `,` or `;` (GNU `as` 2.41 and 2.46, x86-64,
in instructions and data words; it reports junk after the quoted name for those two). -/
def modifierNameOk (A : Arch) (l : String) : Bool :=
  isPlain l || isDollarPlain l ||
    (A.quotesInstrNames && !l.toList.any (fun c => c == ',' || c == ';'))

/-- Errors of instruction and data-word references and shapes. -/
def referenceErrors (p : Program A) (defs : Std.HashMap String LabelDef) : List CheckError :=
  let declared : Std.HashMap String Symbol := p.symbols.foldl (init := {}) fun m s =>
    if m.contains s.name then m else m.insert s.name s
  let bounds := sectionBounds p
  let known (l : String) := defs.contains l || declared.contains l
  let undef (pos : Pos) (ls : List String) : List CheckError :=
    ls.flatMap fun l =>
      (if known l then [] else [⟨pos, .undefinedReference l⟩]) ++
      (if reservedNames.contains l then [⟨pos, .reservedName l⟩] else [])
  let modErrs (pos : Pos) (ls : List (String × Bool)) : List CheckError :=
    ls.flatMap fun (l, tls) =>
      (match declared[l]? with
        | none => [⟨pos, .modifierNotSymbol l⟩]
        | some s => if (s.type == .tlsObject) == tls then [] else [⟨pos, .modifierSymbolType l tls⟩]) ++
      (if modifierNameOk A l then [] else [⟨pos, .quotedNameUnderModifier l⟩]) ++
      (if reservedNames.contains l then [⟨pos, .reservedName l⟩] else [])
  -- `as` 2.41 keeps `R_X86_64_PLT32` for every form except these: a local symbol (resolved,
  -- or `R_X86_64_PC32` against its section), and a direct `jmp` (not `call`, nor a `(%rip)`
  -- operand) to a global, non-weak symbol of non-default visibility defined in the jump's own
  -- section (resolved; in another section, or weak, the relocation is kept).
  let pltErrs (pos : Pos) (sec : SectionName) (ls : List (String × Bool)) : List CheckError :=
    ls.filterMap fun (l, jmp) => match declared[l]? with
      | some s =>
        let resolved := jmp && s.binding == .global && s.visibility != .default &&
          (match s.definition with | some (.atLabel ..) => true | _ => false) &&
          defs[l]?.any (·.sec.name == sec.name)
        if s.binding == .local || resolved then some ⟨pos, .pltTarget l⟩ else none
      | none => none  -- `modifierNotSymbol`
  let isTlsName (l : String) : Bool :=
    (defs[l]?.any (·.sec.isTls)) || (declared[l]?.any (·.type == .tlsObject))
  let plainTls (pos : Pos) (ls : List String) : List CheckError :=
    ls.filterMap fun l => if isTlsName l then some ⟨pos, .plainTlsReference l⟩ else none
  let sameSection (pos : Pos) (a b : String) : List CheckError :=
    match defs[a]?, defs[b]? with
    | some da, some db => if da.sec == db.sec then [] else [⟨pos, .diffSections a b⟩]
    | _, _ => [⟨pos, .diffSections a b⟩]
  -- A word of `n` bytes whose value `as` computes: it fits if `bound` does (signed, to be safe).
  let fits (pos : Pos) (n : Nat) (bound : Nat) : List CheckError :=
    if n ≥ 8 || bound < 2 ^ (8 * n - 1) then [] else [⟨pos, .wordMayOverflow n⟩]
  (items p).flatMap fun (pos, sec, it) =>
    let bound := bounds.getD sec.name 0
    match it with
    | .kraken (.instr i) =>
      undef pos (A.instrRefs i) ++ modErrs pos (A.instrModRefs i) ++
        pltErrs pos sec (A.instrPltRefs i) ++
        (A.instrDiffs i).flatMap (fun (a, b) => sameSection pos a b) ++
        -- Plain references, classified per occurrence.
        plainTls pos (A.instrPlainRefs i) ++
        (A.instrRefs i).filterMap fun l => (instrNameError A l).map (⟨pos, ·⟩)
    | .kraken (.word n e) =>
      match A.wordShape n e with
      | none => [⟨pos, .form .wordShape⟩]
      | some (.constant v) => if intFits n v then [] else [⟨pos, .wordOutOfRange n v⟩]
      | some (.abs l _) => undef pos [l] ++ plainTls pos [l]
      | some (.pcRel l a) =>
        let u := undef pos [l] ++ plainTls pos [l]
        -- `as` resolves a PC-relative word to a label of its own section, even a global one.
        if !u.isEmpty then u
        else match defs[l]? with
          | some d => if d.sec == sec then fits pos n (bound + a.natAbs) else []
          | none => []
      | some (.modified _ tls l _) => modErrs pos [(l, tls)]
      | some (.diff a b) =>
        let u := undef pos [a, b]
        if !u.isEmpty then u
        else
          let s := sameSection pos a b
          -- The difference is bounded by the size of the labels' own section.
          let labelSec := (defs[a]?.map (·.sec.name)).getD sec.name
          if !s.isEmpty then s else fits pos n (bounds.getD labelSec 0)
    -- The marker's symbol, as under a TLS modifier (`R_AARCH64_TLSDESC_CALL` is against it).
    | .tlsdescCall l => modErrs pos [(l, true)]
    | _ => []

/-- File-name errors. -/
def fileErrors (p : Program A) : List CheckError :=
  p.files.zipIdx.filterMap fun (f, i) =>
    -- `as` splits a name at its last `/`; an empty basename ends the DWARF file table.
    if f.isEmpty || f.endsWith "/" || f.toList.contains '\x00' then some ⟨.file i, .badFileName f⟩
    else none

/-- `.loc` consumption: `as` attaches a pending `.loc` to the next instruction in program order,
in whatever section; that section must take line information (allocated code). Every `.loc`
must be consumed so: a second `.loc` emits the pending row at its own address (after any
padding or in another section), and a `.loc` after the last instruction is dropped. -/
def locErrors (p : Program A) : List CheckError := Id.run do
  let mut errs := #[]
  let mut pending : Option Pos := none
  for (pos, sec, it) in items p do
    match it with
    | .loc .. =>
      if let some lp := pending then errs := errs.push ⟨lp, .locNotConsumed⟩
      pending := some pos
    | .kraken (.instr _) =>
      if let some lp := pending then
        if !sec.isCode || !sec.flags.alloc then errs := errs.push ⟨lp, .locConsumedOutsideCode⟩
      pending := none
    | _ => pure ()
  if let some lp := pending then errs := errs.push ⟨lp, .locNotConsumed⟩
  return errs.toList

end Check

/-- All structural errors of a program (see the module documentation for the specification).
Errors are grouped by kind of check: sections, items, labels, symbols, references, files. -/
def Program.check {A : Arch} (p : Program A) : List CheckError :=
  let (defs, labelErrs) := Check.labelDefs p
  Check.sectionErrors p ++ Check.itemErrors p ++ labelErrs ++ Check.symbolErrors p defs ++
    Check.referenceErrors p defs ++ Check.fileErrors p ++ Check.locErrors p

/-- The program has no structural errors. -/
def Program.wellFormed {A : Arch} (p : Program A) : Bool := p.check.isEmpty

/-- Two members of a list on which `R` holds pairwise, related neither way, are equal. -/
theorem eq_of_pairwise_of_not {α : Type _} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → ¬ R a b → ¬ R b a → a = b
  | [], _, _, _, ha, _, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hab, hba => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (h.1 b hb') hab
    · exact absurd (h.1 a ha') hba
    · exact eq_of_pairwise_of_not h.2 ha' hb' hab hba

/-- **A well-formed program defines each label once**: two label items of the same label are
the same item. The checker refuses a second definition (`duplicateLabel`, `labelDefs_nodup`). -/
theorem Program.label_unique {A : Arch} {p : Program A} (h : p.check = []) {si ii si' ii' : Nat}
    {s s' : Section A} {l : String} (hs : p.sections[si]? = some s)
    (hi : s.items[ii]? = some (.kraken (.label l))) (hs' : p.sections[si']? = some s')
    (hi' : s'.items[ii']? = some (.kraken (.label l))) : si' = si ∧ ii' = ii := by
  simp only [Program.check, List.append_eq_nil_iff] at h
  have N := List.pairwise_filterMap.mp (Check.labelDefs_nodup p h.1.1.1.1.2)
  have mem : ∀ {si ii s}, p.sections[si]? = some s → s.items[ii]? = some (.kraken (.label l)) →
      ∃ n, ((Pos.item si ii, s.name, (.kraken (.label l) : Item A)), n) ∈
        (Check.items p).zipIdx := by
    intro si ii s hs hi
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (show (Pos.item si ii, s.name,
        (.kraken (.label l) : Item A)) ∈ Check.items p by
      simp only [Check.items, List.mem_flatMap, List.mem_map]
      exact ⟨(s, si), List.mem_zipIdx_iff_getElem?.mpr hs, (.kraken (.label l), ii),
        List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩)
    exact ⟨n, List.mem_zipIdx_iff_getElem?.mpr hn⟩
  obtain ⟨n, hn⟩ := mem hs hi
  obtain ⟨n', hn'⟩ := mem hs' hi'
  have := eq_of_pairwise_of_not N hn hn'
    (fun hR => hR l rfl l rfl rfl) (fun hR => hR l rfl l rfl rfl)
  simp only [Prod.mk.injEq, Pos.item.injEq] at this
  exact ⟨this.1.1.1.symm, this.1.1.2.symm⟩

end VerifiedAsm
