/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.Names
public import Std.Data.HashMap.Basic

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
  exactly when `entsize > 0`, `strings` only with `merge`, `nobits` neither with `exec` nor
  `merge`).
* **Mergeable sections.** They contain only bytes, zero fill, labels and alignments dividing
  the entry size; each fragment's contents are a whole number of entries; labels are at entry
  boundaries; in string sections (`strings`), a non-empty fragment ends with a zero entry.
* **Items.** `@nobits` sections contain only zero fill, alignment and labels. Instructions, `.loc`
  and CFI appear only in code (`exec`) sections, and `.loc` only in allocated ones. `.loc` names
  a file of `p.files` (numbered from 1), with line and column below `2 ^ 32`. Alignments are at
  most `2 ^ maxLog2Align`. Within each section fragment, `.cfi_startproc`/`.cfi_endproc`
  alternate, starting with `startproc` and ending closed; other CFI directives are between them;
  `.cfi_restore_state` follows a matching `.cfi_remember_state` of the same procedure; and
  `.cfi_offset` offsets are multiples of `Arch.cfiOffsetAlign`.
* **Instructions.** The architecture's printer renders them faithfully (`Arch.instrIssues` is
  empty); the names they refer to are plain (`Names.isPlain`), since Kraken's printer does not
  quote.
* **Data words.** Their shape is supported (`Arch.wordShape`): a constant that fits the width,
  `sym + a`, `sym + a - .`, `l₁ - l₂` with both labels defined in the same section, or a
  modified symbol.
* **Labels.** Each label is a valid name, is defined at most once in the program, and differs
  from every section name. A label that is not a local label (`.L…`) is the label of a symbol
  defined at it.
* **References.** Every name an instruction or data word refers to is defined in `p` or is a
  symbol of `p`; a name under a relocation modifier is a plain-named symbol of `p`.
* **Symbols.** Names are valid, unique, not local labels (`.L…`), and not section names. Local
  symbols have default visibility and are defined here. A symbol defined at a label has exactly
  one such label; its type matches its section (`function` in a code section, `tlsObject`
  exactly in TLS sections); its alignment, if any, is at most `2 ^ maxLog2Align` and is
  established by an alignment item before the label, with only labels, `.loc`, CFI and other
  alignment items in between; a size `bytes n` has `n < 2 ^ 64`, and a size `untilLabel e`
  names a label `e` defined later in the same section. A common symbol has no label, is not
  weak, has type `object`, a size below `2 ^ 64`, and an alignment that is a power of two of at
  most `2 ^ maxLog2Align` bytes.
* **Files.** File names contain no NUL.

Integer data items fit their width by construction (`Item.int` takes a proof of `intOk`), since
the item only holds bytes.
-/

@[expose] public section

namespace LeanX86Asm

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
  | badLocLine
  | cfiOutsideCode
  | cfiUnbalanced
  /-- `.cfi_restore_state` without a matching `.cfi_remember_state`. -/
  | cfiRestoreWithoutRemember
  | badCfiOffset (offset : Int)
  | alignTooLarge (log2 : Nat)
  /-- An instruction or data word the architecture's printer cannot render faithfully. -/
  | form (issue : FormIssue)
  | wordOutOfRange (bytes : Nat) (value : Int)
  /-- `a - b` in a data word with `a` and `b` not defined in the same section. -/
  | diffSections (a b : String)
  | invalidLabelName (l : String)
  | duplicateLabel (l : String)
  | labelIsSectionName (l : String)
  /-- A label that is neither local (`.L…`) nor the label of a symbol defined at it. -/
  | labelNotSymbol (l : String)
  | undefinedReference (l : String)
  /-- A name under a relocation modifier that is not a symbol-table entry. -/
  | modifierNotSymbol (l : String)
  /-- An instruction refers to a name needing quotes, which Kraken's printer cannot emit. -/
  | quotedNameInInstr (l : String)
  /-- A name needing quotes under a relocation modifier: `as` misparses some such names
  (those containing `,`, `;` or `"`), so only plain names are accepted. -/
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
  | badFileName (name : String)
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
   ".ldata", ".lrodata", ".sbss", ".sdata", ".tm_clone_table", ".jcr", ".data1", ".rodata1"]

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
  (f.merge == (f.entsize > 0)) && (!f.strings || f.merge) && (!f.nobits || (!f.exec && !f.merge))

/-- A label definition: where, in which section, and its rank in program order. -/
structure LabelDef where
  pos : Pos
  sec : SectionName
  rank : Nat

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

/-- Errors of the contents of a mergeable section fragment (see the specification). -/
def mergeErrors (s : SectionName) (items : List (Item A)) : Bool := Id.run do
  let e := s.flags.entsize
  if e == 0 then return true
  let mut off := 0
  let mut ok := true
  let mut last : List UInt8 := []
  for it in items do
    match it with
    | .kraken (.byteArray b) => off := off + b.size; last := (last ++ b.toList).reverse.take e |>.reverse
    | .zero n => off := off + n; last := (last ++ List.replicate n 0).reverse.take e |>.reverse
    | .kraken (.label _) => if off % e != 0 then ok := false
    | .align k => if e % 2 ^ k != 0 then ok := false
    | _ => ok := false
  if off % e != 0 then ok := false
  if s.flags.strings && off > 0 && (last.length != e || last.any (· != 0)) then ok := false
  return ok

/-- Errors of individual items, other than words and references. -/
def itemErrors (p : Program A) : List CheckError := Id.run do
  let mut errs := #[]
  for (s, si) in p.sections.zipIdx do
    let code := s.name.isCode
    let nobits := s.name.isNobits
    if s.name.flags.merge && !mergeErrors s.name s.items then
      errs := errs.push ⟨.section si, .mergeContents s.name.name⟩
    -- The open `.cfi_startproc`, if any, and the depth of remembered CFI states.
    let mut open_ : Option Nat := none
    let mut depth := 0
    for (it, ii) in s.items.zipIdx do
      let pos := Pos.item si ii
      if nobits then
        match it with
        | .zero _ | .align _ | .kraken (.label _) => pure ()
        | _ => errs := errs.push ⟨pos, .itemInNobits⟩
      match it with
      | .kraken (.instr i) =>
        if !code then errs := errs.push ⟨pos, .instrOutsideCode⟩
        for issue in A.instrIssues i do errs := errs.push ⟨pos, .form issue⟩
      | .align k => if k > maxLog2Align then errs := errs.push ⟨pos, .alignTooLarge k⟩
      | .loc f l c =>
        if !code || !s.name.flags.alloc then errs := errs.push ⟨pos, .locOutsideCode⟩
        if f == 0 || f > p.files.length then errs := errs.push ⟨pos, .badLocFile f⟩
        if l ≥ 2 ^ 32 || c ≥ 2 ^ 32 then errs := errs.push ⟨pos, .badLocLine⟩
      | .cfi c =>
        if !code then errs := errs.push ⟨pos, .cfiOutsideCode⟩
        match c, open_ with
        | .startproc, none => open_ := some ii; depth := 0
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
      | _ => pure ()
    if let some ii := open_ then errs := errs.push ⟨.item si ii, .cfiUnbalanced⟩
  return errs.toList

/-- The defined labels (first definitions) and label errors. -/
def labelDefs (p : Program A) : Std.HashMap String LabelDef × List CheckError := Id.run do
  let mut defs : Std.HashMap String LabelDef := {}
  let mut errs := #[]
  let secNames := p.sections.map (·.name.name) ++ SectionName.standardNames
  for ((pos, sec, it), rank) in (items p).zipIdx do
    if let .kraken (.label l) := it then
      if !validName l then errs := errs.push ⟨pos, .invalidLabelName l⟩
      if secNames.contains l then errs := errs.push ⟨pos, .labelIsSectionName l⟩
      if defs.contains l then errs := errs.push ⟨pos, .duplicateLabel l⟩
      else defs := defs.insert l { pos, sec, rank }
  return (defs, errs.toList)

/-- Whether an alignment of `2 ^ k` is established before item `ii` of `items`: scanning back
over labels, `.loc`, CFI and alignment items, an alignment item of at least `k` is found. -/
def alignedBefore (items : List (Item A)) (ii k : Nat) : Bool :=
  k == 0 || go ((items.take ii).reverse)
where
  go : List (Item A) → Bool
    | [] => false
    | .align j :: rest => j ≥ k || go rest
    | .kraken (.label _) :: rest | .loc .. :: rest | .cfi _ :: rest | .zero 0 :: rest => go rest
    | _ => false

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
      if size ≥ 2 ^ 64 then errs := errs.push ⟨pos, .sizeTooLarge n⟩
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
        else if let .item si ii := d.pos then
          let its := (p.sections[si]?.map (·.items)).getD []
          if !alignedBefore its ii k then errs := errs.push ⟨pos, .symbolMisaligned n⟩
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
  return errs.toList

/-- Errors of instruction and data-word references and shapes. -/
def referenceErrors (p : Program A) (defs : Std.HashMap String LabelDef) : List CheckError :=
  let declared := p.symbols.map (·.name)
  let known (l : String) := defs.contains l || declared.contains l
  let undef (pos : Pos) (ls : List String) : List CheckError :=
    ls.filterMap fun l => if known l then none else some ⟨pos, .undefinedReference l⟩
  let modErrs (pos : Pos) (ls : List String) : List CheckError :=
    ls.flatMap fun l =>
      (if declared.contains l then [] else [⟨pos, .modifierNotSymbol l⟩]) ++
      (if isPlain l then [] else [⟨pos, .quotedNameUnderModifier l⟩])
  (items p).flatMap fun (pos, _, it) =>
    match it with
    | .kraken (.instr i) =>
      undef pos (A.instrRefs i) ++ modErrs pos (A.instrModRefs i) ++
        (A.instrRefs i).filterMap fun l =>
          if isPlain l then none else some ⟨pos, .quotedNameInInstr l⟩
    | .kraken (.word n e) =>
      match A.wordShape n e with
      | none => [⟨pos, .form .wordShape⟩]
      | some (.constant v) => if intFits n v then [] else [⟨pos, .wordOutOfRange n v⟩]
      | some (.abs l _) | some (.pcRel l _) => undef pos [l]
      | some (.modified _ l _) => modErrs pos [l]
      | some (.diff a b) =>
        let u := undef pos [a, b]
        if !u.isEmpty then u
        else match defs[a]?, defs[b]? with
          | some da, some db => if da.sec == db.sec then [] else [⟨pos, .diffSections a b⟩]
          | _, _ => [⟨pos, .diffSections a b⟩]
    | _ => []

/-- File-name errors. -/
def fileErrors (p : Program A) : List CheckError :=
  p.files.zipIdx.filterMap fun (f, i) =>
    if f.toList.contains '\x00' then some ⟨.file i, .badFileName f⟩ else none

end Check

/-- All structural errors of a program (see the module documentation for the specification).
Errors are grouped by kind of check: sections, items, labels, symbols, references, files. -/
def Program.check {A : Arch} (p : Program A) : List CheckError :=
  let (defs, labelErrs) := Check.labelDefs p
  Check.sectionErrors p ++ Check.itemErrors p ++ labelErrs ++ Check.symbolErrors p defs ++
    Check.referenceErrors p defs ++ Check.fileErrors p

/-- The program has no structural errors. -/
def Program.wellFormed {A : Arch} (p : Program A) : Bool := p.check.isEmpty

end LeanX86Asm
