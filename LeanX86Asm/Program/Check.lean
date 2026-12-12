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
printer relies on for `as` to accept its output and produce the sections and symbols the program
describes. Instruction encodability and the code-model rules are separate checks (milestones 3
and 4).

**Specification.** A program `p` is structurally well formed when:

* **Sections.** Custom section names are valid names (`Names.validName`), differ from the
  standard section names and from the reserved names (`.note.GNU-stack`, `.note.gnu.property`,
  `.symtab`, `.strtab`, `.shstrtab`, and names starting with `.rela`, `.debug` or `.eh_frame`),
  and every occurrence of a custom name has the same flags. Flags are consistent: `merge` exactly
  when `entsize > 0`, `strings` only with `merge`, and `nobits` neither with `exec` nor `merge`.
* **Items.** `@nobits` sections (`.bss`, `.tbss`, custom `nobits`) contain only zero fill,
  alignment and labels. Instructions, `.loc` and CFI appear only in code (`exec`) sections.
  Data words have 1, 2, 4 or 8 bytes, and a word without labels or `.` fits its width.
  Alignments are at most `2 ^ maxLog2Align`. `.loc` names a file of `p.files` (numbered from 1).
  Within each section fragment, `.cfi_startproc`/`.cfi_endproc` alternate, starting with
  `startproc` and ending closed, and other CFI directives are between them.
* **Labels.** Each label is defined at most once in the whole program. A label that is not a
  local label (`.L…`) is the label of a symbol defined at it.
* **References.** Every label an instruction or data word refers to is defined in `p` or is a
  symbol of `p` (defined here, common, or undefined). Labels referred to by instructions are
  plain (`Names.isPlain`): Kraken's instruction printer does not quote names.
* **Symbols.** Names are valid, unique, not local labels (`.L…`), and not section names. Local
  symbols have default visibility and are defined here. A symbol defined at a label has exactly
  one such label; its type matches its section (`function` in a code section, `tlsObject`
  exactly in TLS sections); its alignment, if any, is at most `2 ^ maxLog2Align` and is
  established by an alignment item before the label, with only labels, `.loc`, CFI and other
  alignment items in between; a size `untilLabel e` names a label `e` defined later in the same
  section. A common symbol has no label, is not weak, has type `object`, and its alignment is a
  power of two of at most `2 ^ maxLog2Align` bytes.

Integer data items fit their width by construction (`Item.int` takes a proof of `intOk`), since
the item only holds bytes.
-/

@[expose] public section

namespace LeanX86Asm

open Names

/-- The largest alignment accepted, as a power of two (64 KiB). -/
def maxLog2Align : Nat := 16

/-- Where an error is. Section and item indices count from 0 in `Program.sections` and
`Section.items`; symbol indices in `Program.symbols`. -/
inductive Pos where
  | «section» (sec : Nat)
  | item (sec idx : Nat)
  | symbol (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What is wrong. -/
inductive ErrorKind where
  | invalidSectionName (name : String)
  | reservedSectionName (name : String)
  | inconsistentSectionFlags (name : String)
  | invalidSectionFlags (name : String)
  /-- An item other than zero fill, alignment or a label in a `@nobits` section. -/
  | itemInNobits
  | instrOutsideCode
  | locOutsideCode
  | cfiOutsideCode
  | badWordWidth (bytes : Nat)
  | wordOutOfRange (bytes : Nat) (value : Int)
  | alignTooLarge (log2 : Nat)
  | badLocFile (file : Nat)
  | cfiUnbalanced
  | duplicateLabel (l : String)
  /-- A label that is neither local (`.L…`) nor the label of a symbol defined at it. -/
  | labelNotSymbol (l : String)
  | undefinedReference (l : String)
  /-- An instruction refers to a name needing quotes, which Kraken's printer cannot emit. -/
  | quotedNameInInstr (l : String)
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
  | commonHasLabel (name : String)
  | weakCommon (name : String)
  | commonNotObject (name : String)
  | badCommonAlign (name : String) (align : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An error and its position. -/
structure CheckError where
  pos : Pos
  kind : ErrorKind
  deriving DecidableEq, Repr, Inhabited

instance : ToString CheckError where
  toString e := s!"{repr e.pos}: {repr e.kind}"

namespace Check

/-- Names no custom section may take. -/
def reservedSection (n : String) : Bool :=
  [".note.GNU-stack", ".note.gnu.property", ".symtab", ".strtab", ".shstrtab"].contains n ||
    n.startsWith ".rela" || n.startsWith ".debug" || n.startsWith ".eh_frame"

/-- Flags consistency (see the module documentation). -/
def flagsOk (f : SectionFlags) : Bool :=
  (f.merge == (f.entsize > 0)) && (!f.strings || f.merge) && (!f.nobits || (!f.exec && !f.merge))

/-- The value of a label-free constant without `.`, in `as`'s 64-bit arithmetic. -/
def constValue : ConstExpr → Option Int64
  | .int64 i => some i
  | .add a b => do return (← constValue a) + (← constValue b)
  | .sub a b => do return (← constValue a) - (← constValue b)
  | _ => none

/-- A label definition: where, in which section, and its rank in program order. -/
structure LabelDef where
  pos : Pos
  sec : SectionName
  rank : Nat

variable {A : Arch}

/-- Every item of the program with its position, section and rank in program order. -/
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
    if SectionName.standardNames.contains n || reservedSection n then
      errs := errs.push ⟨pos, .reservedSectionName n⟩
    if !flagsOk f then errs := errs.push ⟨pos, .invalidSectionFlags n⟩
    match seen[n]? with
    | some f' => if f' != f then errs := errs.push ⟨pos, .inconsistentSectionFlags n⟩
    | none => seen := seen.insert n f
  return errs.toList

/-- Errors of individual items, other than references. -/
def itemErrors (p : Program A) : List CheckError := Id.run do
  let mut errs := #[]
  for (s, si) in p.sections.zipIdx do
    let code := s.name.isCode
    let nobits := s.name.isNobits
    -- The open `.cfi_startproc`, if any.
    let mut open_ : Option Nat := none
    for (it, ii) in s.items.zipIdx do
      let pos := Pos.item si ii
      if nobits then
        match it with
        | .zero _ | .align _ | .kraken (.label _) => pure ()
        | _ => errs := errs.push ⟨pos, .itemInNobits⟩
      match it with
      | .kraken (.instr _) => if !code then errs := errs.push ⟨pos, .instrOutsideCode⟩
      | .kraken (.word n _) => if !validWidth n then errs := errs.push ⟨pos, .badWordWidth n⟩
      | .align k => if k > maxLog2Align then errs := errs.push ⟨pos, .alignTooLarge k⟩
      | .loc f _ _ =>
        if !code then errs := errs.push ⟨pos, .locOutsideCode⟩
        if f == 0 || f > p.files.length then errs := errs.push ⟨pos, .badLocFile f⟩
      | .cfi c =>
        if !code then errs := errs.push ⟨pos, .cfiOutsideCode⟩
        match c, open_ with
        | .startproc, none => open_ := some ii
        | .startproc, some _ => errs := errs.push ⟨pos, .cfiUnbalanced⟩
        | .endproc, some _ => open_ := none
        | _, none => errs := errs.push ⟨pos, .cfiUnbalanced⟩
        | _, some _ => pure ()
      | _ => pure ()
    if let some ii := open_ then errs := errs.push ⟨.item si ii, .cfiUnbalanced⟩
  return errs.toList

end Check

namespace Check

/-- Data-word range errors for x86-64, where constants can be evaluated. -/
def wordRangeErrors (p : Program x86_64) : List CheckError :=
  (items p).filterMap fun (pos, _, it) =>
    match it with
    | .kraken (.word n e) =>
      match constValue e with
      | some v => if validWidth n && !intFits n v.toInt then some ⟨pos, .wordOutOfRange n v.toInt⟩
        else none
      | none => none
    | _ => none

variable {A : Arch}

/-- The defined labels (first definitions) and duplicate-label errors. -/
def labelDefs (p : Program A) : Std.HashMap String LabelDef × List CheckError := Id.run do
  let mut defs : Std.HashMap String LabelDef := {}
  let mut errs := #[]
  for ((pos, sec, it), rank) in (items p).zipIdx do
    if let .kraken (.label l) := it then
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
    if syms.contains n then errs := errs.push ⟨pos, .duplicateSymbol n⟩ else syms := syms.insert n s
    if s.binding == .local && s.visibility != .default then errs := errs.push ⟨pos, .localVisibility n⟩
    match s.definition with
    | none => if s.binding == .local then errs := errs.push ⟨pos, .localUndefined n⟩
    | some (.common _ align) =>
      if defs.contains n then errs := errs.push ⟨pos, .commonHasLabel n⟩
      if s.binding == .weak then errs := errs.push ⟨pos, .weakCommon n⟩
      if s.type != .object then errs := errs.push ⟨pos, .commonNotObject n⟩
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
        if let .untilLabel e := size then
          match defs[e]? with
          | some de => if de.sec != d.sec || de.rank < d.rank then errs := errs.push ⟨pos, .badSizeLabel n e⟩
          | none => errs := errs.push ⟨pos, .badSizeLabel n e⟩
  -- Labels that are not local must be symbols defined at them.
  for (pos, _, it) in items p do
    if let .kraken (.label l) := it then
      if !isLocalLabel l && (defs[l]?.map (·.pos)) == some pos then
        match syms[l]? with
        | some { definition := some (.atLabel ..), .. } => pure ()
        | _ => errs := errs.push ⟨pos, .labelNotSymbol l⟩
  return errs.toList

/-- Reference errors: undefined, undeclared labels and quoted names in instructions. -/
def referenceErrors (p : Program A) (defs : Std.HashMap String LabelDef) : List CheckError :=
  let declared := p.symbols.map (·.name)
  let known (l : String) := defs.contains l || declared.contains l
  (items p).flatMap fun (pos, _, it) =>
    match it with
    | .kraken (.instr i) =>
      (A.instrLabels i).flatMap fun l =>
        (if known l then [] else [⟨pos, .undefinedReference l⟩]) ++
        (if isPlain l then [] else [⟨pos, .quotedNameInInstr l⟩])
    | .kraken (.word _ e) =>
      (A.constLabels e).filterMap fun l => if known l then none else some ⟨pos, .undefinedReference l⟩
    | _ => []

end Check

/-- All structural errors of a program (see the module documentation for the specification).
Errors are grouped by kind of check: sections, items, labels, symbols, then references. -/
def Program.check (p : Program x86_64) : List CheckError :=
  let (defs, labelErrs) := Check.labelDefs p
  Check.sectionErrors p ++ Check.itemErrors p ++ Check.wordRangeErrors p ++ labelErrs ++
    Check.symbolErrors p defs ++ Check.referenceErrors p defs

/-- The program has no structural errors. -/
def Program.wellFormed (p : Program x86_64) : Bool := p.check.isEmpty

end LeanX86Asm
