/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Elf.Dwarf
public import Std.Data.HashSet.Basic

/-!
# The object around the assembled sections

The architecture-neutral half of the direct object writer: given a program's sections as an
architecture's assembler lays them out (contents, sizes, alignments, each label's place, the
relocations with their targets chosen, the line rows and the procedures' CFI), `writeObject`
builds the rest of the ELF relocatable object, for the machines whose ABI uses the ELF64 layout
`VerifiedAsm.Elf.Format` supports (`e_flags` 0, standard `Elf64_Rela`). Its line and frame
information is valid DWARF on any such machine, which `readelf` reads; matching GNU `as`'s
output byte for byte is a further property, checked for x86-64 only (the line program's
choices, such as minimum instruction length 1, follow x86-64's `as` on AArch64 too). The
object:

* **Sections**, in this order: the program sections, each followed by its `.rela` section when
  it has relocations; `.note.GNU-stack`; the machine's notes (the property note,
  `propertyNote`, when the machine declares one: for x86-64, the CET property); the line
  information sections and `.eh_frame` (`VerifiedAsm.Elf.Dwarf`), each followed by its `.rela`; `.symtab` and `.strtab`. A program section's ELF type and flags are its
  `SectionFlags`'. Section names are distinct (an error otherwise: a note named `.text`, say).
  A relocation may target, by its section symbol, any of these but the
  `.rela` sections, `.symtab` and `.strtab` (and `.shstrtab`, last); a relocation against any
  other section is an error.
* **Symbols**: section symbols for the sections relocations refer to, in section order; the
  program's local symbols; the labels kept as local symbols (those a relocation names, then,
  under `keepLocals`, every other label in program order); then the global and weak symbols in
  symbol-table order, names referenced but not in the table (as undefined globals), and the
  machine's GOT symbol when the program needs it (`_GLOBAL_OFFSET_TABLE_` on x86-64),
  undefined, unless the program declares it, whose declaration is then the GOT symbol. The
  names referenced include those the layout's relocations name that no item refers to (after
  the others, in relocation order), and the GOT symbol when the program needs it. An
  undefined weak symbol nothing refers to is left out, as `as` does. A local common symbol is
  allocated at the end of `.bss` by `allocCommons`, in the order of the `.comm` directives
  (`Program.commOrder`: those `Item.comm` places, in program order, then the others in
  symbol-table order), at its alignment, as `as` allocates them.
* **Call frame information**: the relative directives resolved from the CFA offset the CIE's
  initial instructions set (`CfiConvention.initialCfaOffset`), which must be the
  architecture's `Arch.cfiInitialCfaOffset` (the checker's; an error otherwise), as its
  return-address signing state column must be `Arch.cfiRaStateReg`; refused (an
  error) where the convention's code or data alignment factor does not divide a directive's
  location or factored offset, a `restore_state` has nothing remembered, a directive the
  signing state does not allow appears (`CfiConvention.raIssue`: x86-64 has no
  `negate_ra_state`), a procedure's size does not fit its FDE, or the convention itself does
  not fit the CIE (`fdeIssue`, `CfiConvention.issue`).
* **Line information**: one sequence per section with rows, in the order of the sections' first
  rows (as in `as`'s output), which also orders the compilation unit's address ranges. Each
  section's rows must be in nondecreasing address order and within the section (an error
  otherwise, not a reordering: the line program only advances), and name a file of the
  program.

What the machine (`ElfArch.issue`) and the architecture's assembler (`Assembly.issue`) supply
is checked before it is used: every index and range, and the values the two checks list
(`e_machine`, the relocation types and addends, sizes, alignments, note types, the CFI
convention's fields) against the fixed-width or enumerated ELF or DWARF fields they end up in;
`writeObject` checks that the addends of the relocations it generates for the line information
and `.eh_frame` fit `r_addend`. These are checks, not a proved theorem that every field fits.

What is the machine's is a parameter (`ElfArch`): `e_machine`, the relocation types of the
debug sections and the CFI convention; the assembler, the relocation kinds of instructions
and the machine's notes are the architecture's (for x86-64, `X86Asm.Elf.Object`).
-/

@[expose] public section

namespace VerifiedAsm.Elf

/-- **The property note's section**: `.note.gnu.property` (`SHT_NOTE`, `SHF_ALLOC`, 8-byte
aligned) holding `p.payload`, the bytes the printers' notes assemble to
(`VerifiedAsm.Property`). -/
def propertyNote (p : Property) : Section :=
  { name := ".note.gnu.property", type := shtNote, flags := shfAlloc, addralign := 8,
    data := ⟨p.payload.toArray⟩ }

/-- What the generic object writer needs of a machine. -/
structure ElfArch where
  /-- `e_machine` (`EM_X86_64` 62, `EM_AARCH64` 183). -/
  machine : Nat
  /-- The relocation types of the debug sections. -/
  debugRelocs : DebugRelocs
  /-- The CFI convention of `.eh_frame`. -/
  cfi : CfiConvention
  /-- The width in bytes of the field a relocation type patches (its processor supplement's
  *Relocation Types*), for the types an `Assembly`'s relocations may have; `none` for any
  other, which `writeObject` refuses. -/
  relocWidth : Nat → Option Nat
  deriving Inhabited

/-- The ELF symbol type of a symbol. -/
def symType : SymType → Nat
  | .function => sttFunc | .object => sttObject | .tlsObject => sttTls | .notype => sttNotype

/-- The ELF symbol visibility of a symbol. -/
def visOf : Visibility → Nat
  | .default => stvDefault | .protected => stvProtected | .hidden => stvHidden
  | .internal => stvInternal

/-- The `sh_flags` of a program section. -/
def secFlags (f : SectionFlags) : Nat :=
  (if f.alloc then shfAlloc else 0) ||| (if f.write then shfWrite else 0) |||
    (if f.exec then shfExecinstr else 0) ||| (if f.merge then shfMerge else 0) |||
    (if f.strings then shfStrings else 0) ||| (if f.tls then shfTls else 0)

/-- Allocate the local common symbols of `syms` at the end of section `bss`, in order, each at
its alignment: their places added to `labelOff`, and the section's size and alignment grown. -/
def allocCommons (syms : List Symbol) (bss : Nat) (labelOff : Std.HashMap Kraken.Label (Nat × Nat))
    (sizes aligns : Array Nat) : Std.HashMap Kraken.Label (Nat × Nat) × Array Nat × Array Nat :=
    Id.run do
  let mut labelOff := labelOff
  let mut sizes := sizes
  let mut aligns := aligns
  for s in syms do
    if let (.local, some (.common size al)) := (s.binding, s.definition) then
      -- (A `bss` that is not a section index allocates nothing: `Assembly.issue` then finds
      -- the symbol without a place.)
      if let (some sz, some a) := (sizes[bss]?, aligns[bss]?) then
        let o := alignUp sz (max al 1)
        labelOff := labelOff.insert s.name (bss, o)
        sizes := sizes.modify bss fun _ => o + size
        aligns := aligns.modify bss fun _ => max a (max al 1)
  return (labelOff, sizes, aligns)

/-- The program sections as the architecture's assembler lays them out, and what the object
needs besides. Every array over sections has one entry per ELF program section, in order. -/
structure Assembly where
  /-- The sections' names and kinds. -/
  secs : Array SectionName
  /-- Contents (empty for `@nobits`), size and alignment. -/
  data : Array ByteArray
  sizes : Array Nat
  aligns : Array Nat
  /-- Each label's section and offset, local common symbols included (`allocCommons`). -/
  labelOff : Std.HashMap Kraken.Label (Nat × Nat)
  /-- Each section's relocations, with their targets chosen, in offset order. -/
  relocs : Array (Array Reloc)
  /-- The labels that are not symbols kept as local `STT_NOTYPE` symbols: those relocations
  name, and any the machine requires (as AArch64's mapping symbols `$x` and `$d`). -/
  keepLabels : Array Kraken.Label
  /-- The line rows, each with its section; within a section, in nondecreasing address order
  and at most its size. -/
  rows : Array (Nat × Row)
  /-- The procedures' CFI. -/
  fdes : Array Fde
  /-- The section local common symbols are allocated in (`.bss`). -/
  bss : Nat
  /-- The machine's notes, after `.note.GNU-stack`. -/
  notes : Array Section := #[]
  /-- The undefined symbol the GOT-relative references of the program need, if any. -/
  gotSym : Option Kraken.Label := none
  /-- The compilation directory recorded in the line information (`DW_AT_comp_dir`). -/
  compDir : Option String := none
  /-- Keep every label as a local symbol, as `as -L` does (`.L` labels included). -/
  keepLocals : Bool := false
  /-- Write each undefined `function` symbol as `STT_FUNC` (`PrintOptions.typedImports`). -/
  typedImports : Bool := false
  deriving Inhabited

/-- Whether `a` is a power of 2 that fits a 64-bit field (`sh_addralign`, a common symbol's
`st_value`). -/
def isAlign (a : Nat) : Bool := a > 0 && a &&& (a - 1) == 0 && a < 2 ^ 64

/-- Why the machine description `m` cannot be used, if it cannot: an `e_machine` that does not
fit its 2-byte field; debug and `.eh_frame` relocation types that do not fit `r_info`'s 32
bits, or whose width (`relocWidth`) is not the field's (`abs32` and `pcrel32` 4 bytes,
`abs64` 8); or a CFI convention the CIE cannot encode (`CfiConvention.issue`). -/
def ElfArch.issue (m : ElfArch) : Option String :=
  let generated : List (String × Nat × Nat) := [("debug abs32", m.debugRelocs.abs32, 4),
    ("debug abs64", m.debugRelocs.abs64, 8), ("CFI pcrel32", m.cfi.pcrel32, 4)]
  if m.machine ≥ 2 ^ 16 then some s!"the machine number {m.machine} does not fit e_machine (2 bytes)"
  else if let some (what, t, _) := generated.find? (fun (_, t, _) => t ≥ 2 ^ 32) then
    some s!"the {what} relocation type {t} does not fit r_info's 32 bits"
  else if let some (what, t, w) := generated.find? (fun (_, t, w) => m.relocWidth t != some w) then
    some s!"the {what} relocation type {t} is not one the machine gives a width of {w} bytes"
  else m.cfi.issue

/-- Why the contents `d` of a `SHT_NOTE` section with alignment `a` are not a sequence of
well-formed note entries (the gABI's *Note Section*), if they are not: the alignment must be
4 or 8; each entry is `namesz`, `descsz` and `type` (4 bytes each), the name (NUL-terminated
when not empty), padded to `a`, and the descriptor, padded to `a`; together exactly `d`. -/
def noteIssue (a : Nat) (d : ByteArray) : Option String := Id.run do
  unless a == 4 || a == 8 do return some s!"an alignment of {a}, not 4 or 8"
  let word (i : Nat) : Nat := (List.range 4).foldr (fun k acc => acc * 256 + (d.data[i + k]?.getD 0).toNat) 0
  let mut at_ := 0
  -- Each entry advances by at least 12 bytes, so `d.size` steps suffice.
  for _ in [0:d.size] do
    if at_ == d.size then return none
    if at_ + 12 > d.size then return some s!"an entry header at {at_} past the end ({d.size})"
    let (namesz, descsz) := (word at_, word (at_ + 4))
    let descAt := at_ + alignUp (12 + namesz) a
    let next := descAt + alignUp descsz a
    if next > d.size then return some s!"the entry at {at_} runs past the end ({d.size})"
    if namesz > 0 && d.data[at_ + 12 + namesz - 1]? != some 0 then
      return some s!"the entry at {at_} has a name that is not NUL-terminated"
    at_ := next
  return if at_ == d.size then none else some s!"trailing bytes at {at_}"

/-- Why the generic writer cannot trust the layout `lay` an architecture's assembler built for
a program with symbols `syms` and source files `files`, if it cannot: every index and range in
it is checked before the writer uses it, so that none is read out of bounds or silently
replaced by a default, and each of the values listed below that ends up in a fixed-width ELF
or DWARF field is checked to fit it. (The relocations the writer generates for the debug
sections and `.eh_frame` are checked elsewhere: their types by `ElfArch.issue`, their addends
by `writeObject`.)

* **Sections**: `data`, `sizes`, `aligns` and `relocs` have one entry per section of `secs`;
  a `@nobits` section has no contents, any other exactly its size; sizes and entry sizes fit
  64 bits; alignments are powers of 2 (`isAlign`).
* **Labels** (`labelOff`): in a section, at most at its end; `keepLabels` all have a place.
* **Relocations**: of a type the machine knows the width of (`ElfArch.relocWidth`) and that
  fits `r_info`'s 32 bits, in offset order, patching bytes within their section's contents
  (`offset + width ≤ size`, none in a `@nobits` section), with an addend that fits
  `r_addend`'s signed 64 bits. Their targets are checked when the writer resolves them.
* **Line rows**: in a section, in nondecreasing address order within it, at most at its end;
  naming a file of the program (`1 ≤ file ≤ files.length`: the line table's file numbers).
* **FDEs**: naming a program section, with `start ≤ stop ≤` its size.
* **Symbols**: one defined at a label has a place; a size `untilLabel e` names a label `e`
  with a place in the same section, not before the symbol; a `bytes k` size fits `st_size`
  (it is the symbol's own, as `.size` gives it, and may run past the section, as in `as`). A
  common symbol's size fits `st_size` and its alignment is a power of 2 (`isAlign`, the
  global one's `st_value`); a local one has its place in `bss` (`allocCommons`), a section
  index whose alignment is at least the symbol's, at a multiple of its alignment, within the
  section.
* **Notes**: no section cross-references (`link` and `info` 0); a type that fits `sh_type`,
  flags and entry size that fit 64 bits, a power-of-2 alignment; a `SHT_NOTE` one's contents
  well-formed note entries at its alignment (`noteIssue`). -/
def Assembly.issue (m : ElfArch) (syms : List Symbol) (files : List String) (lay : Assembly) :
    Option String := Id.run do
  let n := lay.secs.size
  for (what, len) in [("data", lay.data.size), ("sizes", lay.sizes.size),
      ("aligns", lay.aligns.size), ("relocs", lay.relocs.size)] do
    if len != n then
      return some s!"the layout has {len} {what} entries for {n} sections"
  let size (si : Nat) : Nat := lay.sizes[si]?.getD 0
  let name (si : Nat) : String := (lay.secs[si]?.map (·.name)).getD ""
  for (sec, si) in lay.secs.zipIdx do
    let sz := size si
    if sz ≥ 2 ^ 64 then return some s!"{sec.name}: a size of {sz}, more than sh_size holds"
    if sec.flags.entsize ≥ 2 ^ 64 then
      return some s!"{sec.name}: an entry size of {sec.flags.entsize}, more than sh_entsize holds"
    let len := (lay.data[si]?.map (·.size)).getD 0
    if sec.isNobits then
      if len != 0 then return some s!"{sec.name}: @nobits, but with {len} bytes of contents"
    else if len != sz then
      return some s!"{sec.name}: {len} bytes of contents for a size of {sz}"
    let a := lay.aligns[si]?.getD 0
    unless isAlign a do
      return some s!"{sec.name}: an alignment of {a}, not a power of 2"
    let mut prev := 0
    for r in lay.relocs[si]?.getD #[] do
      let some w := m.relocWidth r.type
        | return some s!"{sec.name}+{r.offset}: a relocation of type {r.type}, whose width the machine does not give"
      if r.type ≥ 2 ^ 32 then
        return some s!"{sec.name}+{r.offset}: a relocation of type {r.type}, more than r_info's 32 bits hold"
      unless -2 ^ 63 ≤ r.addend && r.addend < 2 ^ 63 do
        return some s!"{sec.name}+{r.offset}: a relocation addend {r.addend}, outside r_addend's signed 64 bits"
      if sec.isNobits then
        return some s!"{sec.name}+{r.offset}: a relocation in a @nobits section"
      if r.offset < prev then
        return some s!"{sec.name}+{r.offset}: relocations out of offset order (after one at {prev})"
      if r.offset + w > sz then
        return some s!"{sec.name}+{r.offset}: a {w}-byte relocation past the section's end ({sz})"
      prev := r.offset
  for (l, (si, o)) in lay.labelOff.toList do
    if si ≥ n then return some s!"the label {l} in section {si}, of {n}"
    if o > size si then return some s!"the label {l} at {name si}+{o}, past the section's end ({size si})"
  for l in lay.keepLabels do
    unless lay.labelOff.contains l do return some s!"the kept label {l} has no place"
  let mut last : Std.HashMap Nat Nat := {}
  for (si, r) in lay.rows do
    if si ≥ n then return some s!"a line row in section {si}, of {n}"
    if let some prev := last[si]? then
      if r.addr < prev then
        return some s!"line rows out of address order in {name si}: a row at {r.addr} after one at {prev}"
    if r.addr > size si then
      return some s!"a line row at {name si}+{r.addr}, past the section's end ({size si})"
    unless 1 ≤ r.file && r.file ≤ files.length do
      return some s!"a line row at {name si}+{r.addr} in file {r.file}, of {files.length} (numbered from 1)"
    last := last.insert si r.addr
  for f in lay.fdes do
    let some si := lay.secs.findIdx? (·.name == f.sec)
      | return some s!"a procedure's FDE in {f.sec}, not a program section"
    unless f.start ≤ f.stop && f.stop ≤ size si do
      return some s!"a procedure's FDE at {f.sec}+{f.start}..{f.stop}, outside the section (0..{size si})"
  for s in syms do
    match s.definition with
    | some (.atLabel sz _) =>
      let some (si, o) := lay.labelOff[s.name]?
        | return some s!"the symbol {s.name}, defined at a label, has no place"
      match sz with
      | .untilLabel e =>
        match lay.labelOff[e]? with
        | some (si', o') =>
          unless si' == si && o' ≥ o do
            return some s!"the symbol {s.name}'s size runs to {e}, not after it in its section"
        | none => return some s!"the symbol {s.name}'s size runs to {e}, which has no place"
      | .bytes k =>
        if k ≥ 2 ^ 64 then return some s!"the symbol {s.name}'s size {k}, more than st_size holds"
    | some (.common csize al) =>
      if csize ≥ 2 ^ 64 then return some s!"the common symbol {s.name}'s size {csize}, more than st_size holds"
      unless isAlign al do
        return some s!"the common symbol {s.name}'s alignment {al}, not a power of 2"
      if s.binding == .local then
        if lay.bss ≥ n then return some s!"local common symbols in section {lay.bss}, of {n}"
        match lay.labelOff[s.name]? with
        | some (si, o) =>
          unless si == lay.bss && o + csize ≤ size si do
            return some s!"the local common symbol {s.name} outside {name lay.bss}"
          unless o % al == 0 do
            return some s!"the local common symbol {s.name} at {name si}+{o}, not a multiple of its alignment {al}"
          unless (lay.aligns[si]?.getD 0) ≥ al do
            return some s!"the local common symbol {s.name}'s alignment {al}, more than {name si}'s ({lay.aligns[si]?.getD 0})"
        | none => return some s!"the local common symbol {s.name} has no place"
    | none => pure ()
  for s in lay.notes do
    unless s.link == 0 && s.info == 0 do
      return some s!"the note {s.name} refers to other sections (link {s.link}, info {s.info})"
    if s.type ≥ 2 ^ 32 then return some s!"the note {s.name}: a type of {s.type}, more than sh_type holds"
    unless s.flags < 2 ^ 64 && s.entsize < 2 ^ 64 && s.nobitsSize < 2 ^ 64 do
      return some s!"the note {s.name}: flags, entry size or size more than 64 bits hold"
    unless isAlign s.addralign do
      return some s!"the note {s.name}: an alignment of {s.addralign}, not a power of 2"
    if s.type == shtNote then
      if let some e := noteIssue s.addralign s.data then
        return some s!"the note {s.name} is not well-formed SHT_NOTE entries: {e}"
  return none

/-- **The object around the assembled sections** (see the module documentation), for a program
whose items refer to the names `refs` gives. -/
def writeObject {A : Arch} (m : ElfArch) (p : Program A) (refs : Item A → List Kraken.Label)
    (lay : Assembly) : Except String ByteArray := do
  -- Nothing the assembler built is used before it is checked (`Assembly.issue`).
  if let some e := m.issue then throw e
  if let some e := lay.issue m p.symbols p.files then throw e
  let sizes := lay.sizes
  let labelOff := lay.labelOff
  let relocs := lay.relocs
  let symbols : Std.HashMap Kraken.Label Symbol :=
    p.symbols.foldl (init := {}) fun m s => m.insert s.name s
  let secName (si : Nat) : String := (lay.secs[si]?.map (·.name)).getD ""
  let secRelocs (si : Nat) : Array Reloc := relocs[si]?.getD #[]
  let size (si : Nat) : Nat := sizes[si]?.getD 0
  -- Line information and CFI.
  -- One sequence per section, in the order of the sections' first rows (as `as` orders them).
  let seqOrder := lay.rows.foldl (init := (#[] : Array Nat)) fun o (si, _) =>
    if o.contains si then o else o.push si
  let seqs : List Sequence := seqOrder.toList.filterMap fun si =>
    let rows := lay.rows.filter (·.1 == si) |>.map (·.2)
    if rows.isEmpty then none
    else some { sec := secName si, size := size si, rows := rows.toList }
  -- (The line program only advances, so the rows are in address order: `Assembly.issue`.)
  let debug := lineSections m.debugRelocs p.files lay.compDir seqs
  -- The writer resolves the relative CFI directives from the CFA offset the CIE sets, which
  -- must be the one the checker resolves them from.
  unless m.cfi.initialCfaOffset == A.cfiInitialCfaOffset do
    throw s!"the CIE's initial CFA offset {m.cfi.initialCfaOffset} is not the architecture's ({A.cfiInitialCfaOffset})"
  unless m.cfi.raStateReg == A.cfiRaStateReg do
    throw (s!"the CFI convention's return-address signing state column {m.cfi.raStateReg} " ++
      s!"is not the architecture's ({A.cfiRaStateReg})")
  -- CFI the convention's factors cannot encode exactly is refused, not rounded.
  let eh ← ehFrame m.cfi lay.fdes.toList
  let extra : List DebugSection := debug ++ eh.toList
  -- The line information and `.eh_frame` are in DWARF's 32-bit format (4-byte lengths and
  -- section offsets, `.eh_frame`'s CIE pointers).
  if let some d := extra.find? (·.data.size ≥ 2 ^ 32) then
    throw s!"{d.name}: {d.data.size} bytes, more than its 4-byte (32-bit DWARF) lengths and offsets hold"
  -- The addends of the relocations generated for them (addresses in the program's sections:
  -- an FDE's or a line sequence's start) must fit `r_addend`'s signed 64 bits, as
  -- `Assembly.issue` requires of the assembler's.
  for d in extra do
    if let some r := d.relocs.find? fun r => !(-2 ^ 63 ≤ r.addend && r.addend < 2 ^ 63) then
      throw s!"{d.name}+{r.offset}: a generated relocation addend {r.addend}, outside r_addend's signed 64 bits"
  -- Every section is found by its name (section symbols, `sh_info`, the FDEs' relocations), so
  -- no two may share one: a program section, a note or a generated section (a `.rela`,
  -- `.note.GNU-stack`, a debug section, `.symtab`, `.strtab`, `.shstrtab`).
  let allNames : List String :=
    ((List.range lay.secs.size).flatMap fun si =>
      secName si :: (if (secRelocs si).isEmpty then [] else [".rela" ++ secName si])) ++
    [".note.GNU-stack"] ++ lay.notes.toList.map (·.name) ++
    extra.flatMap (fun d => d.name :: (if d.relocs.isEmpty then [] else [".rela" ++ d.name])) ++
    [".symtab", ".strtab", ".shstrtab"]
  let _ ← allNames.foldlM (init := (∅ : Std.HashSet String)) fun seen nm =>
    if seen.contains nm then throw s!"two sections named {nm}: section names must be distinct"
    else pure (seen.insert nm)
  -- Section indices: program sections (each with its `.rela`), `.note.GNU-stack`, the notes,
  -- the debug sections and `.eh_frame` (each with its `.rela`), `.symtab`, `.strtab`. Those
  -- named in `index` are the sections a relocation may target (not the `.rela` sections,
  -- `.symtab`, `.strtab` or `.shstrtab`).
  let mut index : Std.HashMap String Nat := {}
  let mut n := 1
  for si in [0:lay.secs.size] do
    index := index.insert (secName si) n
    n := n + (if (secRelocs si).isEmpty then 1 else 2)
  index := index.insert ".note.GNU-stack" n
  n := n + 1
  for s in lay.notes do
    index := index.insert s.name n
    n := n + 1
  for d in extra do
    index := index.insert d.name n
    n := n + (if d.relocs.isEmpty then 1 else 2)
  let symtabIdx := n
  -- Symbols.
  -- The names relocations target that no item refers to (an assembler's own relocations),
  -- in relocation order.
  let relocNames : List Kraken.Label := relocs.toList.flatMap fun rs => rs.toList.filterMap
    fun r => match r.target with | .sym l => some l | .sec _ => none
  let referenced : Std.HashSet Kraken.Label :=
    p.sections.foldl (init := {}) fun m s => s.items.foldl (init := m) fun m it =>
      (refs it).foldl (init := m) fun m l => m.insert l
  let referenced := relocNames.foldl (init := referenced) fun m l => m.insert l
  -- The GOT symbol is referenced when the program needs it (a declared weak one is kept).
  let referenced := match lay.gotSym with | some g => referenced.insert g | none => referenced
  let secTargets : Std.HashSet String :=
    (relocs.toList.flatMap (·.toList) ++ extra.flatMap (·.relocs.toList)).foldl
      (init := {}) fun m r => match r.target with
        | .sec s => m.insert s
        | .sym _ => m
  let secSyms : List String := (index.toList.map (·.1)).filter secTargets.contains
  let secIndex (s : String) : Nat := index[s]?.getD 0
  let secSyms := secSyms.mergeSort fun x y => secIndex x ≤ secIndex y
  let defSym (s : Symbol) : Sym :=
    let bind := match s.binding with
      | .local => stbLocal | .global => stbGlobal | .weak => stbWeak
    let base : Sym := { name := s.name, bind, type := symType s.type,
                        visibility := visOf s.visibility }
    match s.definition with
    | none => { base with type := if s.type == .tlsObject then sttTls
                  else if lay.typedImports && s.type == .function then sttFunc else sttNotype }
    | some (.common size al) =>
      if s.binding == .local then
        { base with shndx := secIndex (secName lay.bss),
                    value := (labelOff[s.name]?.map (·.2)).getD 0, size, type := sttObject }
      else { base with shndx := shnCommon, value := al, size, type := sttObject }
    | some (.atLabel sz _) =>
      let (ls, lo) := labelOff[s.name]?.getD (0, 0)
      let size := match sz with
        | .bytes k => k
        | .untilLabel e => (labelOff[e]?.map (·.2)).getD lo - lo
      { base with shndx := secIndex (secName ls), value := lo, size }
  let mut syms : Array Sym := secSyms.toArray.map fun s =>
    { name := "", type := sttSection, shndx := secIndex s }
  for s in p.symbols do
    if s.binding == .local then syms := syms.push (defSym s)
  -- Under `keepLocals`, every label that is not a symbol, in program order.
  let mut kept := lay.keepLabels
  if lay.keepLocals then
    let mut seen : Std.HashSet Kraken.Label := lay.keepLabels.foldl (·.insert ·) {}
    for s in p.sections do
      for it in s.items do
        if let .kraken (.label l) := it then
          if !symbols.contains l && !seen.contains l then
            kept := kept.push l
            seen := seen.insert l
  for l in kept do
    -- (Every kept label has a place: `Assembly.issue`, or it is a label of the program.)
    let some (ls, lo) := labelOff[l]? | throw s!"the label {l} has no place"
    syms := syms.push { name := l, shndx := secIndex (secName ls), value := lo }
  let firstGlobal := syms.size + 1
  for s in p.symbols do
    if s.binding != .local then
      if !(s.binding == .weak && s.definition.isNone && !referenced.contains s.name) then
        syms := syms.push (defSym s)
  -- Names referenced but neither defined nor in the symbol table: those items refer to, in
  -- program order, then those only relocations name, in relocation order (the GOT symbol
  -- has its own place, last).
  let mut extraUndef : Array Kraken.Label := #[]
  let mut undefSeen : Std.HashSet Kraken.Label := {}
  for s in p.sections do
    for it in s.items do
      for l in refs it do
        if !labelOff.contains l && !symbols.contains l && !undefSeen.contains l then
          extraUndef := extraUndef.push l
          undefSeen := undefSeen.insert l
  for l in relocNames do
    if !labelOff.contains l && !symbols.contains l && !undefSeen.contains l &&
        lay.gotSym != some l then
      extraUndef := extraUndef.push l
      undefSeen := undefSeen.insert l
  for l in extraUndef do syms := syms.push { name := l, bind := stbGlobal }
  -- The GOT symbol, unless the program declares it (its declaration, above, is reused).
  if let some g := lay.gotSym then
    if !undefSeen.contains g && !symbols.contains g then
      syms := syms.push { name := g, bind := stbGlobal }
  -- Symbol numbers: the null symbol is 0.
  let symIndex : Std.HashMap Target Nat := syms.zipIdx.foldl (init := {}) fun m (s, i) =>
    if s.type == sttSection then
      match secSyms[i]? with
      | some sn => m.insert (.sec sn) (i + 1)
      | none => m
    else if m.contains (.sym s.name) then m else m.insert (.sym s.name) (i + 1)
  let toRela (r : Reloc) : Except String Rela :=
    match symIndex[r.target]? with
    | some i => .ok { offset := r.offset, sym := i, type := r.type, addend := r.addend }
    | none => match r.target with
      | .sec s => .error s!"a relocation against the section {s}, which is not one a relocation may target (a program section, .note.GNU-stack, one of the machine's notes, a line information section or .eh_frame)"
      | .sym _ => .error s!"no symbol for the relocation target {repr r.target}"
  -- The sections.
  let mut out : Array Section := #[]
  for (ps, si) in lay.secs.zipIdx do
    let f := ps.flags
    out := out.push { name := ps.name, type := if f.nobits then shtNobits else shtProgbits,
                      flags := secFlags f, addralign := lay.aligns[si]?.getD 1,
                      entsize := if f.merge then f.entsize else 0,
                      data := lay.data[si]?.getD .empty, nobitsSize := size si }
    if !(secRelocs si).isEmpty then
      let rs ← (secRelocs si).mapM toRela
      out := out.push { name := ".rela" ++ ps.name, type := shtRela, flags := shfInfoLink,
                        addralign := 8, entsize := 24, link := symtabIdx,
                        info := secIndex ps.name, data := relaBytes rs }
  out := out.push { name := ".note.GNU-stack", type := shtProgbits }
  out := out ++ lay.notes
  for d in extra do
    out := out.push { name := d.name, type := d.type, flags := d.flags, addralign := d.addralign,
                      entsize := d.entsize, data := d.data }
    if !d.relocs.isEmpty then
      let rs ← d.relocs.mapM toRela
      out := out.push { name := ".rela" ++ d.name, type := shtRela, flags := shfInfoLink,
                        addralign := 8, entsize := 24, link := symtabIdx, info := secIndex d.name,
                        data := relaBytes (rs.qsort (·.offset < ·.offset)) }
  -- The indices the symbols and relocation sections use are the sections' positions.
  unless symtabIdx == out.size + 1 && index.toList.all fun (nm, i) => (out[i - 1]?.map (·.name)) == some nm do
    throw "internal error: section indices disagree with the section list"
  let (symBytes, strBytes) := symtabBytes syms
  -- `r_info`'s symbol index and `st_name` are 4 bytes.
  unless syms.size + 1 < 2 ^ 32 && strBytes.size < 2 ^ 32 do
    throw s!"{syms.size + 1} symbols and {strBytes.size} bytes of names: more than r_info's and st_name's 4 bytes hold"
  out := out.push { name := ".symtab", type := shtSymtab, addralign := 8, entsize := 24,
                    link := symtabIdx + 1, info := firstGlobal, data := symBytes }
  out := out.push { name := ".strtab", type := shtStrtab, data := strBytes }
  -- Section indices from `SHN_LORESERVE` (0xff00) up need ELF's extended numbering
  -- (`SHN_XINDEX`), which is not written: refuse such objects.
  unless out.size + 2 < 0xff00 do
    throw s!"{out.size + 2} sections: the object writer supports fewer than 65280 (no extended section numbering)"
  -- `sh_name` is 4 bytes: the section name table, every name NUL-terminated, must fit.
  unless (out.toList.map (·.name.utf8ByteSize + 1)).sum + 11 < 2 ^ 32 do
    throw "the section names are more than sh_name's 4 bytes hold"
  return serialize m.machine out

end VerifiedAsm.Elf
