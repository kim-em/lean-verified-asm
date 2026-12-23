/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Names
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Printing programs as GNU `as` source

`Program.print` writes a program as GNU assembler source. The architecture supplies the
rendering of instructions, data words, code alignment and the property note (`Arch.printInstr`,
`printWord`, `printCodeAlign`, `featureAndNote`; for x86-64 see `X86Asm.Program.X86`); sections,
symbol attributes, raw data, zero fill, line information, CFI and `.note.GNU-stack` are printed
here for every architecture.

The output has this shape, in this order:

1. `.file n "name"` for each source file (numbered from 1);
2. the symbol declarations, in symbol-table order: `.globl`/`.weak` (or `.local` for a local
   common symbol), `.hidden`/`.protected`/`.internal`, and `.type` for each symbol defined here
   whose type is not `notype` (and for an undefined thread-local symbol, and, with
   `PrintOptions.typedImports`, an undefined function);
3. each section fragment, in order: a `.section` directive with the section's flags, type and
   entry size, then its items;
4. `.size` for each symbol defined at a label, and `.comm` for each common symbol no
   `Item.comm` places (a placed one's `.comm` is printed at its item, in its section);
5. `.section .note.GNU-stack,"",@progbits` (always);
6. with `featureAnd = some m`, the architecture's `.note.gnu.property` note holding its
   `*_FEATURE_1_AND` property with mask `m` (`noteLines`, from `Arch.featureAndNote`; for
   x86-64, IBT is bit 0 and SHSTK bit 1). An architecture that declares no property prints
   none.

With `PrintOptions.declsAtUse`, step 2 is spread over the sections instead: each symbol's
declarations are printed at the first item that mentions it, as compilers place them:
immediately before it when it is the symbol's label or `.comm` item (the definition),
immediately after it when it is an instruction or data word referring to the symbol. Those of symbols no item mentions are
printed after the sections, before step 4, in symbol-table order. GNU `as` creates symbols in
source order, so this moves symbols relative to the section symbols (and to the symbols `as`
creates itself, such as `_GLOBAL_OFFSET_TABLE_` for a `@GOTPCREL` reference) in its symbol
table. A declaration after a use gives each symbol the same attributes as one before it (as
`tests/json/run.py` checks on every fixture).

The printer does not check the program; it is faithful on programs `Program.check` accepts.
-/

@[expose] public section

namespace VerifiedAsm

open Names

/-- Printer options. -/
structure PrintOptions where
  /-- The mask of the architecture's `*_FEATURE_1_AND` property to declare in a
  `.note.gnu.property` note (`VerifiedAsm.Property`), or `none` for no note. The type comes from
  the architecture (`Arch.featureAndNote`), so a mask is the architecture's to interpret. The
  interfaces set it from the target and their checks (x86-64's `print`: IBT under `--cet`, and
  SHSTK when `Hardening.shstkCompatible` holds). -/
  featureAnd : Option UInt32 := none
  /-- Print each symbol's declarations (`.globl`, `.hidden`, `.type`, …) at the first item that
  mentions it (before its label, after a reference), instead of all before the first section
  (see the module documentation). The symbols' attributes are the same either way; only their order in `as`'s
  symbol table differs. -/
  declsAtUse : Bool := false
  /-- Declare the type of each undefined `function` symbol (`.type f, @function`), so that `as`
  writes the import as `STT_FUNC` rather than `STT_NOTYPE`. Set by x86-64's `print` for
  `Target.assumeCanonicalPlt`: `ld` gives a function a canonical PLT entry only when the
  reference's symbol, or the provider's, is `STT_FUNC` (`docs/ASM-x86_64.md`, "Canonical PLT
  entries"). -/
  typedImports : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Print

/-- Two-digit octal escapes would be ambiguous before a digit, so every escape has three. -/
def octal3 (n : Nat) : String :=
  "\\" ++ String.ofList [Char.ofNat (48 + n / 64 % 8), Char.ofNat (48 + n / 8 % 8),
    Char.ofNat (48 + n % 8)]

/-- One byte inside a GNU `as` string literal: printable ASCII as itself, except `"` and `\`
(backslash-escaped), and every other byte as a three-digit octal escape. -/
def escapeByte (b : UInt8) : String :=
  if b == 0x22 then "\\\""
  else if b == 0x5c then "\\\\"
  else if 0x20 ≤ b && b < 0x7f then String.singleton (Char.ofNat b.toNat)
  else octal3 b.toNat

/-- A GNU `as` string literal holding exactly `bs`. -/
def stringLit (bs : List UInt8) : String :=
  "\"" ++ String.join (bs.map escapeByte) ++ "\""

/-- Splits a list into chunks of `n > 0` elements. -/
def chunks {α} (n : Nat) (l : List α) : List (List α) :=
  if n = 0 then [l] else go n l (l.length + 1)
where
  go (n : Nat) (l : List α) : Nat → List (List α)
    | 0 => []
    | fuel + 1 => if l.isEmpty then [] else l.take n :: go n (l.drop n) fuel

/-- Printable ASCII. -/
def isPrintable (b : UInt8) : Bool := 0x20 ≤ b && b < 0x7f

/-- Hexadecimal byte, `0x..`. -/
def hexByte (b : UInt8) : String :=
  let d (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  "0x" ++ String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- A natural number in decimal, as `toString` writes it (tested). Defined here, by fuel, so
that proofs about printed text reduce it (`toString`'s definition is not exposed to them). -/
def decimal (n : Nat) : String := String.ofList (go n n [])
where
  /-- The digits of `n` before `acc`, with `fuel ≥` the number of digits after the first. -/
  go (n fuel : Nat) (acc : List Char) : List Char :=
    let acc := Char.ofNat (48 + n % 10) :: acc
    match fuel with
    | 0 => acc
    | fuel + 1 => if n < 10 then acc else go (n / 10) fuel acc

/-- A 32-bit word in hexadecimal, `0x` and eight lowercase digits. -/
def hexWord (n : Nat) : String :=
  let d (k : Nat) := Char.ofNat (if k < 10 then 48 + k else 87 + k)
  "0x" ++ String.ofList ((List.range 8).reverse.map fun j => d (n / 16 ^ j % 16))

/-- Raw bytes: as `.ascii` lines (64 bytes each) when at least half the bytes are printable,
otherwise as `.byte` lines (16 bytes each). Either form reproduces the bytes exactly. -/
def byteLines (b : ByteArray) : List String :=
  let bs := b.toList
  if bs.isEmpty then []
  else if 2 * (bs.filter isPrintable).length ≥ bs.length then
    (chunks 64 bs).map fun c => "\t.ascii " ++ stringLit c
  else
    (chunks 16 bs).map fun c => "\t.byte " ++ ", ".intercalate (c.map hexByte)

/-- An `Int64` literal. The most negative value is written as an expression, since its
magnitude is not a 64-bit literal. -/
def int64Lit (i : Int64) : String :=
  if i == Int64.minValue then "(-9223372036854775807-1)"
  else if i < 0 then s!"({i})" else toString i

/-- The flag string of a `.section` directive. -/
def flagString (f : SectionFlags) : String :=
  (if f.alloc then "a" else "") ++ (if f.write then "w" else "") ++ (if f.exec then "x" else "") ++
  (if f.merge then "M" else "") ++ (if f.strings then "S" else "") ++ (if f.tls then "T" else "")

/-- The `.section` directive for a section. -/
def sectionDirective (s : SectionName) : String :=
  let f := s.flags
  let ty := if f.nobits then "@nobits" else "@progbits"
  let ent := if f.merge then s!",{f.entsize}" else ""
  s!"\t.section {quoteSection s.name},\"{flagString f}\",{ty}{ent}"

/-- A `.cfi_*` directive. -/
def cfi : CfiDirective → String
  | .startproc => "\t.cfi_startproc"
  | .endproc => "\t.cfi_endproc"
  | .defCfa r o => s!"\t.cfi_def_cfa {r}, {o}"
  | .defCfaRegister r => s!"\t.cfi_def_cfa_register {r}"
  | .defCfaOffset o => s!"\t.cfi_def_cfa_offset {o}"
  | .offset r o => s!"\t.cfi_offset {r}, {o}"
  | .restore r => s!"\t.cfi_restore {r}"
  | .rememberState => "\t.cfi_remember_state"
  | .restoreState => "\t.cfi_restore_state"
  | .negateRaState => "\t.cfi_negate_ra_state"
  | .adjustCfaOffset d => s!"\t.cfi_adjust_cfa_offset {d}"
  | .relOffset r o => s!"\t.cfi_rel_offset {r}, {o}"

/-- A comment line: a tab (so that a text starting with a number is not read as a line marker
`# 5 "file"`, which `as` recognises only at the start of a line), the architecture's comment
prefix, and the text after a space. -/
def comment (pfx text : String) : String :=
  "\t" ++ pfx ++ (if text.isEmpty then "" else " " ++ text)

/-- The lines of one item of a section `s`. A `.comm` item (`Item.comm l`) prints `comm l`:
`Program.print` passes the `.comm` directive of `l`, which needs the symbol's size and
alignment from the symbol table. -/
def item {A : Arch} (s : SectionName) (it : Item A)
    (comm : Kraken.Label → List String := fun _ => []) : List String :=
  match it with
  | .kraken (.instr i) => ["\t" ++ A.printInstr i]
  | .kraken (.label l) => [quote l ++ ":"]
  | .kraken (.byteArray b) => byteLines b
  | .kraken (.word n e) => ["\t" ++ A.printWord n e]
  | .zero 0 => []
  | .zero n => [s!"\t.zero {n}"]
  -- In code sections the architecture pads with no-ops; in `@nobits` sections there is nothing
  -- to fill.
  | .align k .explicit => if s.isCode then (A.printCodeAlign k).map ("\t" ++ ·)
      else [if s.isNobits then s!"\t.p2align {k}" else s!"\t.p2align {k},0"]
  -- The assembler chooses the fill: its own no-ops in code, zeros elsewhere.
  | .align k .assembler => [s!"\t.p2align {k}"]
  | .loc f l c => [s!"\t.loc {f} {l} {c}"]
  | .cfi c => [cfi c]
  | .comment t => [comment A.commentPrefix t]
  | .comm l => comm l
  | .tlsdescCall l => [s!"\t.tlsdesccall {quote l}"]

/-- The lines of a section fragment (`comm` as for `item`). -/
def «section» {A : Arch} (s : Section A) (comm : Kraken.Label → List String := fun _ => []) :
    List String :=
  sectionDirective s.name :: s.items.flatMap (item s.name · comm)

/-- Declarations preceding the sections. -/
def symbolDecls (s : Symbol) (typedImports : Bool := false) : List String :=
  let n := quote s.name
  let bind := match s.binding, s.definition with
    | .global, _ => [s!"\t.globl {n}"]
    | .weak, _ => [s!"\t.weak {n}"]
    | .local, some (.common _ _) => [s!"\t.local {n}"]
    | .local, _ => []
  let vis := match s.visibility with
    | .default => []
    | .protected => [s!"\t.protected {n}"]
    | .hidden => [s!"\t.hidden {n}"]
    | .internal => [s!"\t.internal {n}"]
  -- An undefined symbol's type is only declared when it is TLS (part of how it is accessed),
  -- or a function with `typedImports`; otherwise it stays `NOTYPE`, as compilers emit it.
  let ty := match s.definition, s.type with
    | none, .tlsObject => [s!"\t.type {n}, @tls_object"]
    | none, .function => if typedImports then [s!"\t.type {n}, @function"] else []
    | none, _ | _, .notype => []
    | some _, .function => [s!"\t.type {n}, @function"]
    | some _, .object => [s!"\t.type {n}, @object"]
    | some _, .tlsObject => [s!"\t.type {n}, @tls_object"]
  bind ++ vis ++ ty

/-- Definitions following the sections: sizes and common symbols. -/
def symbolDefs (s : Symbol) : List String :=
  let n := quote s.name
  match s.definition with
  | none => []
  | some (.atLabel (.bytes k) _) => [s!"\t.size {n}, {k}"]
  | some (.atLabel (.untilLabel e) _) => [s!"\t.size {n}, {quote e}-{n}"]
  | some (.common size align) => [s!"\t.comm {n}, {size}, {align}"]

/-- The names an item mentions, in order: the label it defines, the common symbol a `.comm`
item defines, the symbol a TLS-descriptor call marker names, or the names an instruction or a
data word refers to (`Arch.instrRefs`, the labels of `Arch.wordShape`). -/
def mentions {A : Arch} : Item A → List Kraken.Label
  | .kraken (.label l) => [l]
  | .comm l | .tlsdescCall l => [l]
  | .kraken (.instr i) => A.instrRefs i
  | .kraken (.word n e) => match A.wordShape n e with
    | some (.abs l _) | some (.pcRel l _) | some (.modified _ _ l _) => [l]
    | some (.diff a b) => [a, b]
    | some (.constant _) | none => []
  | _ => []

/-- The symbol table by name (the first entry of each name). -/
def symbolTable {A : Arch} (p : Program A) : Std.HashMap Kraken.Label Symbol :=
  p.symbols.foldl (fun m s => if m.contains s.name then m else m.insert s.name s) {}

/-- The `.comm` directive of a common symbol of the table, for `Item.comm` (nothing for another
name, which the checker refuses: `commNotCommon`). -/
def commLine (table : Std.HashMap Kraken.Label Symbol) (l : Kraken.Label) : List String :=
  match table[l]? with
  | some sym => if sym.isCommon then symbolDefs sym else []
  | none => []

/-- The sections with each symbol's declarations at the first item mentioning it (immediately
before it when it defines the symbol: its label or its `.comm` item; immediately after it
otherwise), followed by the declarations of the symbols no item mentions, in symbol-table order
(`PrintOptions.declsAtUse`). -/
def sectionsDeclsAtUse {A : Arch} (p : Program A) (typedImports : Bool := false) :
    List String := Id.run do
  let table := symbolTable p
  let mut done : Std.HashSet Kraken.Label := {}
  let mut out : Array String := #[]
  for s in p.sections do
    out := out.push (sectionDirective s.name)
    for it in s.items do
      let mut decls : Array String := #[]
      for l in mentions it do
        if !done.contains l then
          if let some sym := table[l]? then
            decls := decls ++ (symbolDecls sym typedImports).toArray
            done := done.insert l
      -- At its definition (the label, or the `.comm`), the declarations come first; at a
      -- reference, after it.
      let lines := (item s.name it (commLine table)).toArray
      out := match it with
        | .kraken (.label _) | .comm _ => out ++ decls ++ lines
        | _ => out ++ lines ++ decls
  for sym in p.symbols do
    if !done.contains sym.name then
      out := out ++ (symbolDecls sym typedImports).toArray
      done := done.insert sym.name
  return out.toList

/-- **A comment is one line**: for a text `commentOk` accepts, and a comment prefix without a
line break, the comment item prints as a single line with no line feed or carriage return in
it, so it ends where the printer ends the line, and nothing in it is read as assembly. -/
theorem item_comment {A : Arch} (s : SectionName) (t : String) (ht : commentOk t = true)
    (hp : ∀ c ∈ A.commentPrefix.toList, c ≠ '\n' ∧ c ≠ '\r') :
    ∃ l, item s (Item.comment t : Item A) = [l] ∧ ∀ c ∈ l.toList, c ≠ '\n' ∧ c ≠ '\r' := by
  refine ⟨_, rfl, ?_⟩
  have ht' : ∀ c ∈ t.toList, c ≠ '\n' ∧ c ≠ '\r' := by
    intro c hc
    have := List.all_eq_true.mp ht c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    constructor <;> (intro h; subst h; simp at this)
  have tab : ∀ c ∈ "\t".toList, c ≠ '\n' ∧ c ≠ '\r' := by decide
  have sp : ∀ c ∈ " ".toList, c ≠ '\n' ∧ c ≠ '\r' := by decide
  have em : ∀ c ∈ "".toList, c ≠ '\n' ∧ c ≠ '\r' := by decide
  simp only [comment, String.toList_append, List.forall_mem_append]
  refine ⟨⟨tab, hp⟩, ?_⟩
  split
  · exact em
  · simp only [String.toList_append, List.forall_mem_append]; exact ⟨sp, ht'⟩

/-- The property note's lines: the architecture's note for the mask `opts.featureAnd`, if any
(and if the architecture declares a property). -/
def noteLines (A : Arch) (opts : PrintOptions) : List String :=
  match opts.featureAnd, A.featureAndNote with
  | some m, some n => n.print ⟨n.prType, m⟩
  | _, _ => []

/-- No mask, no note. -/
theorem noteLines_none (A : Arch) (opts : PrintOptions) :
    noteLines A { opts with featureAnd := none } = [] := rfl

end Print

/-- The program as GNU `as` AT&T source (see the module documentation for the layout). -/
def Program.print {A : Arch} (p : Program A) (opts : PrintOptions := {}) : String :=
  let files := p.files.zipIdx.map fun (f, i) => s!"\t.file {i + 1} {Print.stringLit f.toUTF8.toList}"
  let table := Print.symbolTable p
  let body := if opts.declsAtUse then Print.sectionsDeclsAtUse p opts.typedImports
    else p.symbols.flatMap (Print.symbolDecls · opts.typedImports) ++ p.sections.flatMap (Print.section · (Print.commLine table))
  -- The common symbols an `Item.comm` places have their `.comm` there.
  let placed : Std.HashSet Kraken.Label := p.sections.foldl (init := {}) fun acc s =>
    s.items.foldl (init := acc) fun acc it => match it with
      | .comm l => acc.insert l
      | _ => acc
  let defs := p.symbols.flatMap fun s =>
    if s.isCommon && placed.contains s.name then [] else Print.symbolDefs s
  let lines := files ++ body ++ defs ++ ["\t.section .note.GNU-stack,\"\",@progbits"] ++
    Print.noteLines A opts
  String.join (lines.map (· ++ "\n"))

end VerifiedAsm
