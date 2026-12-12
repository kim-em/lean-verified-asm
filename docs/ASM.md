# The assembly program: a guide for backend authors

This document describes the types a compiler backend builds to target this library, and what
the library does with them. It is meant to be read instead of the Lean sources. The Lean
modules are:

| Module | Contents |
|---|---|
| `LeanX86Asm.Program.Basic` | `Arch`, sections, items, symbols, programs, data constructors |
| `LeanX86Asm.Program.Names` | name validity, quoting, local labels |
| `LeanX86Asm.Program.Print` | `Program.print`: GNU `as` AT&T source |
| `LeanX86Asm.Program.Check` | `Program.check`: structural errors |

Everything is in the `LeanX86Asm` namespace (names in `LeanX86Asm.Names`). Instructions,
registers, operands and constant expressions are Kraken's (`Instr`, `Operand`, `AddrExpr`,
`ConstExpr`, …, in the root namespace); this library does not define its own instruction
language.

## Overview

A program is a list of **sections** and a **symbol table**:

```lean
structure Program (A : Arch) where
  sections : List (Section A)
  symbols  : List Symbol
  files    : List String := []      -- `.file n "name"` entries, numbered from 1
```

Each section has a name and a list of **items**: instructions, labels, data, alignment, line
information and CFI. The symbol table says, for each symbol, its binding, visibility, type and
how (or whether) it is defined here. Labels and symbols are related by name: a symbol defined
here "at a label" is defined at the label item of the same name.

The intended pipeline is: build a `Program x86_64`, run `Program.check` (an empty list means
structurally well formed), then `Program.print` and assemble the text with GNU `as`. The
phase-safe API (`check` returning a `CheckedProgram`, consumed by `print`) and the JSON
encoding come in milestone 7.

## Architectures

```lean
structure Arch where
  Instr : Type                          -- real instructions
  Const : Type                          -- symbolic constants (instruction operands, data words)
  label : Kraken.Label → Const          -- the constant naming a label
  instrLabels : Instr → List Kraken.Label   -- labels an instruction refers to
  constLabels : Const → List Kraken.Label   -- labels a constant refers to
```

`x86_64` instantiates it with Kraken's `Instr` and `ConstExpr` (and their `usedLabels`). The
printer and checker are for `Program x86_64`. Later milestones add the encoder, features,
relocation kinds, code models and CFI register numbering to `Arch`; an AArch64 instance is a
late milestone.

## Sections

```lean
inductive SectionName where
  | text | data | rodata | rodataStr | rodataCst8 | rodataCst16 | bss | tdata | tbss
  | custom (name : String) (flags : SectionFlags)

structure SectionFlags where
  alloc : Bool := true     -- "a"
  write : Bool := false    -- "w"
  exec : Bool := false     -- "x": a code section
  merge : Bool := false    -- "M"
  strings : Bool := false  -- "S"
  tls : Bool := false      -- "T"
  entsize : Nat := 0       -- entry size of a mergeable section
  nobits : Bool := false   -- @nobits rather than @progbits
```

The standard sections have fixed flags; they are printed as:

| `SectionName` | Printed directive |
|---|---|
| `text` | `.section .text,"ax",@progbits` |
| `data` | `.section .data,"aw",@progbits` |
| `rodata` | `.section .rodata,"a",@progbits` |
| `rodataStr` | `.section .rodata.str1.1,"aMS",@progbits,1` |
| `rodataCst8` | `.section .rodata.cst8,"aM",@progbits,8` |
| `rodataCst16` | `.section .rodata.cst16,"aM",@progbits,16` |
| `bss` | `.section .bss,"aw",@nobits` |
| `tdata` | `.section .tdata,"awT",@progbits` |
| `tbss` | `.section .tbss,"awT",@nobits` |
| `custom n f` | `.section n,"<flags>",@progbits` or `@nobits`, plus `,<entsize>` when `merge` |

Custom flag letters are emitted in the order `a w x M S T`. Custom names are quoted unless they
consist of letters, digits, `_`, `.` and `-` only.

A program may contain the same section several times. The fragments are printed in order and
concatenate as in GNU `as`; alignment and offsets are those of the concatenation.

*Code sections* are those with `exec` (`.text` and custom `x` sections): only they may contain
instructions, `.loc` and CFI. *`@nobits` sections* (`.bss`, `.tbss`, custom `nobits`) contain
only zero fill, alignment and labels. *TLS sections* (`.tdata`, `.tbss`, custom `tls`) hold
thread-local objects.

## Items

```lean
inductive Item (A : Arch) where
  | kraken (d : Kraken.Directive A.Instr A.Const)  -- .instr, .label, .byteArray, .word
  | zero (n : Nat)
  | align (log2 : Nat)
  | loc (file line column : Nat)
  | cfi (c : CfiDirective)
```

| Item | Meaning | Printed as |
|---|---|---|
| `kraken (.instr i)` | an instruction | Kraken's AT&T printer, after a tab |
| `kraken (.label l)` | defines `l` at the current offset | `l:` (quoted if needed) |
| `kraken (.byteArray b)` | the bytes of `b`, exactly | `.ascii "…"` lines (64 bytes each) when at least half the bytes are printable ASCII, else `.byte 0x..` lines (16 each) |
| `kraken (.word n e)` | an `n`-byte data word with value `e` (1, 2, 4 or 8 bytes) | `.byte`/`.short`/`.long`/`.quad e` |
| `zero n` | `n` zero bytes | `.zero n` (nothing for `n = 0`) |
| `align k` | pad to a multiple of `2^k` | `.p2align k` in code (no-op fill chosen by `as`) and `@nobits` sections, `.p2align k,0` elsewhere |
| `loc f l c` | the following instructions come from line `l`, column `c` of file `f` | `.loc f l c` |
| `cfi c` | a call-frame directive | `.cfi_*` |

**String escaping.** Inside `.ascii` (and `.file`) strings, printable ASCII (0x20–0x7e) is
written as itself except `"` → `\"` and `\` → `\\`; every other byte is a three-digit octal
escape (`\000`–`\377`), so an escape followed by a digit is never ambiguous. Every byte value
round-trips (checked by the data oracle).

**Constant expressions in data words.** Labels are quoted when needed; `.int64` is decimal
(negative values in parentheses, `Int64.minValue` as `(-9223372036854775807-1)`);
`before_current_instruction` is `.`, the word's own address; `after_current_instruction` is
`(.+n)`, the address after the word; compound right operands of `+`/`-` are parenthesised, so
the printed expression has the structure of the AST.

**CFI.** `CfiDirective` has `startproc`, `endproc`, `defCfa reg off`, `defCfaRegister reg`,
`defCfaOffset off`, `offset reg off`, `restore reg`, `rememberState`, `restoreState`. Register
operands are DWARF register numbers, printed as numbers (`.cfi_offset 6, -16`). These will be
generated from frame descriptions (milestone 5).

### Data constructors

| Constructor | Item |
|---|---|
| `Item.int n v h` | `v` as `n` little-endian bytes. `h : intOk n v = true` (width 1/2/4/8 and `-2^(8n-1) ≤ v < 2^(8n)`), discharged by `decide` for literals |
| `Item.int? n v` | `some (Item.int n v _)`, or `none` when `intOk n v` fails |
| `Item.float32Bits b`, `Item.float64Bits b` | an IEEE binary32/binary64 bit pattern, little-endian |
| `Item.bytes b` | the bytes of `b`, exactly |
| `Item.cstring s` | the UTF-8 bytes of `s` followed by a NUL |
| `Item.symAbs n sym off` | absolute `sym + off` in `n` (4 or 8) bytes: `.long`/`.quad sym+off` |
| `Item.symPcRel32 sym off` | `sym + off - .` in 4 bytes, relative to the word itself |
| `Item.label l`, `Item.instr i` | a label, an instruction |

Integer items hold only bytes, so their range is enforced at construction (the proof
argument), not by the checker; there is no silently truncating constructor. `Item.leBytes n v`
is the underlying encoding (`v mod 2^(8n)`, little-endian).

Integers wider than 8 bytes (for `.rodata.cst16` entries) are written as `Item.bytes`.

## Symbols

```lean
inductive Binding    where | local | global | weak
inductive Visibility where | default | protected | hidden | internal
inductive SymType    where | function | object | tlsObject | notype

inductive SymSize where
  | bytes (n : Nat)               -- .size sym, n
  | untilLabel (endLabel : Label) -- .size sym, endLabel-sym

inductive Definition where
  | atLabel (size : SymSize) (log2Align : Nat := 0)
  | common (size align : Nat)     -- align in bytes, a power of two

structure Symbol where
  name : Kraken.Label
  binding : Binding := .global
  visibility : Visibility := .default
  type : SymType := .notype
  definition : Option Definition := none   -- none: referenced, defined elsewhere
```

* **Defined at a label** (`atLabel`): the symbol is the label item of the same name. Functions
  normally use `untilLabel` with a local end label placed after their last instruction (their
  encoded size is only known to the assembler); data uses `bytes n`. `log2Align` is the
  symbol's alignment; the label must be preceded by an `align` item at least as large (only
  labels, `.loc`, CFI and alignment items in between).
* **Common** (`common size align`): a tentative definition, `.comm name, size, align`; with
  local binding it is preceded by `.local name` and `as` allocates it in `.bss` (after the
  `.bss` contents, in symbol-table order). `.lcomm` is not used: on x86-64 ELF it takes no
  alignment. Common symbols have type `object`, have no label, and are not weak.
* **Undefined** (`none`): the object refers to it; binding global or weak. `as` omits a weak
  undefined symbol that nothing refers to (observed with GNU `as` 2.41).

`Symbol.definedHere s` is `s.definition.isSome`.

**What is printed.** Before the sections, for each symbol in table order: `.globl` (global) or
`.weak` (weak), or `.local` for a local common symbol; `.hidden`/`.protected`/`.internal` for
non-default visibility; and `.type name, @function|@object|@tls_object` for symbols defined
here whose type is not `notype`. After the sections: `.size` for every symbol defined at a
label and `.comm` for every common symbol. Local labels and undefined symbols never get
`.type` or `.size`. Symbols in TLS sections have ELF type `STT_TLS` whatever their declared
type, so the checker requires `tlsObject` there.

**Preemption.** `Symbol.preemptible cm s`: a reference to `s` may bind, at link or load time,
to a definition outside this object. A symbol defined here is preemptible only under `pic`,
with default visibility and non-local binding; an undefined symbol with default visibility is
preemptible under every code model.

## Names

* **Valid names** (`Names.validName`): non-empty, no ASCII control characters (U+0000–U+001F,
  U+007F). All other Unicode is allowed and emitted as UTF-8. (`as` accepts more inside quotes
  but warns that backslash escapes other than `\"` and `\\` may change meaning.)
* **Plain names** (`Names.isPlain`) are printed unquoted: an ASCII letter or `_` (or `.L`)
  followed by ASCII letters, digits, `_` and `.`. Every other valid name is printed in double
  quotes with `"` and `\` backslash-escaped (`Names.quote`), wherever it appears: label
  definitions, symbol directives, data words. Names starting with `.` other than `.L`, names
  containing `$` or `@`, and names starting with a digit are quoted.
* **Instruction operands.** Kraken's instruction printer writes labels raw, so an instruction
  may only refer to plain names; the checker rejects others (`quotedNameInInstr`). Data words
  may refer to any valid name. (Recorded as a Kraken gap in `docs/KRAKEN.md`.)
* **Local labels** start with `.L`. They are never symbols (symbols may not start with `.L`),
  so `as` keeps them out of the ELF symbol table (except that it may keep one that a relocation
  into a mergeable section refers to). Every label that is not a local label must be the label
  of a symbol defined at it.
* **Generating local labels.** `LabelGen.forFunction fn` starts the labels of the function with
  index `fn`; `g.fresh` returns `.L<fn>_<n>` and the advanced generator. Give each function a
  distinct index and labels never collide, between functions or with symbols. Labels
  `.L<digit>…` are reserved for `LabelGen`; program-wide labels generated by building blocks
  (constant pools, jump tables) use `.L<letter>…` prefixes documented with each block.
* Symbol names may not equal a section name of the program or a standard section name
  (`as` reserves those for section symbols).

## Printing

```lean
structure PrintOptions where
  cet : Bool := false     -- --cet
  shstk : Bool := false   -- declare shadow-stack compatibility (with cet only)

def Program.print (p : Program x86_64) (opts : PrintOptions := {}) : String
```

The output is, in order:

1. `.file n "name"` for each entry of `files`;
2. symbol declarations (see *Symbols*);
3. each section fragment: its `.section` directive, then its items;
4. `.size` and `.comm` directives;
5. `.section .note.GNU-stack,"",@progbits`, always, so the stack is never executable by
   default;
6. with `cet`: a `.note.gnu.property` section (`"a",@note`, 8-byte aligned) holding one
   `NT_GNU_PROPERTY_TYPE_0` note owned by `GNU` with the property
   `GNU_PROPERTY_X86_FEATURE_1_AND` (`0xc0000002`, 4 bytes, padded to 8) whose value is IBT
   (bit 0), plus SHSTK (bit 1) when `shstk` is set.

`shstk` is the caller's assertion that every function in the object is shadow-stack compatible.
The checker that establishes it is milestone 11 work; until then, set it only when that is
known by construction. Some `as` builds also add their own "x86 ISA used" property note to the
same section, so the object then holds two property notes.

The printer does not check the program; print only programs that `Program.check` accepts.

## Checking

`Program.check : Program x86_64 → List CheckError`, where

```lean
structure CheckError where
  pos : Pos          -- .section si | .item si ii | .symbol i  (indices from 0)
  kind : ErrorKind
```

returns every structural error, grouped by kind of check (sections, items, word ranges,
labels, symbols, references). `Program.wellFormed p` is `p.check.isEmpty`. A well-formed
program satisfies:

* **Sections.** Custom names are valid, differ from the standard names and from
  `.note.GNU-stack`, `.note.gnu.property`, `.symtab`, `.strtab`, `.shstrtab` and names starting
  with `.rela`, `.debug` or `.eh_frame` (`reservedSectionName`, `invalidSectionName`); all
  occurrences of a custom name have the same flags (`inconsistentSectionFlags`); `merge` exactly
  when `entsize > 0`, `strings` only with `merge`, `nobits` neither with `exec` nor with `merge`
  (`invalidSectionFlags`).
* **Items.** `@nobits` sections hold only zero fill, alignment and labels (`itemInNobits`).
  Instructions, `.loc` and CFI only in code sections (`instrOutsideCode`, `locOutsideCode`,
  `cfiOutsideCode`). Data words have 1, 2, 4 or 8 bytes (`badWordWidth`); a word whose value is
  a constant without labels or `.` fits its width (`wordOutOfRange`). Alignments are at most
  `2^16` (`maxLog2Align`; `alignTooLarge`). `.loc` names a file of `files` (`badLocFile`).
  In each section fragment, `.cfi_startproc` and `.cfi_endproc` alternate, starting with
  `startproc` and ending closed, with the other CFI directives between them (`cfiUnbalanced`).
* **Labels.** No label is defined twice in the program (`duplicateLabel`); a label that is not
  local is the label of a symbol defined at it (`labelNotSymbol`).
* **References.** Every label an instruction or data word refers to is defined in the program or
  is in the symbol table (`undefinedReference`); instruction references are plain names
  (`quotedNameInInstr`).
* **Symbols.** Valid (`invalidSymbolName`), unique (`duplicateSymbol`), not local labels
  (`localLabelSymbol`), not section names (`symbolIsSectionName`); local symbols are defined
  here (`localUndefined`) and have default visibility (`localVisibility`). A symbol defined at
  a label: the label exists (`missingLabel`); its type matches its section — `function` in a
  non-TLS code section, `tlsObject` exactly in TLS sections (`typeSectionMismatch`); its
  alignment is at most `2^16` and is established before the label (`symbolMisaligned`); an
  `untilLabel e` size names a label defined later in the same section (`badSizeLabel`). A
  common symbol has no label (`commonHasLabel`), is not weak (`weakCommon`), has type `object`
  (`commonNotObject`), and its alignment is a power of two of at most `2^16`
  (`badCommonAlign`).

The checker is decidable and executable; its correctness theorems are later work. It does not
check instruction encodability (the encoder's job) or the code-model rules (below).

## Observed `as` behaviour worth knowing

Found by the data oracle (`tests/data-oracle.sh`), GNU `as` 2.41:

* A PC-relative data word to a label in the *same* section (`.long sym-.`) is resolved by `as`,
  with no relocation, even when `sym` is global or weak. Under `pic` that is wrong for a
  preemptible `sym`; the code-model checker will have to rule it out.
* Absolute references to local symbols and labels are emitted against the section symbol
  plus an offset; references to global, weak, undefined and global common symbols are emitted
  against the symbol.
* Weak undefined symbols that nothing refers to are dropped from the symbol table.

## Code models

TODO (milestone 4, later work): `CodeModel` (`nonPic`, `pie`, `pic`, always the small
address-size model), how each reference kind is lowered under each model (direct,
PC-relative, `@GOTPCREL`, `@PLT`, TLS models), and the checker rules that enforce them.

## Link model

TODO (milestone 4, later work): the symbol table, GOT, PLT and TLS model, the meaning of each
relocation kind, the loader assumptions, and the lowering and range theorems.

## Frames

TODO (milestone 5): `FrameConfig`, `Frame.layout`, the red zone, `Frame.enter`/`Frame.leave`,
the frame invariant, CFI generation, the dynamic area and the stack protector.

## Building blocks, encoder, peephole, JSON

TODO (milestones 3, 5–11): each building block's contract, the instruction forms the encoder
accepts, the observation relation of the peephole pass, and the JSON program format.
