# The assembly program: a guide for backend authors

This document describes the types a compiler backend builds to target this library, and what
the library does with them. It is meant to be read instead of the Lean sources. The Lean
modules are:

| Module | Contents |
|---|---|
| `LeanX86Asm.Program.Basic` | `Arch`, sections, items, symbols, programs, data constructors |
| `LeanX86Asm.Program.Names` | name validity, quoting, local labels |
| `LeanX86Asm.Program.Print` | `Program.print`: GNU `as` source (architecture-neutral) |
| `LeanX86Asm.Program.X86` | `x86_64 : Arch`: AT&T rendering, operand-form checks, modifier data words |
| `LeanX86Asm.Program.Check` | `Program.check`: structural errors (architecture-neutral) |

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
  Instr : Type                              -- real instructions
  Const : Type                              -- symbolic constants (operands, data words)
  label : Kraken.Label → Const              -- the constant naming a label
  instrRefs : Instr → List Kraken.Label     -- every name an instruction refers to
  instrModRefs : Instr → List (Kraken.Label × Bool)  -- names under a modifier, and whether it is TLS
  instrPltRefs : Instr → List (Kraken.Label × Bool)  -- names under `@PLT`, and whether in a direct `jmp`
  instrPlainRefs : Instr → List Kraken.Label  -- plain references, one per occurrence (no modifier, no difference)
  instrDiffs : Instr → List (Kraken.Label × Kraken.Label)  -- label differences `a - b` in operands
  maxInstrSize : Nat                        -- bound on an instruction's length (15 on x86-64)
  instrIssues : Instr → List FormIssue      -- why printInstr would be unfaithful (empty: fine)
  wordShape : Nat → Const → Option WordShape  -- what a data word is (none: unsupported)
  printInstr : Instr → String
  printWord : Nat → Const → String          -- `.long e`, …
  printCodeAlign : Nat → List String        -- align code, padding with no-ops only (no jumps)
  cfiOffsetAlign : Nat                      -- CFI offsets `as` factors are multiples of this
  cetNote : List String                     -- the control-flow-protection note (`--cet`)
```

The printer and checker are generic over `Arch`: sections, symbols, raw data, zero fill,
alignment, line information and CFI are emitted and checked the same way for every
architecture, and the architecture supplies instruction and data-word rendering and checks
through these hooks. `x86_64` (module `X86`) instantiates it with Kraken's `Instr` and
`ConstExpr`; see *x86-64 instruction and data forms*. Later milestones add the encoder,
features, relocation kinds, code models and CFI register numbering; an AArch64 instance is a
late milestone.

`WordShape` is `constant v`, `abs sym a` (`sym + a`), `pcRel sym a` (`sym + a - .`), `diff a b`
(`a - b`, both in one section) or `modified m sym a` (`sym@m + a`).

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
| `kraken (.instr i)` | an instruction | `Arch.printInstr` (x86-64: Kraken's AT&T printer), after a tab |
| `kraken (.label l)` | defines `l` at the current offset | `l:` (quoted if needed) |
| `kraken (.byteArray b)` | the bytes of `b`, exactly | `.ascii "…"` lines (64 bytes each) when at least half the bytes are printable ASCII, else `.byte 0x..` lines (16 each) |
| `kraken (.word n e)` | an `n`-byte data word with value `e` (1, 2, 4 or 8 bytes) | `Arch.printWord`: `.byte`/`.short`/`.long`/`.quad e` |
| `zero n` | `n` zero bytes | `.zero n` (nothing for `n = 0`) |
| `align k` | pad to a multiple of `2^k` | in code, `Arch.printCodeAlign k` (x86-64: `.p2align 1, 0x90`, `.p2alignw 2, 0x9066`, `.p2alignl k, 0x00401f0f`, as far as `k` needs: at most one `nop`, at most one `xchg %ax, %ax`, then 4-byte `nopl 0(%rax)`; never `as`'s own fill, which jumps over large paddings); `.p2align k` in `@nobits` sections; `.p2align k,0` elsewhere |
| `loc f l c` | the following instructions come from line `l`, column `c` of file `f` | `.loc f l c` |
| `cfi c` | a call-frame directive | `.cfi_*` |

**String escaping.** Inside `.ascii` (and `.file`) strings, printable ASCII (0x20–0x7e) is
written as itself except `"` → `\"` and `\` → `\\`; every other byte is a three-digit octal
escape (`\000`–`\377`), so an escape followed by a digit is never ambiguous. Every byte value
round-trips (checked by the data oracle).

**Constant expressions in data words** (x86-64). Labels are quoted when needed; modified
symbols are `sym@m`; `.int64` is decimal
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
| `Item.symModified n m sym off` | `sym@m + off`: for `@GOTPCREL`, `@gottpoff`, `@tlsgd`, `@tlsld` a 4-byte word relative to itself (`.long sym@GOTPCREL+off`); for `@tpoff`, `@dtpoff` an absolute `n`-byte (4 or 8) word. `@PLT` is not supported in data |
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
  labels, `.loc`, CFI, empty zero fill and alignment items in between; the checker carries
  this alignment forward in one pass).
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
here whose type is not `notype`, and for undefined `tlsObject` symbols (imports), which are
then `STT_TLS` in the object as the TLS relocations against them require. After the sections:
`.size` for every symbol defined at a label and `.comm` for every common symbol. Local labels
never get `.type` or `.size`; other undefined symbols get neither and are `NOTYPE`. Symbols in TLS sections have ELF type `STT_TLS` whatever their declared
type, so the checker requires `tlsObject` there.

**Preemption.** `Symbol.preemptible cm s`: a reference to `s` may bind, at link or load time,
to a definition outside this object. A symbol defined here is preemptible only under `pic`,
with default visibility and non-local binding; an undefined symbol with default visibility is
preemptible under every code model.

## Names

* **Valid names** (`Names.validName`): non-empty, no ASCII control characters (U+0000–U+001F,
  U+007F), no `@`. All other Unicode is allowed and emitted as UTF-8. (`as` accepts more inside
  quotes but warns that backslash escapes other than `\"` and `\\` may change meaning; and it
  reads `@GOTPCREL` etc. as relocation suffixes even inside quoted names, and `@VERSION` as a
  symbol version.) Every label, symbol and custom section name must be valid.
* **Plain names** (`Names.isPlain`) are printed unquoted: an ASCII letter or `_` (or `.L`)
  followed by ASCII letters, digits, `_` and `.`. Every other valid name is printed in double
  quotes with `"` and `\` backslash-escaped (`Names.quote`), wherever it appears: label
  definitions, symbol directives, data words. Names starting with `.` other than `.L`, names
  containing `$`, and names starting with a digit are quoted.
* **Instruction operands.** Kraken's instruction printer writes labels raw, so an instruction
  may only refer to plain names; the checker rejects others (`quotedNameInInstr`). Data words
  may refer to any valid name, except under a relocation modifier, where `as` misparses some
  quoted names (with `,`, `;` or `"`), so only plain names are accepted
  (`quotedNameUnderModifier`). The instruction restriction is lifted when Kraken gap 1
  (quoting, `docs/KRAKEN.md`) is fixed.
* **Local labels** start with `.L`. They are never symbols (symbols may not start with `.L`),
  so `as` keeps them out of the ELF symbol table (except that it may keep one that a relocation
  into a mergeable section refers to). Every label that is not a local label must be the label
  of a symbol defined at it.
* **Generating local labels.** `LabelGen.forFunction fn` starts the labels of the function with
  index `fn`; `g.fresh` returns `.L<fn>_<n>` and the advanced generator. Give each function a
  distinct index and labels never collide, between functions or with symbols. Labels
  `.L<digit>…` are reserved for `LabelGen`; program-wide labels generated by building blocks
  (constant pools, jump tables) use `.L<letter>…` prefixes documented with each block.
* Symbol names and labels (local ones included) may not equal a section name of the program or
  a standard section name (`as` puts section names in the same namespace).

## Printing

```lean
structure PrintOptions where
  cet : Bool := false     -- --cet: emit Arch.cetNote

def Program.print {A : Arch} (p : Program A) (opts : PrintOptions := {}) : String
```

The output is, in order:

1. `.file n "name"` for each entry of `files`;
2. symbol declarations (see *Symbols*);
3. each section fragment: its `.section` directive, then its items;
4. `.size` and `.comm` directives;
5. `.section .note.GNU-stack,"",@progbits`, always, so the stack is never executable by
   default;
6. with `cet`, `Arch.cetNote`; for x86-64 a `.note.gnu.property` section (`"a",@note`, 8-byte
   aligned) holding one `NT_GNU_PROPERTY_TYPE_0` note owned by `GNU` with the property
   `GNU_PROPERTY_X86_FEATURE_1_AND` (`0xc0000002`, 4 bytes, padded to 8) whose value is IBT
   (bit 0).

SHSTK (bit 1) is never declared: the plan requires the checker to establish that every function
is shadow-stack compatible, and that check is milestone 11 work. Some `as` builds also add their
own "x86 ISA used" property note to the same section, so the object then holds two property
notes.

The printer does not check the program; it is faithful on programs `Program.check` accepts.

## Checking

`Program.check : Program A → List CheckError`, where

```lean
structure CheckError where
  pos : Pos          -- .section si | .item si ii | .symbol i | .file i  (indices from 0)
  kind : ErrorKind
```

returns every structural error, grouped by kind of check (sections, items, labels, symbols,
references, files). `Program.wellFormed p` is `p.check.isEmpty`. A well-formed program
satisfies:

* **Sections.** Custom names are valid (`invalidSectionName`) and not reserved
  (`reservedSectionName`): not a standard name, and not starting with a prefix `as` or the
  linker treat specially (`.note`, `.init`, `.fini`, `.preinit`, `.ctors`, `.dtors`, `.debug`,
  `.zdebug`, `.line`, `.stab`, `.eh_frame`, `.gcc_except_table`, `.rel`, `.gnu`, `.symtab`,
  `.strtab`, `.shstrtab`, `.dyn`, `.got`, `.plt`, `.interp`, `.hash`, `.comment`, `.group`,
  `.lbss`, `.ldata`, `.lrodata`, `.sbss`, `.sdata`, `.tm_clone_table`, `.jcr`, `.data1`,
  `.rodata1`, `.persistent`, `.noinit`, `.ctf`, `.sframe`, `.ltext`). The manual gives no list
  of the names `as` treats specially; this one comes from the ELF special sections and from
  probing GNU `as` 2.41 with about 150 candidate names and their `.x`/`x`/`_x`/`-x` variants
  under `"a"`, `"aw"`, `"ax"` and `@nobits`, keeping every name whose type or flags changed or
  which warned (for example `.persistent…` becomes writable and `.ctf` warns). A name in a standard family — `.text.…`, `.data.…`, `.rodata.…`, `.bss.…`,
  `.tdata.…`, `.tbss.…`, to which `as` gives implied flags and types — has exactly that
  family's flags, except that `.rodata.…` may add merge flags (`sectionFamilyFlags`). All
  occurrences of a custom name have the same flags (`inconsistentSectionFlags`); `merge` exactly
  when `entsize > 0`, `entsize < 2^31` (`as` warns at `2^31` and silently writes `1` for larger
  values), `strings` only with `merge`, `merge` not with `exec` (alignment padding must be
  zero), `nobits` neither with `exec` nor with `merge` (`invalidSectionFlags`).
* **Mergeable sections** (`mergeContents`): only bytes, zero fill, labels and alignments that
  divide the entry size; each fragment, counting the zero padding of its alignments, is a whole
  number of entries; labels are at entry boundaries; in string sections a non-empty fragment
  ends with an all-zero entry. (Otherwise `as` pads silently or the linker merges across
  entries.) The check tracks only the length of the trailing zero run, so it costs nothing per
  zero byte.
* **Items.** `@nobits` sections hold only zero fill, alignment and labels (`itemInNobits`).
  Instructions only in code sections (`instrOutsideCode`); `.loc` only in allocated code
  sections (`locOutsideCode`), and consumed there: `as` attaches a pending `.loc` to the next
  instruction in program order, across section switches, so that instruction is in an allocated
  code section too (`locConsumedOutsideCode`). Every `.loc` is consumed by an instruction
  (`locNotConsumed`): a `.loc` after the last instruction is dropped silently, and a second
  `.loc` before the next instruction makes `as` emit the pending row at the second directive's
  address, which padding or a section switch in between moves away from any instruction (two
  consecutive `.loc`s are rejected too, though their rows share the instruction's address);
  naming a file of `files` (`badLocFile`), with line from 1 and below `2^31`
  and column below `2^32` (`badLocLine`; `as` silently emits no row for line 0, even in
  allocated code, reads lines as signed and truncates columns);
  CFI only in code sections (`cfiOutsideCode`). Alignments are at most `2^16` (`maxLog2Align`;
  `alignTooLarge`); `.zero` counts are below `2^63` (`zeroTooLarge`; `as` reads larger counts
  as negative and ignores them). In each
  section fragment, `.cfi_startproc` and `.cfi_endproc` alternate, starting with `startproc`
  and ending closed, with the other CFI directives between them (`cfiUnbalanced`);
  `.cfi_restore_state` needs an earlier `.cfi_remember_state` in the same procedure
  (`cfiRestoreWithoutRemember`). CFI register numbers are below `2^16` (`badCfiRegister`) and
  offsets in `[-2^31, 2^31)`; `.cfi_offset` offsets, and negative `.cfi_def_cfa` and
  `.cfi_def_cfa_offset` offsets, are multiples of `Arch.cfiOffsetAlign` (8 on x86-64;
  `badCfiOffset`; `as` factors them by the data alignment and rounds silently).
* **Instructions.** `Arch.instrIssues` is empty (`form issue`; see *x86-64 instruction and data
  forms*); in a label difference `a - b` in an operand (`Arch.instrDiffs`) both labels are
  defined in the same section (`diffSections`). Whether a value fits its operand field is
  encodability, the encoder's check.
* **Data words.** `Arch.wordShape` accepts them (`form .wordShape`); a constant fits the width
  (`wordOutOfRange`); in `a - b` both labels are defined in the same section (`diffSections`).
  A word that `as` resolves itself — `a - b`, or `l + a - .` with `l` defined in the word's own
  section — of fewer than 8 bytes must fit whatever the layout (`wordMayOverflow`): the size
  bound of the section holding the labels (for `a - b`, wherever the word is) (`Check.sectionBounds`: instructions count `Arch.maxInstrSize`, alignments
  `2^k - 1`, data its size, summed over the section's fragments), plus `|a|`, is below
  `2^(8·width - 1)`.
* **Reserved names** (`reservedName`): `_GLOBAL_OFFSET_TABLE_` is no label, symbol or
  reference (`as` turns any reference to it into a GOT-relative relocation, quoted or not).
* **Labels.** Valid (`invalidLabelName`), defined at most once in the program
  (`duplicateLabel`), not a section name (`labelIsSectionName`); a label that is not local is
  the label of a symbol defined at it (`labelNotSymbol`).
* **References.** Every name an instruction or data word refers to is defined in the program or
  is in the symbol table (`undefinedReference`); instruction references are plain names
  (`quotedNameInInstr`); a name under a relocation modifier is a symbol-table entry
  (`modifierNotSymbol`) with a plain name (`quotedNameUnderModifier`), of type `tlsObject`
  exactly when the modifier is a TLS one — `@tpoff`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@dtpoff`
  (`modifierSymbolType`; `as` rejects TLS access to other symbols). A name under `@PLT` is a
  global or weak symbol (`pltTarget`): for a local symbol `as` emits a section-relative
  `R_X86_64_PC32` (or resolves it). For global and weak symbols `as` keeps `R_X86_64_PLT32` in
  every form (`call`, `(%rip)` operands, indirect jumps, any visibility) except one, which is
  also `pltTarget`: a direct `jmp h@PLT` to a global, non-weak `h` of hidden, protected or
  internal visibility defined in the jump's own section (any fragment of it), which `as`
  resolves. A thread-local name (a label in a TLS
  section, or a `tlsObject` symbol) is referred to only under a TLS modifier or in a label
  difference (`plainTlsReference`; `as` accepts `.quad t` and `movq $t, %rax`, which have no
  meaning for a per-thread address). Each operand is classified on its own
  (`Arch.instrPlainRefs`): in `movq $t@tpoff, t(%rax)` the displacement is a plain reference
  (`as` makes it an ordinary `R_X86_64_32S`), whatever the immediate says.
* **Symbols.** Valid (`invalidSymbolName`), unique (`duplicateSymbol`), not local labels
  (`localLabelSymbol`), not section names (`symbolIsSectionName`); local symbols are defined
  here (`localUndefined`) and have default visibility (`localVisibility`). A symbol defined at
  a label: the label exists (`missingLabel`); its type matches its section — `function` in a
  non-TLS code section, `tlsObject` exactly in TLS sections (`typeSectionMismatch`); its
  alignment is at most `2^16` and is established before the label (`symbolMisaligned`); a
  `bytes n` size has `n < 2^64` (`sizeTooLarge`); an `untilLabel e` size names a label defined
  later in the same section (`badSizeLabel`). A common symbol has no label (`commonHasLabel`), is
  not weak (`weakCommon`), has type `object` (`commonNotObject`), a size below `2^64`, or
  `2^63` if local (it is then allocated in `.bss`, whose size `as` reads as signed;
  `sizeTooLarge`), and an alignment that is a power of two of at most `2^16`
  (`badCommonAlign`).
* **Files.** File names are non-empty and do not end in `/` (an empty basename ends the DWARF
  file table, losing every later file) and contain no NUL (`as` rejects it in `.file`)
  (`badFileName`).

The checker is decidable and executable; its correctness theorems are later work. It does not
check instruction encodability (the encoder's job) or the code-model rules (below).

**Guarantee and known limits.** For a program `Program.check` accepts, the printed text
assembles with GNU `as` 2.41 `--fatal-warnings`, and the object has exactly the sections,
flags, symbols, data bytes, padding and relocations the program describes, and the `.loc` rows
and CFA rules it asks for. That is tested, not proved: by the data oracle on fixed and random
programs, and by the black-box probes recorded here. The limits:

* instruction encodability (whether an operand value fits its field, and Kraken's encoding
  choices) is the encoder's check, and Kraken's AT&T printer is trusted for the forms
  `X86.instrIssues` allows;
* relocation choices that only matter at link time are the code-model checker's
  (`Program.checkCodeModel`, see Code models): `as` emits
  `R_X86_64_PLT32` for a direct `call`/`jmp` to a global or undefined symbol even without
  `@PLT`, the relaxable `R_X86_64_REX_GOTPCRELX`/`GOTPCRELX` for `@GOTPCREL` loads, and
  resolves same-section references to global symbols itself (see below);
* other assemblers and other versions of GNU `as` may treat further section names specially
  or choose other relocations;
* names, flags and attributes are checked against the rules above, not against what a linker
  or loader will accept (link model, later).

## x86-64 instruction and data forms

Instructions are Kraken's `Instr`, printed by Kraken's AT&T printer. It has gaps (see
`docs/KRAKEN.md`, *Kraken gaps found by the program layer*) and prints some instructions in
spellings `as` rejects, so `X86.instrIssues` rejects what it would print unfaithfully. Each
gap restriction is lifted when the Kraken gap named is fixed on the pinned fork commit.

| Restriction | `FormIssue` | Kraken gap |
|---|---|---|
| Operand expressions are an integer (not `Int64.minValue`), `l`, `l@m`, `a + i`, `a - i` with `i ≥ 0` (`a` a label or modified symbol), or `l₁ - l₂` | `operandShape` | 2 (grouping) |
| A direct branch target (`jmp`/`call` `.rel`) is `t - after_current_instruction` with `t` an atom plus an optional addend, printed `t`, or an integer `k` in `[-2^31, 2^31)`, printed `jmp .+(2+k)`, `{disp32} jmp .+(5+k)` or `call .+(5+k)` | `unanchoredBranch` | 3 (unanchored targets; integers fixed) |
| A `(%rip)` displacement is an integer, or `t - after_current_instruction` with `t` an atom plus an optional addend (not, e.g., a label difference, which `as` would read as a displacement), printed `t(%rip)` | `unanchoredRipDisp` | 3 |
| `nop N` has `1 ≤ N ≤ 9` and no `lock`; lengths 2–9 print as the SDM's recommended single instructions (`data16 nop`, `nopl (%rax)`, `{disp8} nopl 0(%rax)`, …), which take `.loc` rows like any instruction | `nopLength` | 4 (fixed; other lengths have no single-instruction form) |
| `@GOTPCREL`, `@gottpoff`, `@tlsgd`, `@tlsld` only in `(%rip)` displacements, `@PLT` in those and direct branch targets (`as` rejects `jmp x@GOTPCREL`); `@tpoff`, `@dtpoff` only elsewhere | `misplacedModifier` | 5 (placement; also a semantic rule) |
| Address size 32 or 64 bits (printed with `addr32` or `%eip` where the operands would not show it); no 32-bit address size on direct `jmp`/`call`/`jcc` (`as` skips `addr32` with a warning; `jecxz` is fine) or on `nop N` (`as` lengthens it by the prefix, or rejects the memory forms) | `addressSize` | 6 (fixed; 16-bit addressing does not exist in 64-bit mode) |
| `leave` is 16- or 64-bit (`leavew`, `leave`) | `leaveWidth` | 7 (fixed; other widths print as rejected spellings) |
| `cbw`/`cwd` are not 8-bit (printed as the rejected `cbwb`/`cwdb`) | `signExtendWidth` | none (no such instruction) |
| `notrack` only on indirect branches (`as` rejects it on direct ones) | `notrackDirect` | none (no such instruction) |
| `@tpoff`/`@dtpoff` only in signed 32-bit fields: displacements at 64-bit address size (except in a `lea` into a 16- or 32-bit register, which keeps only the low address bits) and immediates of 64-bit operations (`as`: "relocated field and relocation type differ in signedness" for 32-bit ones and narrow `lea`, operand mismatch for 8/16-bit ones and 8-bit immediates such as shift counts, `bt` indices and AVX selectors) | `modifierField` | none (no such relocation) |
| `@gottpoff`/`@tlsld` not in SSE/AVX instructions nor in the VEX-encoded `mulx`, `shlx`, `shrx`, `sarx`, `rorx` (`as`: "TLS relocation cannot be used with …", since the linker's TLS relaxations rewrite only the general-purpose forms); `@tlsgd`, `@GOTPCREL` and `@PLT` are accepted in every instruction | `modifierInstr` | none (no such relocation) |
| No `lea` with a segment override (`lea` ignores it; `as` warns that it is ineffectual) | `leaSegment` | none (rejected to keep the printed text equal to the AST) |
| No `notrack` with a `%fs`/`%gs` override (`notrack` is the `%ds` prefix; `as`: "same type of prefix used twice") | `notrackSegment` | none (not encodable) |
| No `nopalign` pseudo-instruction: it prints as `.align`, whose fill need not be a no-op; use `Item.align` | `nopAlign` | 8 (`nopalign`) |
| Names in instructions are plain | (`quotedNameInInstr`) | 1 (quoting) |

**Relocation modifiers.** A reference with an explicit relocation kind is Kraken's
`ConstExpr.sym m sym` (`SymModifier`: `got` = `@GOTPCREL`, `plt` = `@PLT`, `tpoff`, `gottpoff`,
`tlsgd`, `tlsld`, `dtpoff`), for example `call (.rel (.sym .plt "f" - after))` (`call f@PLT`)
or a `(%rip)` displacement `.sym .got "x" - after` (`x@GOTPCREL(%rip)`). The symbol must be in
the symbol table. Choosing the right kind for the code model is the code-model checker's job
(later).

**Data words** (`X86.wordShape`): a label-free constant without `.` that fits the width;
`l + a` (absolute); `l + a - .` (relative to the word); `l₁ - l₂` (both labels in one section);
`l@m + a` for `@tpoff`/`@dtpoff` in 4 or 8 bytes; and `l@m + a - .` for `@GOTPCREL`,
`@gottpoff`, `@tlsgd`, `@tlsld` in 4 bytes, printed `.long l@m+a` (`as` makes these relative to
the word). Anything else, such as the sum of two addresses, `after_current_instruction`, or
`@PLT` in data, is rejected (`form .wordShape`).

## Observed `as` behaviour worth knowing

Found by the data oracle (`tests/data-oracle.sh`), GNU `as` 2.41:

* `call f@PLT` for a local `f` becomes `R_X86_64_PC32` against `f`'s section (or is resolved
  in the same section); `jmp h@PLT` to a global hidden, protected or internal `h` in the same
  section is resolved (a short `jmp`), while `call h@PLT`, `leaq h@PLT(%rip)`,
  `jmp *h@PLT(%rip)`, `jmp h@PLT` to such an `h` in another section, and `jmp w@PLT` to a weak
  `w` of any visibility keep `R_X86_64_PLT32`. A direct `call u` without `@PLT` to an
  undefined `u` is `R_X86_64_PLT32` anyway.
* `@tpoff`/`@dtpoff` (`R_X86_64_TPOFF32`/`DTPOFF32`, signed) are rejected in 32-bit
  immediates, 32-bit-address displacements and the displacement of `leal`/`leaw`;
  `@gottpoff`, `@tlsgd`, `@tlsld`, `@GOTPCREL` and `@PLT` are accepted with `%eip` and in
  `leal`.
* `@gottpoff` and `@tlsld` are rejected in every SSE, AVX and AVX-512 instruction and in
  `mulx`/`shlx`/`shrx`/`sarx`/`rorx`, but accepted in `adcx`/`adox` (legacy encoding) and every
  other general-purpose instruction; `@tlsgd` is accepted everywhere.
* An undefined symbol gets `STT_TLS` from `.type …, @tls_object` or from a TLS relocation
  against it; a weak undefined one that nothing refers to is dropped even with `.type`.
* `.section .text.x,"a"` silently becomes `"ax"`, `.persistent…` with `"a"` becomes `"aw"`,
  and `.ctf` warns about its attributes whatever the flags.
* A `.file` name ending in `/` gives an empty basename, which ends the DWARF file table.
* `.loc f 0 c` emits no line row: the instruction it precedes gets none (it stays in the
  previous row's range).
* A `.loc` stays pending across section switches until the next instruction. A second `.loc`
  emits the pending row at its own address (after `.p2align` padding, or at the current offset
  of the section it is in), and a `.loc` with no later instruction is dropped.
* `addr32 nop` is two bytes; `lea %fs:8(%rax), %rax` warns that the override is ineffectual;
  `notrack` with `%fs`/`%gs` is "same type of prefix used twice".

* `.p2align k` in code fills with multi-byte no-ops, but for paddings of about 89 bytes or more
  it starts with a short `jmp` over the rest; an explicit `0x90` fill changes nothing. Literal
  `.p2alignw`/`.p2alignl` fills are copied as given (and the padding must be a multiple of
  their size), hence the three-step code alignment.

* A PC-relative data word to a label in the *same* section (`.long sym-.`) is resolved by `as`,
  with no relocation, even when `sym` is global or weak. Under `pic` that is wrong for a
  preemptible `sym`; the code-model checker rules it out (`preemptibleDirect`).
* Absolute references to local symbols and labels are emitted against the section symbol
  plus an offset; references to global, weak, undefined and global common symbols are emitted
  against the symbol.
* Weak undefined symbols that nothing refers to are dropped from the symbol table.
* `.long sym@PLT` for a local `sym` becomes an absolute `R_X86_64_32` (hence no `@PLT` in data).
* `.long "a,b"@GOTPCREL` is rejected: `as` scans for the modifier without honouring quotes
  around `,`, `;` and `"` (hence plain names under modifiers).
* A custom section named `.tdata.x` with flags `"a"` silently becomes `"awT"` and its symbols
  `STT_TLS`; `.init_array…` and similar names change type (hence the reserved names and
  families).
* `.loc` lines and columns of `2^32` or more are truncated silently; lines from `2^31` are
  read as negative.
* An empty `.file` name ends the DWARF file table, so rows naming it refer to no file.
* `.cfi_def_cfa_offset -9` is encoded as `-8`: negative CFA offsets are factored by the data
  alignment and rounded. Numeric CFI register operands wrap (`4294967303` is register 7).
* `.zero` counts from `2^63` are read as negative and ignored with a warning; a local common
  symbol of such a size fails with `attempt to move .org backwards`.
* `sh_entsize` from `2^31` warns (`invalid merge entity size`), and larger values become `1`.
* Any reference to `_GLOBAL_OFFSET_TABLE_`, quoted or not, becomes `R_X86_64_GOTPC…`.
* `.byte` expansions are not instructions for `.loc`: a row before one attaches to the next
  instruction (hence the multi-byte no-ops are printed as instructions).

## Code models

`CodeModel` is `nonPic` (position-dependent executable), `pie` or `pic` (shared library),
always with the small address-size model: code and data within ±2 GiB, and under `nonPic` in the
low 2 GiB. It is one option per program. `LeanX86Asm/Program/CodeModel.lean` has the emitters
and the checker rules.

**Preemptibility.** `Symbol.preemptible cm s`: a non-local symbol of default visibility that is
undefined here or common (`.comm`) under every code model, or defined here under `pic`. A
definition elsewhere may take its place (ELF symbol interposition). A common symbol counts
because GNU `ld` lets a shared library's definition win over an executable's `.comm`: a direct
reference then needs an `R_X86_64_COPY`, and fails to link ("copy relocation against
non-copyable protected symbol") when that definition is protected, while a GOT load links in
both cases. `CodeModel.preemptibleName cm syms l` looks `l` up in
the symbol table; a name that is not there (a `.L…` label) is not preemptible. The backend
supplies binding, visibility and definedness; preemptibility is always computed here.

**Indirection.** An undefined weak symbol (`Symbol.nullable`) may resolve to 0, which no direct
reference reaches (`ld` rejects `leaq s(%rip)` against an undefined hidden weak symbol in a PIE
or shared library). `CodeModel.indirectName` is preemptible or nullable, and is the `pre` the
emitters take: such names go through the GOT, whose slot then holds 0.

**Access.** `CodeModel.access cm pre k` picks how a reference of kind `k` (`RefKind`: data
address, data load, call, function address) reaches a symbol that is (`pre`) or is not
indirect. The emitters (`CodeModel.dataAddr`, `dataLoad`, `call`, `funcAddr`, all into a
register `dst`) produce Kraken directives (`Code`; `Emit.items` wraps them as program items):

| reference | preemptible | not preemptible, `nonPic` | not preemptible, `pie`, `pic` |
|---|---|---|---|
| data or function address | `movq s@GOTPCREL(%rip), %dst` | `movq $s, %dst` (`R_X86_64_32S`) | `leaq s(%rip), %dst` |
| data load | GOT address, then `movq (%dst), %dst` | `movq s, %dst` | `movq s(%rip), %dst` |
| call | `call *s@GOTPCREL(%rip)` | `call s` | `call s` |

Preemptible symbols go through the GOT under every code model, `nonPic` included. Unlike GCC's
position-dependent code, nothing relies on copy relocations or canonical PLT addresses, so every
reference to a symbol, from any module, binds to the same definition. Calls go through the GOT
too (as with GCC's `-fno-plt`): for an absent undefined weak function the slot holds 0, which
is what the link model's binding says, while `ld` resolves `call w@PLT` to an absent hidden
weak `w` to the image base (image-relative address 0, with no PLT entry or dynamic
relocation). `ld` relaxes `call *s@GOTPCREL(%rip)` to a direct call when `s` binds locally.

**Thread-local storage.** `CodeModel.tlsModel cm pre iePic` follows PLAN.md:

* local-exec, for non-preemptible symbols under `nonPic` and `pie`:
  `movq %fs:0, %dst; leaq s@tpoff(%dst), %dst`;
* initial-exec, for preemptible symbols under `nonPic` and `pie`, and under `pic` only with the
  `iePic` opt-in (it needs static TLS space): `movq s@gottpoff(%rip), %dst; addq %fs:0, %dst`.
  `ld` relaxes the `movq` to `movq $s@tpoff, %dst` when `s` is the executable's own; the
  `addq` is a real addition either way, so the flags after the sequence (those of the `addq`)
  do not depend on where `s` is defined. The more common `movq %fs:0, %dst; addq
  s@gottpoff(%rip), %dst` does not have that property: `ld` may rewrite that `addq` to a
  `lea`, which leaves the flags unchanged;
* general-dynamic, for preemptible symbols under `pic`: `.byte 0x66; leaq s@tlsgd(%rip),
  %rdi; .byte 0x66, 0x66, 0x48; call __tls_get_addr@PLT`, the psABI's padded 16-byte sequence,
  which the linker may relax;
* local-dynamic, for non-preemptible symbols under `pic`: `leaq s@tlsld(%rip), %rdi;
  call __tls_get_addr@PLT; leaq s@dtpoff(%rax), %rax`.

An undefined weak thread-local symbol is not supported: under `pic` the emitters choose
general-dynamic, which the checker rejects for it (`tlsModel`), and initial-exec is rejected
for it everywhere. Without a definition there is no TLS module and offset; a general-dynamic
accessor returned `0x1` with GNU `ld` and glibc, neither null nor a usable address.

`CodeModel.tlsAddr` emits them. The dynamic ones leave the address in `%rax`
(`Emit.tlsResult`). They are calls: they clobber the caller-saved registers, need a 16-byte
aligned stack, and need `__tls_get_addr` declared as an undefined global function.

**Checker rules.** `Program.checkCodeModel p cm iePic` lists the code-model errors. It is
separate from `Program.check`, whose rules it assumes. Each relocated reference of an
instruction or data word (`Ref`: symbol, modifier, field, in code or not) is checked as follows:

* `preemptibleDirect`, `nullableDirect`: a reference to an indirect (preemptible or nullable)
  symbol goes through `@GOTPCREL` or `@PLT` (or a TLS modifier). The one exception is an
  absolute 64-bit word in an allocated, writable, non-TLS section, which becomes a symbolic
  dynamic relocation (in a non-allocated section the loader cannot apply it: `ld` stores 0
  in a shared library, and fails on an import in an executable). This rejects direct
  PC-relative references and absolute immediates, and also same-section `sym - .` words and
  label differences with `sym` as either operand (`sym - .Lx`, also when `.Lx` labels the word
  itself, and `.Lx - sym`), which `as` resolves to the local definition. `@PLT` to an
  undefined weak symbol is `nullableDirect` too.
* `narrowReference`: a relocated field is at least 4 bytes. Exempt are the references `as`
  resolves itself (`Ref.resolvedByAs`): PC-relative ones to a direct label of their own
  section, which in an instruction must not be a global or weak symbol. `as` keeps a
  relocation against a global even in its own section, so `jrcxz g` to a global `g` gets an
  `R_X86_64_PC8`, which fails to link once `g` is out of reach. A narrow branch `as` resolves
  must also fit: `as` rejects `jrcxz .Lf` over 128 bytes ("value of 128 too large for field of
  1 byte"; 127 is accepted). The checker accepts it only when `.Lf` is in the same list of
  items and the largest distance the items in between allow fits the signed field
  (`narrowInRange`: instructions count `maxInstrSize`, 15 bytes, the branch itself included for
  a backward one; alignments `2 ^ k − 1`). It over-rejects branches that are in range but whose
  bound is not, and branches to a label in another fragment of the same section, or across an
  alignment beyond `maxLog2Align` (an unbounded span; `Program.check` rejects such alignments
  anyway). The bounds are cumulative per section fragment (`cumBounds`), and the symbol table
  is indexed once per check (`SymIndex`), so the check is linear in the program size (the link
  oracle times 16000 adjacent branches, each with its own symbol declaration). For data words the
  structural checker already bounds the displacement by the section size.
* `foldedOutOfRange`: a label difference `a - b` that `as` folds into an instruction field (an
  immediate or displacement) must provably fit it: by the cumulative bounds when both labels
  are in one fragment (with the sign their order gives), else by their section's size bound.
  `as` rejects `shlq $.Lb-.La, %rax` with the labels 256 bytes apart ("value of 256 too large
  for field of 1 byte"; 255 is accepted). A negative difference is checked against the signed
  range, an over-rejection for unsigned fields (`as` accepts down to `−255` in one byte). In
  the 8-bit immediates of shifts, `bt` and similar (`Ctx.imm8`) the difference must be provably
  non-negative, that is, both labels in one fragment with the minuend at or after the
  subtrahend, or adjacent in that fragment (nothing of nonzero size between them, so the
  difference is 0 in either order; labels in different fragments of the section are rejected
  even when only empty fragments separate them, an over-rejection): when the labels precede the instruction `as` knows the value while parsing and
  rejects a negative one ("operand type mismatch for `shl`", also `sar` and `bt`), while with
  the labels after it `as` accepts it. Negative or unknown-sign differences there are rejected in
  either order (an over-rejection for the forward case and for `rol`/`ror`, which accept them).
  Folded data words are the structural checker's (`wordOutOfRange`).
* `replaceableFolded`: no same-section `w - .` word or label difference `w - .Lx` or `.Lx - w`
  for a weak `w`. `as` folds them, but a strong definition in another object may replace `w`
  at static link time (with a strong `w` in a second object, `.quad .Lobj - w` kept its folded
  `+8` while the actual difference became `−16`). A local label at the same place still names
  the weak storage itself.
* `mergeFolded`: no folded reference into a mergeable (`SHF_MERGE`) section: a label difference
  with either label in one, or a PC-relative reference `as` resolves within one. `ld` merges
  equal entries and suffixes, so the labels need not move together: a difference of labels on
  `"abc"` and `"bc"` in `.rodata.str1.1` is folded to `−4`, but after suffix merging the
  pointers differ by `−1`. Relocated references into them are fine (`ld` maps the offset).
* `eipReference`: no symbolic `(%eip)` operand under `pie` and `pic`. The CPU truncates the
  address to 32 bits, which is wrong once the image is mapped above 4 GiB.
* `absoluteInPic`: under `pie` and `pic`, an absolute reference (`R_X86_64_32`, `_32S`, `_64`)
  appears only as a 64-bit word in writable, non-TLS data. There `R_X86_64_64` becomes
  `R_X86_64_RELATIVE` or a symbolic dynamic relocation. In code and read-only data it would be
  a text relocation, which `-z text` rejects, and a narrower field cannot hold a run-time
  address. PIC data with absolute pointers is therefore allowed in `.data` (and custom
  writable sections) but not in `.text`, `.rodata` or the TLS sections.
* `tlsModel`: `@tpoff` only on non-preemptible symbols and not under `pic`; `@gottpoff` not
  under `pic` without `iePic`, and never for an undefined weak symbol (initial-exec needs a
  real static TLS allocation: `ld` emits a symbol-less `R_X86_64_TPOFF64` and the loader
  fails), nor `@tlsgd` (see above); `@tlsld` only under `pic`: in an executable `ld` relaxes
  the local-dynamic call to a thread-pointer load but leaves `@dtpoff` data words
  module-relative, so `t@dtpoff` added to the result is wrong (this also matches the model
  selection of PLAN.md); `@tlsld` and `@dtpoff` only on non-preemptible symbols (the
  local-dynamic sequence finds this module's block, so it would miss an interposed definition);
  `@dtpoff` in code only under `pic` (in an executable `ld` rewrites it to the offset from the
  thread pointer), and as a data word only in a non-executable section: in an executable
  section `ld` writes the thread-pointer offset into a `.long t@dtpoff` (the module offset in
  `.data`), and fails on a `.quad t@dtpoff` there even for a shared library (a BFD assertion).
* `gottpoffForm`: `@gottpoff` only in `movq s@gottpoff(%rip), %r64`. In an executable `ld`
  relaxes initial-exec to local-exec, and fails on most other instructions ("TLS transition
  from R_X86_64_GOTTPOFF to R_X86_64_TPOFF32 failed"); it can relax
  `addq s@gottpoff(%rip), %r64` too, but possibly to a `lea`, which does not set the flags, so
  that form is rejected (fail closed; the emitters do not use it).
* `tlsSequence`: `@tlsgd` and `@tlsld` only in the exact general- and local-dynamic sequences
  above, and never in data.
* `pltOutsideBranch`: `@PLT` only as the target of a direct `call` or `jmp`.
  `leaq f@PLT(%rip), %r` links, but gives the PLT entry's address rather than the function's.
  `pltAddend`: and without addend (`f@PLT+1` jumps into the stub). The emitters use `@PLT` only
  for `__tls_get_addr`.

`@GOTPCREL` is allowed under every model.

**Emitted relocations.** The rules above are about references as written. `Program.checkLink`
(`LeanX86Asm/Link/Relocs.lean`) adds `relocKind` errors for the relocations actually emitted:
each encoder fixup of an instruction (`Encode.encode`) and each data word's relocation, other
than those `as` resolves itself, must have a kind `CodeModel.kindOk` allows for its symbol.
An instruction with a symbolic operand that the encoder does not encode (AVX, for example) is
rejected (`unencodedReference`), since its relocations would be unknown.
At positions where `checkCodeModel` already reports an error, `checkLink` does not repeat it.

**Tests.** `tests/LinkTests.lean` has unit tests of access selection, the emitted text and the
checker rules. It also checks that the checker's relocation kinds (`Ref.kind?`) agree with the
encoder's fixups (including `R_X86_64_32`, not `_32S`, for the displacement of a `lea` into a
16- or 32-bit register, which `as` treats as unsigned). The link oracle (`tests/link-oracle.sh`) assembles a sample program per code
model (`tests/LinkSample.lean`) that reaches undefined, global, hidden, local, common and hidden
undefined weak data, functions and thread-local symbols by every reference kind. It links them with
`gcc -no-pie`, with `gcc -pie -Wl,-z,text`, and as a shared library with
`gcc -shared -Wl,-z,text` plus a PIE harness that interposes the library's global data,
function and thread-local symbols. The same is done for a shared library built with `iePic`
(initial-exec TLS), whose `R_X86_64_TPOFF64` GOT relocations must survive linking, so the
harness reads thread-pointer offsets the loader filled in. It checks that no output has
`TEXTREL` and runs the harnesses, which compare every access with what C computes (interposed
definitions win under `pic`; the weak symbol's address is 0). The two executables are also linked
against a provider shared library that defines their imports (and a protected definition of the
common symbol), with the harnesses compiled `-fPIC`: the oracle checks that there is no
`R_X86_64_COPY`, that the imports keep their dynamic relocations (`R_X86_64_GLOB_DAT` or
`R_X86_64_64` for data and functions, `R_X86_64_TPOFF64` for initial-exec TLS), and runs them.
(With the harness defining the imports, `ld` relaxes those accesses to local forms.) It also
checks that each negative sample, which the checker rejects, fails to link: absolute
references in PIE/PIC, a direct reference to a preemptible or undefined weak symbol, `jrcxz` to
a global symbol out of reach, `leaq s@gottpoff(%rip)` in a PIE, and a `.quad t@dtpoff` in code.
Two assembler fixtures: folded `bt` immediates in both section orders (`btFixtures`: `as`
rejects `btq $.La-.Lb, %rax` with a negative difference only when the labels precede it, the
checker in both orders, and both accept a positive one), and the return address after a GOT
call that `ld` relaxes (`retAddr`: the callee compares the pushed address with the label after
the call; it matches with `ld`'s default and with `-z call-nop=prefix-addr`, and the script
checks that `suffix-nop` gives exactly the one-byte-early address, harness exit status 3; the
`bt` rejection must be `as`'s exit status 1 with "operand type mismatch for `bt'"). `tests/link-mutations.py` disables each code-model rule in turn and checks that a `LinkTests`
guard fails (run nightly). It counts a mutation as caught only when Lake exits normally with
status 1 reporting only guard failures, and as surviving only when the build succeeds; a signal,
another exit status, any other error, or a failing unmutated build is a build failure, which
also fails the script.

## Link model

`LeanX86Asm/Link/` models what linking and loading decide, and proves the lowering and range
theorems against it.

**The model** (`Link.LinkModel`, in `Model.lean`) has:

* `pre`: whether each name is indirect, agreeing with `CodeModel.indirectName`
  (`LinkModel.Agrees`);
* `localDef`: the link unit's (the executable's or shared library's) own definition of each
  name (`LinkModel.Def`: its address and, for TLS, its module, block offset and static
  offset), and `defAddr`, its address;
* `sel`: the definition the dynamic linker selects for each name. `bind` (what each reference
  binds to at run time, 0 for an absent weak name) and the TLS `module`, `dtpoff` and `tpoff`
  are all this one definition's;
* `got`: each name's GOT slot;
* `plt`: the target of each name's `R_X86_64_PLT32`, its PLT entry (or the local definition
  when the linker binds the call locally). The PLT is only the contract for a name present at
  run time; for an absent hidden weak name `ld` resolves the call to the image base, which is
  why the checker rejects `@PLT` on undefined weak names;
* the thread pointer `tp` and, per symbol, the `gottpoff` slot and the `tlsgd`/`tlsld` GOT
  pairs, and each module's TLS block in this thread (`tlsBlock`).

`LinkModel.Wf` holds of every link and load. A direct name selects the unit's own definition
(`sel_local`), so it binds to it (`Wf.bind_local`) and, if thread-local, is the unit's own
object (`Wf.tlsAddr_local`). For static TLS, `tp + tpoff` is the symbol's address through its
module's block (`tls_static`, with `LinkModel.tlsAddr`). Preemptible names bind anywhere:
`LinkModel.interpose l d` selects the definition `d` for a preemptible `l`, so the TLS module
and offsets follow the binding. With a consistent `d` it keeps the model well formed
(`interpose_wf`), and the interposed definition wins, for the address (`interpose_bind`) and
for the thread-local object (`interpose_tlsAddr`).

**Kraken.** `LinkModel.resolver : SymbolResolver` gives Kraken the modifier values. `@GOTPCREL`
is the GOT slot. `@PLT` is the bound definition: a PLT call reaches the possibly interposed
target (for a name present at run time), and the stub's own indirection is not modelled. The TLS modifiers are the offsets and
slots above. Code is specified with `Kraken.Executable.withResolver` (`LinkedFragmentSpec`).
Kraken resolves plain labels only within its program, so a direct access is run at the start
of a link unit `code ++ rest`. `Link.Runs R code rest P Q` is that form; with `rest = []` it
is `LinkedFragmentSpec`.

**Loader assumptions** are hypotheses, not consequences of the model:

* the image is mapped as laid out: the layout's labels are the unit's definitions,
  `∀ l, label? l = M.defAddr l`;
* the GOT is filled before code runs (`GotFilled slot a`, `GotTpoffFilled slot o`, as
  separation-logic predicates);
* `fsBase` is the thread pointer, and the TCB's first word points to itself (`TcbSelf`).

**Relocations.** The encoder's `Fragment.resolve`/`Fixup.value` (in `Encode/Resolve.lean`) is
the relocation arithmetic. It computes `S + A`, or `S + A − P` for the PC-relative kinds, with
the GOT, PLT and TLS kinds using the modifier's value for `S`, and checks each field's range.
`LinkModel.symValue` (the binding) and `LinkModel.modValue` supply `S`; for `@PLT` that is
`plt`, the PLT entry, while Kraken's resolver (what a call reaches) is the binding.

**Lowering theorems** (`Lowering.lean`, for every destination register `dst`; `regVal s r`
is register `r`'s value) hold under `Wf` and the loader assumptions:

* `dataAddr_correct` and `funcAddr_correct`: for every code model, the emitted code leaves
  `bind sym` in `dst`;
* `dataLoad_correct`: the code loads the 64 bits at `bind sym`;
* `call_correct`: the code jumps to `bind sym` (through the GOT slot for an indirect `sym`),
  with `%rsp` decremented by 8, the return address (`ret`, the address after the call) in the
  8 bytes at the new `%rsp` (`retBytes ret`), and the rest of memory as it was (the frame
  `Rest`, and the GOT slot). The return address assumes `ld`'s call relaxation keeps the call
  at the end of the six bytes: when `sym` binds locally `ld` rewrites
  `call *sym@GOTPCREL(%rip)` to a five-byte direct call plus one byte of padding, chosen by
  `-z call-nop=…`. Supported: only `prefix-addr` (`addr32 call`, the x86-64 default). Not
  supported: `suffix-nop` and `suffix-BYTE` (`call; nop`), where the pushed address is one byte
  before `ret`, and `prefix-BYTE`, since `ld` writes any requested byte without checking it
  (`prefix-0x2e` gives a harmless `cs call`, but `prefix-0xf0` gives `lock call`, which
  faults); probed with GNU `ld` 2.41;
* `tlsAddr_static_correct`: whenever the TLS model is static (local-exec or initial-exec:
  under `nonPic` and `pie`, `tlsModel_exec`, and under `pic` with `iePic`), the code leaves the
  symbol's address in this thread, `tlsAddr sym`, in `dst`. It is stated for the sequence of the
  model's own classification of `sym` (`M.pre sym`), so local-exec is never certified for an
  indirect symbol.

They follow from one theorem per sequence, each proved for all 16 registers by `cases` (`absAddr_runs`, `ripAddr_runs`, `gotAddr_runs`,
`absLoad_runs`, `ripLoad_runs`, `gotLoad_runs`, `directCall_runs`, `gotCall_runs`,
`localExec_runs`, `initialExec_runs`) and from `Wf.bind_local` for the direct ones.

General- and local-dynamic TLS are not proved yet:

* Kraken does not execute the general-dynamic padding bytes, which are data directives to it;
* local-dynamic needs reasoning across the call to `__tls_get_addr` under an assumed callee
  contract (`Link.TlsGetAddrSpec` states one).

The link oracle runs both.

**Range theorems** (`Range.lean`):

* `CodeModel.kindOk cm pre`: the relocation kinds the rules allow for an indirect (`pre`) or
  direct symbol. 8- and 16-bit kinds are excluded; `R_X86_64_32`/`_32S` are allowed only
  under `nonPic`, and like `R_X86_64_PC32`/`_PC64` only for direct symbols.
* `LinkModel.SmallModel` is the small-model assumption. The direct names' bindings, the PLT
  entries, the GOT slots and the patched fields lie in one window of `2 ^ 31 − 2a` bytes, which
  starts at `a` under `nonPic`. An indirect name's binding may be anywhere canonical: a
  small-model executable may call a DSO function mapped far away, since only its GOT slot
  (or PLT entry) need be in reach. Addends are at most `a`, and TLS offsets are within `2 ^ 31 − a` of zero.
* `Fixup.value_ok`: under the small model, every fixup of an allowed kind resolves without
  overflow to exactly `S + A − P` (or `S + A`).

`Relocs.lean` ties this to programs. `Program.relocs_ok`: if `Program.checkLink` finds
nothing, then for a link model agreeing with the symbol table, every relocation the program
emits (`itemFixups`: the encoder's fixups of each instruction, and each data word's
relocation) that `as` does not resolve is representable under the small model.
`Program.instr_relocs_ok` states it for an instruction's encoded fragment. For example, there
are no `R_X86_64_32S` relocations under `pie` or `pic`, and every PC-relative field fits in
32 bits.

## Frames

TODO (milestone 5): `FrameConfig`, `Frame.layout`, the red zone, `Frame.enter`/`Frame.leave`,
the frame invariant, CFI generation, the dynamic area and the stack protector.

## Building blocks, encoder, peephole, JSON

TODO (milestones 3, 5–11): each building block's contract, the instruction forms the encoder
accepts, the observation relation of the peephole pass, and the JSON program format.
