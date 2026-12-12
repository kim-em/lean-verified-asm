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
  code section too (`locConsumedOutsideCode`); naming a file of `files` (`badLocFile`), with line below `2^31`
  and column below `2^32` (`badLocLine`; `as` reads lines as signed and truncates columns);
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
  global or weak symbol, undefined or of default visibility (`pltTarget`): for a local symbol
  `as` emits a section-relative `R_X86_64_PC32` (or resolves it), and it resolves `jmp h@PLT`
  to a non-default-visibility `h` in the same section. A thread-local name (a label in a TLS
  section, or a `tlsObject` symbol) is referred to only under a TLS modifier or in a label
  difference (`plainTlsReference`; `as` accepts `.quad t` and `movq $t, %rax`, which have no
  meaning for a per-thread address).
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
| `@tpoff`/`@dtpoff` only in signed 32-bit fields: displacements at 64-bit address size and immediates of 64-bit operations (`as`: "relocated field and relocation type differ in signedness" for 32-bit ones, operand mismatch for 8/16-bit ones and 8-bit immediates such as shift counts, `bt` indices and AVX selectors) | `modifierField` | none (no such relocation) |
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
  in the same section); `jmp h@PLT` to a hidden or protected `h` in the same section is
  resolved, while `call h@PLT` keeps `R_X86_64_PLT32`. A direct `call u` without `@PLT` to an
  undefined `u` is `R_X86_64_PLT32` anyway.
* `@tpoff`/`@dtpoff` (`R_X86_64_TPOFF32`/`DTPOFF32`, signed) are rejected in 32-bit
  immediates and 32-bit-address displacements; `@gottpoff`, `@tlsgd`, `@tlsld`, `@GOTPCREL`
  and `@PLT` are accepted with `%eip`.
* An undefined symbol gets `STT_TLS` from `.type …, @tls_object` or from a TLS relocation
  against it; a weak undefined one that nothing refers to is dropped even with `.type`.
* `.section .text.x,"a"` silently becomes `"ax"`, `.persistent…` with `"a"` becomes `"aw"`,
  and `.ctf` warns about its attributes whatever the flags.
* A `.file` name ending in `/` gives an empty basename, which ends the DWARF file table.
* A `.loc` stays pending across section switches until the next instruction.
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
undefined here (under every code model), or defined here under `pic`. A definition elsewhere may
take its place (ELF symbol interposition). `CodeModel.preemptibleName cm syms l` looks `l` up in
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
| call | `call s@PLT` | `call s` | `call s` |

Preemptible symbols go through the GOT and PLT under every code model, `nonPic` included.
Unlike GCC's position-dependent code, nothing relies on copy relocations or canonical PLT
addresses, so every reference to a symbol, from any module, binds to the same definition.

**Thread-local storage.** `CodeModel.tlsModel cm pre iePic` follows PLAN.md:

* local-exec, for non-preemptible symbols under `nonPic` and `pie`:
  `movq %fs:0, %dst; leaq s@tpoff(%dst), %dst`;
* initial-exec, for preemptible symbols under `nonPic` and `pie`, and under `pic` only with the
  `iePic` opt-in (it needs static TLS space): `movq %fs:0, %dst; addq s@gottpoff(%rip), %dst`;
* general-dynamic, for preemptible symbols under `pic`: `.byte 0x66; leaq s@tlsgd(%rip),
  %rdi; .byte 0x66, 0x66, 0x48; call __tls_get_addr@PLT`, the psABI's padded 16-byte sequence,
  which the linker may relax;
* local-dynamic, for non-preemptible symbols under `pic`: `leaq s@tlsld(%rip), %rdi;
  call __tls_get_addr@PLT; leaq s@dtpoff(%rax), %rax`.

`CodeModel.tlsAddr` emits them. The dynamic ones leave the address in `%rax`
(`Emit.tlsResult`). They are calls: they clobber the caller-saved registers, need a 16-byte
aligned stack, and need `__tls_get_addr` declared as an undefined global function.

**Checker rules.** `Program.checkCodeModel p cm iePic` lists the code-model errors. It is
separate from `Program.check`, whose rules it assumes. Each relocated reference of an
instruction or data word (`Ref`: symbol, modifier, field, in code or not) is checked as follows:

* `preemptibleDirect`, `nullableDirect`: a reference to an indirect (preemptible or nullable)
  symbol goes through `@GOTPCREL` or `@PLT` (or a TLS modifier). The one exception is an
  absolute 64-bit word in a writable, non-TLS section, which becomes a symbolic dynamic
  relocation. This rejects direct PC-relative references and absolute immediates, and also
  same-section `sym - .` words and label differences `sym - .Lx` (also when `.Lx` labels the
  word itself), which `as` resolves to the local definition.
* `narrowReference`: a relocated field is at least 4 bytes. Exempt are the references `as`
  resolves itself (`Ref.resolvedByAs`): PC-relative ones to a direct label of their own
  section, which in an instruction must not be a global or weak symbol. `as` keeps a
  relocation against a global even in its own section, so `jrcxz g` to a global `g` gets an
  `R_X86_64_PC8`, which fails to link once `g` is out of reach.
* `replaceableFolded`: no same-section `w - .` word or label difference `w - .Lx` for a weak
  `w`. `as` folds them, but a strong definition in another object may replace `w` at static
  link time. A local label at the same place still names the weak storage itself.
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
  fails); `@tlsld` and `@dtpoff` only on non-preemptible symbols (the local-dynamic sequence
  finds this module's block, so it would miss an interposed definition); `@dtpoff` in code only
  under `pic` (in an executable `ld` rewrites it to the offset from the thread pointer).
* `gottpoffForm`: `@gottpoff` only in `movq s@gottpoff(%rip), %r64` and
  `addq s@gottpoff(%rip), %r64`. In an executable `ld` relaxes initial-exec to local-exec, and
  fails on any other instruction ("TLS transition from R_X86_64_GOTTPOFF to R_X86_64_TPOFF32
  failed").
* `tlsSequence`: `@tlsgd` and `@tlsld` only in the exact general- and local-dynamic sequences
  above, and never in data.
* `pltOutsideBranch`: `@PLT` only as the target of a direct `call` or `jmp`.
  `leaq f@PLT(%rip), %r` links, but gives the PLT entry's address rather than the function's.
  `pltAddend`: and without addend (`f@PLT+1` jumps into the stub).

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
encoder's fixups. The link oracle (`tests/link-oracle.sh`) assembles a sample program per code
model (`tests/LinkSample.lean`) that reaches undefined, global, hidden, local and hidden
undefined weak data, functions and thread-local symbols by every reference kind. It links them with
`gcc -no-pie`, with `gcc -pie -Wl,-z,text`, and as a shared library with
`gcc -shared -Wl,-z,text` plus a PIE harness that interposes the library's global data,
function and thread-local symbols. The same is done for a shared library built with `iePic`
(initial-exec TLS), whose `R_X86_64_TPOFF64` GOT relocations must survive linking, so the
harness reads thread-pointer offsets the loader filled in. It checks that no output has
`TEXTREL` and runs the harnesses, which compare every access with what C computes (interposed
definitions win under `pic`; the weak symbol's address is 0). It also checks that each negative
sample, which the checker rejects, fails to link: absolute references in PIE/PIC, a direct
reference to a preemptible or undefined weak symbol, `jrcxz` to a global symbol out of reach,
and `leaq s@gottpoff(%rip)` in a PIE.

**PIC and interposition harness.** `tests/pic-harness.sh [quick|long] [SEED]` (generator
`tests/PicHarness.lean`) tests generated shared libraries against GCC-compiled code. Per
variant it generates `libgen.so` with the program layer under `pic` (every reference through
`CodeModel.dataAddr`, `dataLoad`, `funcAddr`, `call` and `tlsAddr`; the program passes
`Program.check` and `Program.checkLink .pic`). The library defines *own* symbols: data,
functions and thread-local data, each global or weak, of default, protected or hidden
visibility, and interposed by nobody, by the executable, by `libint.so` (a C library loaded
before `libgen.so`) or by both. For each own symbol it has accessor functions that take its
address, load it, call it or compute its thread-local address. It also refers to the
executable's and another C library's (`liboth.so`, a `DT_NEEDED` of `libgen.so`) data,
functions and thread-local data, to libc's `strlen` (called on a string in the library's
`.rodata`, and its address taken) and `environ`, and to undefined weak data and functions,
hidden or default, that are absent or defined in the executable or in `liboth.so`. A writable
table `lx_ptrs` holds an absolute 64-bit word (a dynamic relocation) for each data and function
symbol. Variant 0 has every combination of kind, binding, visibility and interposer (72 own
symbols) and every kind of weak reference; the others are random (seeded). Quick mode, in CI,
runs variant 0 and 5 random variants; long mode, nightly, runs 60 random ones.

All libraries are linked with `-Wl,-z,text`. `main.c` is built three ways: a `-fno-pie
-no-pie` and a `-fPIE -pie` executable linked against `libint.so`, `libgen.so` and `liboth.so`
in that order, and a PIE that links `libint.so` and `liboth.so` and `dlopen`s `libgen.so`
(`RTLD_NOW`, local). Each runs with lazy and with eager (`LD_BIND_NOW`) binding. The checks:

* no output has `TEXTREL` (`readelf -d`), and the executables need `libint.so` before
  `libgen.so`;
* `libgen.so` has a GOT or PLT relocation (`R_X86_64_GLOB_DAT`, `JUMP_SLOT`, `DTPMOD64`)
  against each preemptible own symbol, and none against a protected or hidden one;
* a default-visibility own symbol: what the library's loads, calls and TLS accesses see is the
  interposer's (the executable's before `libint.so`'s) when there is one, and otherwise the
  library's definition. The address the library computes is the address C computes, `&s`, also
  when `&s` is a copy relocation or a canonical PLT entry in the `-no-pie` executable (in the
  `dlopen` build, `dlsym`). The function-pointer call and the `lx_ptrs` word agree;
* a protected or hidden own symbol: the library's own accesses see its own definition even when
  the executable or `libint.so` defines the name, and its address differs from the interposer's
  `&s`. Without an interposer, `dlsym` finds a protected symbol at the library's address and
  no hidden one. A C call `s()` reaches the first definition in the global scope;
* stores through the library's address are seen by its loads and, where they are the same
  object, by C;
* external references: the library's addresses, loads, calls and TLS addresses equal C's
  `&x`, `x`, `x()`; `strlen` returns the length, and its address is C's `&strlen`;
* undefined weak symbols: the address is 0 when absent (for the GOT slot and the `lx_ptrs`
  word), and otherwise the definition's address and value.

**Protected symbols and executables.** An executable that refers directly to protected data of
a shared library needs a copy relocation, and one that takes the address of a protected function
in position-dependent code needs a canonical PLT entry; the library's own direct references
(the code model's, since protected symbols are not preemptible) would miss both. GNU `ld` 2.41
rejects such links ("copy relocation against non-copyable protected symbol", "non-canonical
reference to canonical protected function"), also for a library built by GCC 11 (which reaches
protected data through the GOT). The harness checks that such an executable (`prot-data.c`,
`prot-fn.c`) either fails to link with one of these messages or runs with agreeing addresses.
A `-fPIE` executable taking a protected function's address uses its GOT slot and links. With
older linkers that accept the copy relocation, accesses would silently diverge: export data as
protected only to code that reaches it through the GOT. `ld` also keeps a symbolic
`R_X86_64_64` (not `R_X86_64_RELATIVE`) for an absolute data word against a protected symbol;
the loader binds it to the library's definition, which the harness checks.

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
  when the linker binds the call locally);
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
target, and the stub's own indirection is not modelled. The TLS modifiers are the offsets and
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
* `call_correct`: the code pushes the return address and jumps to `bind sym`;
* `tlsAddr_static_correct`: whenever the TLS model is static (local-exec or initial-exec:
  under `nonPic` and `pie`, `tlsModel_exec`, and under `pic` with `iePic`), the code leaves the
  symbol's address in this thread, `tlsAddr sym`, in `dst`.

They follow from one theorem per sequence, each proved for all 16 registers by `cases` (`absAddr_runs`, `ripAddr_runs`, `gotAddr_runs`,
`absLoad_runs`, `ripLoad_runs`, `gotLoad_runs`, `directCall_runs`, `pltCall_runs`,
`localExec_runs`, `initialExec_runs`) and from `Wf.bind_local` for the direct ones.

General- and local-dynamic TLS are proved at the call boundary, in `Link/Tls.lean` (see
"Tls.address" under "Building blocks"), since `__tls_get_addr` is outside the unit and Kraken
cannot run it: `localDynamic_correct` and `generalDynamic_correct` show the code reaches
`__tls_get_addr` in a System V entry state with `%rdi` pointing to the GOT's `tls_index` pair,
and that from every return state satisfying its ABI contract (`TlsGetAddrRet`, the premise of
an inner implication, not a hypothesis) the symbol's address ends up in `%rax`; the loader
assumption is that the pair is filled (`TlsIndexFilled`). The general-dynamic theorem is about
the sequence without its two padding prefixes, which Kraken holds as data and does not execute
(`docs/KRAKEN.md`, milestone 10 gap 1); `tests/tls/bytes.sh` checks the padded bytes.
The link oracle runs both.

**Range theorems** (`Range.lean`):

* `CodeModel.kindOk cm pre`: the relocation kinds the rules allow for an indirect (`pre`) or
  direct symbol. 8- and 16-bit kinds are excluded; `R_X86_64_32`/`_32S` are allowed only
  under `nonPic`, and like `R_X86_64_PC32`/`_PC64` only for direct symbols.
* `LinkModel.SmallModel` is the small-model assumption. The direct names' bindings, the PLT
  entries, the GOT slots and the patched fields lie in one window of `2 ^ 31 − 2a` bytes, which
  starts at `a` under `nonPic`. An indirect name's binding may be anywhere canonical: a
  small-model executable may call a DSO function mapped far away, since only its PLT entry
  need be in reach. Addends are at most `a`, and TLS offsets are within `2 ^ 31 − a` of zero.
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

Frames (`FrameConfig`, `Frame.layout`, the red zone, `Frame.enter`/`Frame.leave`, the frame
invariant, CFI, the dynamic area) are specified in [`FRAMES.md`](FRAMES.md), and the calling
convention (`Call.classify`, varargs) in [`CALLS.md`](CALLS.md). The stack protector is
milestone 11.

## Building blocks

Each building block is a `Verified G` fragment (`LeanX86Asm/Verified.lean`): Kraken directives,
CFI, explicit `Clobbers`, and a contract proved as a Kraken `FragmentSpec` for every layout.
The contract's postcondition comes with `Clobbers.Agree c s s'`: every general-purpose
register, vector register (whole `%zmm`), the status flags and DF not named in `c` are as
before, and so are the `%fs`/`%gs` bases.

A block that refers to labels outside itself (a jump table in `.rodata`, a constant-pool entry
in `.rodata.cst*`, the case labels a dispatch jumps to) is a `Linked G` fragment instead
(`LeanX86Asm/Linked.lean`, "Linked fragments" below): its contract holds at every position of
every link unit that resolves those labels, with the table or pool bytes an explicit
memory-image conjunct of the precondition. Fragments compose with `Verified.seq` and, for
linked ones, `Linked.seq`, `Verified.thenLinked` and `Linked.thenVerified`.

Blocks in this section: `Block.copy`/`Block.set`, `Jump.table`, `Const.loadFloat` and the
constant pool, `Const.zero`, the builtins (`bswap`, `clz`, `ctz`, `trap`, `fabs`, `fneg`),
`Select`, the atomics and `Tls.address`. Not available yet: `fmin`, `fmax` and the unsigned integer/floating-point
conversions, which need scalar SSE instructions Kraken lacks (`STATUS.md`, milestone 6). When
floating-point arithmetic blocks arrive, their theorems assume the default environment (round
to nearest even, exceptions masked, no DAZ or FTZ), as Kraken has no MXCSR state; `fabs`,
`fneg` and the loads are bit operations, which MXCSR does not affect.

### Builtins

`import LeanX86Asm.Builtin.Spec` (code in `LeanX86Asm.Builtin`). Integer builtins on
general-purpose registers at width `w : OpWidth` (`.w16`, `.w32`, `.w64`; `cmov`, the bit scans
and the counts have no 8-bit form), and `trap`.

```lean
Builtin.bswap    (w : OpWidth) (r : Reg64) : Verified Unit
Builtin.clz      (lzcnt : Bool) (w : OpWidth) (dst src tmp : Reg64) : Except String (Verified Unit)
Builtin.ctz      (bmi1 : Bool)  (w : OpWidth) (dst src tmp : Reg64) : Except String (Verified Unit)
Builtin.clzLzcnt (w) (dst src)            Builtin.clzBsr (w) (dst src tmp) (h : tmp ≠ dst)
Builtin.ctzTzcnt (w) (dst src)            Builtin.ctzBsf (w) (dst src tmp) (h : tmp ≠ dst)
Builtin.trap     : Fragment
Builtin.trapTerminal (G : Type) : Builtin.Terminal G
```

`clz`/`ctz` pick the one-instruction form when the feature is enabled (pass whether
`Feature.lzcnt`/`Feature.bmi1` is in the compilation's feature set: on a CPU without it,
`lzcnt`/`tzcnt` silently execute as `bsr`/`bsf`), else the baseline form, and fail (`.error`)
if the baseline form's scratch register is the destination or `%rsp` (the unconditional
`movl` to the scratch register would destroy the stack pointer).

**Common contract.** The ghost is `Unit`, the precondition `True` (no memory is accessed;
`%rsp` is not special, but using it as `dst` or `tmp` is the caller's problem). The
postcondition is `Builtin.Result w dst v s s'`:

* `s'.regs.get64 dst = mergeLow w (s.regs.get64 dst) v`: `dst` is written as a `w`-bit
  register: at 64 bits it is `v`; at 32 bits `v` zero-extended (bits 63:32 cleared); at 16 bits
  bits 63:16 keep their value from before the block;
* memory is unchanged (`s'.dmem = s.dmem`);

plus `Clobbers.Agree` for the clobbers below. `lowBits w x` is the low `w` bits of `x`.

| Block | Code | `v` (the result's low `w` bits) | Clobbers | Theorem |
|---|---|---|---|---|
| `bswap .w16 r` | `rolw $8, %r16` | `byteSwap .w16 (lowBits w r)` | `r`, flags | `bswap_spec` |
| `bswap .w32/.w64 r` | `bswap %r` | `byteSwap w (lowBits w r)` | `r` (flags unchanged) | `bswap_spec` |
| `clzLzcnt w dst src` | `lzcnt %src, %dst` | `(lowBits w src).clz` | `dst`, flags | `clzLzcnt_spec` |
| `ctzTzcnt w dst src` | `tzcnt %src, %dst` | `(lowBits w src).ctz` | `dst`, flags | `ctzTzcnt_spec` |
| `clzBsr w dst src tmp` | `bsr %src, %dst; movl $(2w-1), %tmp32; cmovz %tmp, %dst; xor $(w-1), %dst` | `(lowBits w src).clz` | `dst`, `tmp`, flags | `clzBsr_spec` |
| `ctzBsf w dst src tmp` | `bsf %src, %dst; movl $w, %tmp32; cmovz %tmp, %dst` | `(lowBits w src).ctz` | `dst`, `tmp`, flags | `ctzBsf_spec` |

(`src`, `r` and so on stand for the registers' values before the block.)

* `byteSwap w x` reverses the bytes of `x` (`__builtin_bswap16/32/64`). Kraken's 16-bit `bswap`
  is undefined, as in the SDM, so 16 bits use a rotate. `rolw $8` sets CF to bit 0 of the
  result and leaves OF undefined (SF, ZF, AF and PF are unchanged, but the contract clobbers all
  the status flags).
* `BitVec.clz`/`BitVec.ctz` (Lean core) are the leading/trailing zero counts with **the operand
  width `w` at zero** (`BitVec.clz_def`, `BitVec.ctz_zero`); GCC's `__builtin_clz`/`ctz` are
  undefined there.
* **Aliasing.** `src` may equal `dst` and, in the baseline forms, `tmp` (it is read first);
  `tmp` must differ from `dst` (the `h` argument), and `clz`/`ctz` reject `tmp = %rsp`. `tmp`
  is unused (and unchanged) in the `lzcnt`/`tzcnt` forms.
* **Features.** `lzcnt` needs `Feature.lzcnt` and `tzcnt` needs `Feature.bmi1`; the checker
  rejects them otherwise (`featureDisabled`). The baseline forms need none.
* **The baseline forms at zero.** `bsr`/`bsf` set ZF exactly when the source is zero; `movl`
  does not change the flags, so `cmovz` copies the scratch register (`2w - 1` for clz, then
  `xor (w - 1)` gives `w`; `w` for ctz). At 32 and 64 bits the result does not depend on what
  `bsr`/`bsf` leave in `dst` at zero (the SDM: undefined; Kraken: unchanged), since `cmovz`
  writes all of it; at 16 bits `cmovz` writes only bits 15:0, and the proof uses Kraken's
  "unchanged" for bits 63:16.

**`trap`** is `ud2`. It has no fall-through, so no `Verified` contract: its theorems are
`step_ud2` (the step at a `ud2`, at any index of any program, is Kraken's `#UD` fault,
`Effects.invalid_opcode`, behind the execute-permission check), `ud2_stuck` (so it has no
successor state in the step relation), `eventually_of_ud2` (a run at a `ud2` has ended:
anything it eventually reaches holds there) and `trap_no_fallthrough` (no `FragmentSpec` of
the trap has a satisfiable precondition). Its clobbers are empty: nothing changes before the
fault. On Linux the fault is delivered as `SIGILL`.

Its composable contract is a **terminal** one. `Builtin.Terminal G` is a fragment (label-closed,
with clobbers) whose contract says that from `pre`, the run reaches a `ud2` of the fragment
(`AtUd2 prog st`: `pc` is the address of a `ud2` directive), in a state related to the initial
one by `post` and agreeing outside the clobbers. At such a state the next step is the `#UD`
fault (`AtUd2.faults`) and there is no successor (`AtUd2.stuck`). `trapTerminal G` is `trap`
with precondition `True` and `post s s' := s' = s`. Terminal fragments compose:

* `Verified.seqTerminal a t h`: a `Verified` fragment followed by a terminal one (with `h`, the
  first's postcondition gives the second's precondition at the induced layouts) is terminal;
* `Terminal.run_in t (hsub : Sub t.prog W i)`: inside any program `W` that contains `t` at
  index `i` (at the induced layout; `LeanX86Asm.Guarded`), a run of `W` from `t`'s start reaches
  a `ud2` of `W`. This is the form for a trapping arm reached by a jump, such as a bounds check's
  `ja .Ltrap` (`AtUd2.sub` transports the `ud2` along `Sub`).

**Not provided yet** (see `STATUS.md`): `fmin`/`fmax` and the conversions between
`uint32`/`uint64` and `float`/`double` need scalar SSE arithmetic, comparisons and
conversions, which neither Kraken nor the encoder has (kim-em/lean-x86-float#1).

### `fabs` and `fneg`

`import LeanX86Asm.Builtin.Float`. The sign-bit operations on the `float` (`.f32`) or `double`
(`.f64`) in the low lane of `%xmm{dst}`:

```lean
Builtin.fabs (fw : FloatWidth) (dst : LegacyXmm) (tmp : Reg64) (scr : LegacyXmm) :
  Except String (Verified Unit)
Builtin.fneg (fw : FloatWidth) (dst : LegacyXmm) (tmp : Reg64) (scr : LegacyXmm) :
  Except String (Verified Unit)
```

The mask is built in the general-purpose scratch `tmp`, moved to the vector scratch `scr` and
applied with a legacy SSE bitwise operation, so the fragment is closed (no constant pool, no
labels, no memory) and changes no flags:

| Block | Code |
|---|---|
| `fabs .f32` | `movl $0x7fffffff, %tmp32; movd %tmp32, %scr; andps %scr, %dst` |
| `fneg .f32` | `movl $-0x80000000, %tmp32; movd %tmp32, %scr; xorps %scr, %dst` |
| `fabs .f64` | `movq $-129, %tmp; bswapq %tmp; movq %tmp, %scr; andpd %scr, %dst` |
| `fneg .f64` | `movl $0x80, %tmp32; bswapq %tmp; movq %tmp, %scr; xorpd %scr, %dst` |

The 64-bit masks are byte swaps of short immediates (`0xffffffffffffff7f` swaps to
`0x7fffffffffffffff`, `0x80` to `0x8000000000000000`), so there is no 10-byte `movabs`.
GCC uses a 16-byte constant-pool mask and `andps`/`xorps` with a memory operand instead, which
must be 16-byte aligned (`#GP` otherwise; Kraken checks this); the register form needs no
alignment, no `.rodata` and no relocation.

**Contracts** (`fabs_spec`, `fneg_spec`; `fabsVerified`, `fnegVerified` for a proof `scr ≠ dst`),
for both widths and every choice of registers with `scr ≠ dst`:

* `fabs`: `%zmm{dst}` becomes `absValue fw old = old.replaceLow (old[127:0] &&& absMask)`, with
  `absMask` `0x7fffffff` or `0x7fffffffffffffff` zero-extended to 128 bits. The low lane loses
  its sign bit and keeps its other bits (`absValue_lane`); the rest of bits 127:0 is cleared,
  as with GCC's 16-byte mask.
* `fneg`: `%zmm{dst}` becomes `negValue fw old = old.replaceLow (old[127:0] ^^^ signMask)`. The
  low lane's sign bit flips (`negValue_lane`); the rest of bits 127:0 is kept.
* Bits 511:128 of `%zmm{dst}` are kept (`absValue_hi`, `negValue_hi`; legacy SSE).
* Memory is unchanged, and so is everything outside `floatClobbers dst tmp scr = { gprs := [tmp],
  vecs := [scr, dst] }`: the flags, DF and the segment bases included.

These are exact bit operations on every input: `fabs` of a NaN is the NaN with the sign
cleared, and `fneg` flips the sign of NaNs, infinities and zeros, as C's `fabs`/`fabsf` and
unary `-` do (GCC compiles them to the same `andps`/`xorps`). The constructors reject
`tmp = %rsp` and `scr = dst` (with `scr = dst`, `andps %x, %x` would leave `%x` unchanged).
The harness (`tests/builtins/run.sh`) compares both against C on edge patterns (zeros,
infinities, quiet and signalling NaNs of both signs, subnormals, extremes) and random ones,
including the upper half of `%xmm{dst}` and every other register and the flags.

### `Const.zero`

`import LeanX86Asm.Const.Zero`. `Const.zero (dst : LegacyXmm) : Verified Unit` is
`xorps %xmm{dst}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become zero, which is +0.0 as a
`float` and as a `double`, and bits 511:128 and everything else, the flags included, are
unchanged (`zero_spec`; clobbers `{ vecs := [dst] }`). It is resolver-free
(`zeroProg_resolverFree`, by `rfl`), so `Const.zeroLinked dst = (zero dst).toLinked _` is the
same contract linked against every resolver at every position of every unit. `Const.loadFloat`
emits it for +0.0 (`Const.isPosZero`; not -0.0), where its result is `FloatConst.Loaded`
(`Const.zero_loaded`). It needs neither the pool nor a scratch register (unlike `xorl %eax, %eax; movd %eax, %xmm0`,
which also clobbers the flags).

### Select

`import LeanX86Asm.Select.Spec` (code in `LeanX86Asm.Select`). A conditional move on the flags
as they are before the block, for every condition code `cc : CondCode`.

```lean
Select.gpr (cc : CondCode) (w : OpWidth) (dst src : Reg64) : Verified Unit
Select.xmm (cc : CondCode) (dst src : LegacyXmm) (skip : Kraken.Label) : Verified Unit
```

**`Select.gpr cc w dst src`** is `cmov<cc> %src, %dst` at width `w` (16, 32 or 64 bits). The
postcondition is `Result w dst (gprValue cc w dst src s) s s'` with

    gprValue = if cc.interp s.status then lowBits w src else lowBits w dst

so `dst` is written as a `w`-bit register *whether or not the condition holds*: at 32 bits
bits 63:32 of `dst` are cleared even when it fails, at 16 bits they are kept. Clobbers: `dst`
only; the flags are unchanged. `dst = src` is allowed. There is no 8-bit `cmov`: select bytes
with the 16- or 32-bit form (the low byte of the result is the selected byte).

**`Select.xmm cc dst src skip`** is

    j<!cc> skip
    movaps %xmm{src}, %xmm{dst}
    skip:

since Kraken has no SSE blend. `skip` must be a fresh local label (it is defined by the
fragment, so the fragment is label-closed; the program checker rejects a label defined twice).
Postcondition: `s'.zmms.get512 dst = xmmValue cc dst src s` and memory unchanged, where
`xmmValue` is, if `cc` holds, `%zmm{dst}` with bits 127:0 replaced by bits 127:0 of
`%xmm{src}`, and otherwise `%zmm{dst}` unchanged: `movaps` copies all 128 bits (both `double`
lanes, all four `float` lanes), and, being legacy SSE, keeps bits 511:128 of `%zmm{dst}`.
Clobbers: `%zmm{dst}` only; the flags are unchanged. Only `%xmm0`–`%xmm15` (`LegacyXmm`: no EVEX
encodings). It branches, so it is not constant-time.

Theorems: `Select.gpr_spec`, `Select.xmm_spec`, and `CondCode.negate_interp` (`cc.negate`
holds exactly when `cc` does not). They hold for symbolic condition codes and registers (no
case split on either): the proofs step the instructions with `LeanX86Asm.Step`, which describes
each instruction's next state through `Reg64s.set64` and `mergeLow`.

**Tests** (both blocks): `lake test` (printed forms, feature gating, runs in Kraken's
semantics) and `tests/builtins/run.sh`, linked with GCC: every builtin against GCC's builtins
(and the defined result at zero) on edge and random values at every width, `Select` against C
ternaries for every condition code with the flags set by the trampoline or by a `cmp` of two
values, every register outside the clobbers (all general-purpose and `xmm` registers) and the
unclobbered flags preserved, `trap` raising `SIGILL`.

### Block.copy and Block.set

`LeanX86Asm.Block.Code` (code) and `LeanX86Asm.Block.Spec` (contracts). `Block.copy` copies
`n` bytes between two memory operands; `Block.set` fills `n` bytes with one byte value. Both
take a request and return `Except String (Verified G)`: an error lists every reason the
request is rejected.

```lean
structure Addr where base : Reg64; disp : Int := 0          -- disp(%base)
inductive Fill | imm (b : UInt8) | reg (r : Reg64)
structure CopyArgs where
  n : Nat; align : Nat := 1; src : Addr; dst : Addr
  scratch : Reg64 := .rax; repThreshold : Nat := 128; misaligned : Bool := true
structure SetArgs where
  n : Nat; align : Nat := 1; dst : Addr; fill : Fill
  scratch : Reg64 := .rax; repThreshold : Nat := 128; misaligned : Bool := true
def Block.copy (a : CopyArgs) : Except String (Verified CopyGhost)
def Block.set (a : SetArgs) : Except String (Verified SetGhost)
```

`align` is the known common alignment of the operand addresses. It matters only when
`misaligned` is false.

**Forms.** Sizes below `repThreshold` use the unrolled form. Larger sizes use the rep form.

* Unrolled. The move list `moves n align misaligned : List (Nat × Width)` gives offsets and
  widths in increasing order. `moves_tiles` proves it tiles `[0, n)`. Each move takes the
  widest of 8, 4, 2 and 1 bytes that fits in what is left. When `misaligned` is false, the
  width must also divide `align` and the offset, so every access is naturally aligned
  (`moves_aligned`). For example, 15 bytes are moved as 8, 4, 2 and 1 bytes. A copy is
  `mov sd+o(%src), %scratch` followed by `mov %scratch, dd+o(%dst)` per move. A set is one
  store per move, from the fill register or, for an immediate, from the scratch register,
  loaded first with `movq $(0x0101010101010101 * b), %scratch` (GNU `as` encodes it as
  `movabs`). `n = 0` emits nothing.
* Rep. `leaq sd(%src), %rsi` and `leaq dd(%dst), %rdi` come first. Each is omitted when the
  operand is already `0(%rsi)` or `0(%rdi)`. Then come `movl $(n/8), %ecx; rep movsq` and
  `movl $(n%8), %ecx; rep movsb`, each pair omitted when its count is 0. A set loads the
  replicated fill into `%rax` (`movq %fill, %rax` unless the fill is already in `%rax`, or
  `movq $imm64` for an immediate), then uses `rep stosq`/`rep stosb`.

**Fill.** `Fill.reg r` requires `r` to hold the byte replicated eight times (`rep8 b`,
`rep8_eq : rep8 b = b * 0x0101010101010101`), and the contract's precondition says so
(`Fill.Holds`). The block does not do the replication. A caller holding a single byte
multiplies it by `0x0101010101010101` (or uses an immediate fill).

**Clobbers.** The unrolled copy clobbers `[scratch]`. The unrolled set clobbers `[scratch]`
with an immediate fill and nothing with a register fill. The rep copy clobbers
`[%rsi, %rdi, %rcx]` and the rep set `[%rdi, %rcx, %rax]`. No form touches the status flags
or DF.

**Rejected requests** (`CopyArgs.errors`, `SetArgs.errors`):

* `align = 0`, `n ≥ 2^31`, or a displacement `disp + o` (for `o ≤ n`) outside the signed
  32-bit range;
* unrolled forms: a scratch register that is `%rsp` or the base register of an operand (for a
  set, only with an immediate fill, since a register fill uses no scratch register);
* rep copy: a destination based on `%rsi` when the source setup writes `%rsi` (that is, the
  source is not `0(%rsi)`);
* rep set: a fill in `%rdi` when the destination setup writes `%rdi`.

**Allowed register aliasing** (all accepted, and the unit tests and the harness run each
case):

* the source and destination share a base register (different displacements);
* the scratch register is `%rsi`, `%rdi`, `%rcx`, or any other register except the bases and
  `%rsp`;
* a rep copy with the source based on `%rdi` or `%rcx`, or with the destination based on
  `%rsi` when the source is `0(%rsi)`;
* a rep set whose fill is in `%rax`, `%rcx` or `%rsi` (or in `%rdi` when the destination is
  `0(%rdi)`), or whose destination is based on `%rax` or `%rcx`;
* a set whose fill register is its destination's base register. It is accepted because the
  code is correct; the precondition then requires the address (base plus displacement) to be
  computed from the fill pattern. The harness runs it into a low arena the driver maps at a
  fixed address (`fillIsBase`), with fill 0 (the register 0, the displacement the absolute
  address) and with fill `0xff` (the register all ones, the displacement one more);
* an operand based on `%rsp` (`-16(%rsp)`; in the unit tests).

**Contracts** (`CopyArgs.spec`, `SetArgs.spec`; proved for both forms, every size below
`2^31`, every alignment, every accepted register assignment and every layout):

```lean
structure CopyGhost where bs : List UInt8; R : Mem → Prop
def CopyArgs.pre (g) (s) := s.df = false ∧ g.bs.length = a.n ∧
  (s.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Owned a.n (a.dst.val s) ⋆ g.R)
def CopyArgs.post (g) (s s') :=
  s'.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Eq (g.bs.At (a.dst.val s)) ⋆ g.R
theorem CopyArgs.spec (h : a.ok = true) [WellFormedLayout a.prog] (g : CopyGhost) :
    FragmentSpec a.prog (a.pre g) (fun s s' => a.post g s s' ∧ a.clobbers.Agree s s')

structure SetGhost where b : UInt8; R : Mem → Prop
def SetArgs.pre (g) (s) := s.df = false ∧ a.fill.Holds g.b s ∧
  (s.dmem =⋆ Owned a.n (a.dst.val s) ⋆ g.R)
def SetArgs.post (g) (s s') := s'.dmem =⋆ Eq ((List.replicate a.n g.b).At (a.dst.val s)) ⋆ g.R
theorem SetArgs.spec (h : a.ok = true) [WellFormedLayout a.prog] (g : SetGhost) :
    FragmentSpec a.prog (a.pre g) (fun s s' => a.post g s s' ∧ a.clobbers.Agree s s')
```

`Addr.val a s` is `%base + disp` in `s`. The separating conjunction makes the source and
destination disjoint, so overlapping copies (`memmove`) are outside the contract. Adjacent
operands are fine and the harness runs them. The DF-clear precondition holds at every call
and return under the System V ABI. Memory outside the operands (`R`) is unchanged, and
`Clobbers.Agree` says every register outside the clobbers, the flags and DF are unchanged.

**Tests.** The unit tests (`tests/BlockTests.lean`) cover the move lists and their tiling for
every `n < 600` and alignment up to 16, the exact text of sample sequences, the clobbers,
`rep8`, every aliasing rule, and `Program.check` on each form. The GCC-linked harness
(`tests/blocks/run.sh [quick|full] SEED...`, generator `blocks-gen`) prints every block as a
function through `Program.print` after `Program.check`, assembles it with
`as --fatal-warnings`, and runs it from an assembly trampoline that sets every register and
the status flags. It compares the 4096-byte arena with GCC's `memcpy`/`memset` result, which
checks the destination, the unchanged source and the canaries. It also checks every
non-clobbered register, the status flags, DF and `%rsp`. Full mode runs every size 0 to 512
at every alignment 1 to 16 (one copy and one set each, with random forms, registers,
displacements and placement), plus the directed aliasing cases. CI runs full mode with one
seed, and the nightly job with ten.

Not done: 16-byte SSE moves in the unrolled form (only general-purpose registers are used),
and overlapping copies.

### Linked fragments

`LeanX86Asm.Linked` (`Linked G`) is the form of a building block that is not label-closed: it
refers to labels defined elsewhere (a table in `.rodata`, case labels in the function body, a
constant-pool entry). A `Linked G` has

* the `Fragment` for the code section (`prog`, `cfi`, `clobbers`), emitted with `items`;
* `data : List DataBlock`: out-of-line data the block owns, each a section, an alignment, a
  label and Kraken data directives (`dataSections` emits them). Data shared between blocks,
  such as the deduplicated constant pool, is emitted once by its owner and is not listed;
* `externs`: the labels it refers to that are defined outside it;
* `landingPads`: the labels it may reach by a CET-tracked indirect branch (a `Jump.table` under
  `Cet.endbr`: its cases). Each must start with `endbr64`; `Program.checkLandingPads` checks it
  (see "CET landing pads" below);
* `pre lv A g s` and `post lv A g s st`, over the layout `lv : WellFormedLayout prog` that the
  link unit induces on the fragment and an assignment `A : Label → Int64` of addresses to the
  external labels. `post` relates the initial machine data `s` to the final machine *state*
  `st` (pc included). A falling-through block says that `st.pc` is the address of its end at
  `lv`, `addrIn prog lv prog.length` (`Linked.FallsThrough`); a jump-table dispatch says
  `st.pc = A case`.
* `spec`: for every symbol resolver `R`, every unit `W` with a well-formed layout, every index
  `i` and layout `lv` with `Sub prog W i` (`prog` is `W`'s directives from `i`, at the same
  addresses: `lv` is the layout `W` induces), and every `A` such that `W` resolves each extern
  `l` to `A l` (`Resolves`): from every state satisfying `pre lv A g` at `W.addrOf i`, the unit
  linked against `R` (Kraken's `step1 (W.toExecutable.withResolver R)`, as in `Link.Runs`)
  reaches a state satisfying `post lv A g`, and everything `clobbers` does not name is
  unchanged (`Clobbers.Agree`, as in `Verified`). This is `LRuns R W i`.

`Linked.spec_mid` is the contract in a unit `pfx ++ (prog ++ rest)` at the induced layout
`midLayout pfx prog rest` (`Sub.middle`), `Linked.spec_start` at the start of `prog ++ rest`
(`Link.Runs`'s setting), and `Linked.spec_default` under the unit's own (default) resolver,
Kraken's plain `step1 W.toExecutable`. `addrIn p lv k` is the address of directive `k` of `p`
at `lv`; `Linked.addrIn_left`/`addrIn_right` relate the parts of an append to the whole.

**Encodability.** Kraken computes a displacement such as `l - .` in 64 bits; the instruction
encodes it in 32. So the linked blocks' preconditions require every encoded reference to fit
at the block's actual addresses in the unit (those of `lv`): `RipFits target next` for a
`%rip`-relative displacement (`target - next` a signed 32-bit value, `Fits32`, with `next` the
address of the end of the instruction: exactly the linker's `R_X86_64_PC32` check in
`Fixup.value`/`RelocKind.range`, `LeanX86Asm.Link.Range`, for a displacement that ends its
instruction), and `AbsFits a` for an absolute address held in a sign-extended 32-bit
displacement (`R_X86_64_32S`). The proofs do not use these conditions; they are in the
contracts so that a contract only covers layouts the assembler and linker can encode.

Memory images are explicit separation conjuncts of the precondition: `DataImage A ds a` is the
bytes of the data directives `ds` laid out from `a` (a `.byteArray` as its bytes, a `.word n e`
as the little-endian value of `e` with labels at `A` and `.` at the word), `emp` for none.

**Resolvers.** The contract holds linked against every resolver, so linked blocks run in the
same execution as code proved with `Link.Runs R` (in a PIC body, `R` is the link model's
`M.resolver`). `Link.Runs.thenLinked` (`LeanX86Asm.Link.Chain`) runs `Link.Runs` code and then
a linked fragment in one unit; `Link.gotLoad_then_loadFloat` is the example of a GOT load
(`CodeModel.dataLoad` of a preemptible symbol) followed by `Const.loadFloat`: both
`%rip`-relative references must fit from the ends of their instructions (the GOT slot from
directive 0's, the pool entry from directive 2's), and `%zmm{dst}` ends `FloatConst.Loaded`
relative to its value at the start (the GOT load keeps the vector registers,
`gotLoad_runs_mem`), so bits 511:128 are the initial ones. The linked blocks
use no relocation modifiers and are proved under an arbitrary `R`. A closed `Verified` fragment
is proved under the default resolver; `step1_withResolver_of_free` lifts its runs to every
resolver when its directives are `ResolverFree` (their semantics do not read the resolver:
true of every directive without a `.sym` modifier, and proved by `rfl` per directive for a
concrete instruction shape, registers and labels may be variables).

Kraken can run a non-closed fragment neither at a symbolic position nor with `kstep` (see
`docs/KRAKEN.md`, milestone 6 gaps), so the linked blocks are proved by stepping each
instruction by hand at index `i + k` (`step_at_withResolver`); that is why the contract holds
at every position.

**Composition.** `Verified.toLinked v hrf` (`hrf : ResolverFree v.prog`): a closed fragment as
a linked one with no externs, whose `pre lv` and `post lv` are `v`'s at the induced layout `lv`
(so a precondition may mention `v`'s own label addresses), lifted into the unit with `Sub`.
`Linked.seqWith a b P hP hft h`: `a` falls through (`hft`); `P`, a precondition at the whole
fragment's layout, gives `a`'s (`hP`) and, with `a`'s postcondition, `b`'s (`h`), each part at
the layout the whole induces on it (`layoutLeft lv`, `layoutRight lv`). `P` can state `b`'s
encodability conditions, which are about the layout and so cannot follow from `a`'s
postcondition. `Linked.seq a b hft h` is `seqWith` with `P` `a`'s precondition (`h :
Linked.Chains a b`); clobbers, data, externs and landing pads are unions/appends;
`seqWith_fallsThrough`. `Linked.thenVerified` and `Verified.thenLinked` take `P` likewise;
`Linked.weaken` and `Linked.comap` as for `Verified`. `tests/JumpTests.lean` has a select
(`Select.xmm`, resolver-free by `rfl`) followed by a constant load (`selectThenLoad`).

**CET landing pads.** `Program.checkLandingPads p pads` (`LeanX86Asm.Program.LandingPads`)
reports `missingLandingPad l` for each `l ∈ pads` not defined in a code section of `p` with
`endbr64` as the next item that occupies bytes (only labels, CFI, `.loc`, empty data and
`.p2align 0` may come between, in the same `Section` entry); a `lock endbr64` does not count
(`as` rejects it). It indexes every label's first definition in one traversal
(`Program.padIndex`), so it is linear in the program and the pads. `Program.check` and
`Program.checkLink` do not know which labels are indirect-branch targets, so a backend emitting
`Linked` fragments under CET runs this check with the union of their `landingPads`.

### Jump.table

`LeanX86Asm.Jump`: `table form cet jt cases r : Linked (Mem 64 → Prop)` is an indexed jump
through a table of labels; the ghost is the rest of memory.

* **Inputs.** `r : Regs`: the index register `r.idx` and a scratch register `r.tmp` (distinct,
  neither `%rsp`; `Regs.mk?` checks at run time). The index is the whole 64-bit value of
  `r.idx`: a 32-bit index must be zero-extended first (every 32-bit operation does).
  `jt` is the table's label (a local label, `.LJT…`); `cases` the case labels, entry `i` for
  index `i`; holes point at the default label. `form` and `cet` as below.
* **Code.** `form = .abs` (position-dependent code only, `Form.ofCodeModel .nonPic`):
  `jmp *jt(,%idx,8)`; the table is `.quad case` entries, 8-aligned. `form = .rel` (any code
  model; required for `pie` and `pic`): `lea jt(%rip), %tmp; movslq (%tmp,%idx,4), %idx;
  lea (%tmp,%idx,1), %idx; jmp *%idx`; the table is `.long case+4k-.` entries (`k` the entry's
  index, so `case+4k-.` is `case - jt`), 4-aligned. The word is written relative to itself
  (`Item.symPcRel32`'s shape) because the checker rejects a difference of labels in two
  sections (`c - .LJT`). The table is a `DataBlock` in `.rodata`.
  The code-model checker accepts the absolute form under `nonPic` and rejects it under
  `pie`/`pic` (`absoluteInPic`: the `jmp`'s 32-bit absolute displacement and the table's
  words); the relative form passes under all three.
* **CET.** `Cet.off`: plain `jmp`. `Cet.notrack`: `notrack jmp` (the jump is exempt from IBT,
  the usual choice for switch tables). `Cet.endbr`: plain `jmp`, and every case label's code
  must start with `endbr64` (`caseEntry cet` is the items to put there). Under `Cet.endbr` the
  cases are the fragment's `landingPads` (`Cet.landingPads`), and `Program.checkLandingPads`
  rejects a program in which one of them does not start with `endbr64` (the structural and
  link checkers accept it). Kraken ignores `notrack` and treats `endbr64` as a no-op, so the
  theorems are the same for all three; that a tracked jump lands on `endbr64` at run time is
  tested by the harness only.
* **Clobbers.** `.abs`: none. `.rel`: `r.idx` and `r.tmp`. Flags are not changed (`lea`, not
  `add`).
* **Precondition** (`Pre`, and `CodeFits` at the induced layout): `(get64 idx).toNat <
  cases.length`; for `.rel`, each `A c - A jt` fits in signed 32 bits (`EntriesFit`; the
  assembler and linker check it under the small code model); `dmem =⋆ DataImage A (entries
  form cases) (A jt) ⋆ R`; and the dispatch's references are encodable at its addresses
  (`CodeFits`): for `.abs`, `jt`'s address fits the `jmp`'s sign-extended 32-bit displacement
  (`AbsFits (A jt)`), for `.rel`, the `lea`'s displacement from its end (directive 1) to `jt`
  fits (`RipFits (A jt) (addrIn prog lv 1)`).
* **Effect** (`Post`): the next pc is `A cases[i]` for `i` the index, memory is unchanged, and
  every register and flag outside the clobbers is unchanged.
* **Theorems.** `Jump.table_jumps` (explicit statement for both forms, every register choice,
  every table length, every position in every unit and every resolver, with `CodeFits` at the
  unit's addresses as a hypothesis), from `Jump.code_runs`, `Jump.abs_runs` and
  `Jump.rel_runs`.
* **Bounds-checked variant.** `tableChecked form cet jt dflt cases r`: `cmpq $n, %idx;
  jae dflt` before the dispatch, with `n = cases.length < 2^31`. Any index is allowed; the next
  pc is `A cases[i]` if `i < n` (unsigned) and `A dflt` otherwise (`CheckedPost`); the flags are
  clobbered as well (`checkedClobbers`). The precondition also requires the `jae`'s 32-bit
  displacement from its end (directive 2) to `dflt` to fit (`RipFits`) and the dispatch's
  `CodeFits` at directives `2 + k`. Theorem `Jump.checked_runs`.

### Const.loadFloat and the constant pool

`LeanX86Asm.Const`: `FloatConst` is a `float` (`.f32 bits`) or `double` (`.f64 bits`) bit
pattern; there is no arithmetic, so NaN payloads, signalling NaNs, signed zeros and subnormals
are exact.

* **The pool.** `Pool` holds the constants interned so far and a label prefix (`.LCP`);
  `Pool.intern p c` returns `c`'s label (`.LCP{i}`, `i` its index) and the pool with `c`
  appended if it was new; `internAll` interns a list. `Pool.sections` emits the pool once per
  program: `.rodata.cst4` (`float`s, 4-aligned) and `.rodata.cst8` (`double`s, 8-aligned), each
  mergeable with the entry size set (`"aM",@progbits,4` / `,8`), so the linker also merges equal
  constants across objects; an empty one is omitted. Entries are a label followed by the bytes
  (`.byte`: mergeable sections allow only bytes, zero fill, labels and alignment).
  `SectionName` has no `.rodata.cst4`, so it is `FloatConst.rodataCst4`, a `.custom` section.
  `Pool.intern_intern` (interning again returns the same label and leaves the pool unchanged),
  `Pool.labelOf?_intern_self` (after interning, `c` is in the pool at the label returned),
  `Pool.labelOf?_intern` (interning never moves a constant) and `Pool.labelOf?_mem_sections`
  (every interned constant is in its section's items, its label directly followed by its
  bytes). That distinct indices give distinct labels is not proved (core Lean has no
  `Nat.toString` injectivity); `Program.check` rejects duplicate labels.
* **The load.** For +0.0 (`isPosZero c`: all bits clear, a `float` or a `double`),
  `loadFloat pool c dst` returns `zeroAt c dst _`, which is `xorps %xmm{dst}, %xmm{dst}`
  (`Const.zero`, above), and leaves the pool unchanged (`loadFloat_zero`). Otherwise (-0.0
  included) it interns `c` and returns `loadFloatAt l c dst` (`loadFloat_pool`), which is
  `movss l(%rip), %xmm{dst}` for a `float` and `movsd l(%rip), %xmm{dst}` for a `double`, for
  `dst : LegacyXmm` (`%xmm0`–`%xmm15`). The load is PC-relative and the label local, so it is
  the same under every code model. MXCSR plays no part in either form.
* **Clobbers.** `%xmm{dst}` only (`{ vecs := [dst] }`, `loadFloat_clobbers`), in both forms.
* **Precondition** (`loadFloat_pre`). For +0.0, `True` (no externals, no memory). For a pool
  load, `dmem =⋆ DataImage A [c.dir] (A l) ⋆ R`: the entry's bytes at the label; and
  `RipFits (A l) (addrIn prog lv 1)`: the label is within the signed 32-bit displacement of
  the end of the load, at its actual address in the unit (the linker would reject the
  relocation otherwise; the proof does not use it).
* **Effect** (`Post`, `FloatConst.Loaded`; `loadFloat_post`, `loadFloat_fallsThrough` for
  either form): falls through; bits 31:0 (`float`) or 63:0
  (`double`) of `%xmm{dst}` hold the pattern, the rest of bits 127:0 are zero, bits 511:128 of
  `%zmm{dst}` are unchanged (legacy SSE encoding); every other vector register, the
  general-purpose registers, flags, DF, segment bases and memory are unchanged.
* **Theorem.** `Const.loadFloatAt_loads` (explicit statement for every legacy register, every
  constant, every position in every unit and every resolver, with `RipFits` at the unit's
  address of the load's end as a hypothesis), from `Const.loadDir_runs`;
  `Const.loadFloatAt_fallsThrough`; for the `xorps` form, `Const.zero_spec` and `zeroAt`
  (`Const.zeroLinked`, weakened to `Post` by `zero_loaded`).

### Atomics

`import LeanX86Asm.Atomic.Spec` (1, 2, 4 and 8 bytes; code in `LeanX86Asm.Atomic.Code`),
`LeanX86Asm.Atomic.Wide` (16 bytes, `cmpxchg16b`) and `LeanX86Asm.Atomic.Lib` (libatomic calls).
The C11 atomic operations on an object at the memory operand `a = disp(%base)` (`Block.Addr`),
at width `w : Width` (`.W8` … `.W64`); `ord : Order` is the C11 memory order (`relaxed`,
`consume`, `acquire`, `release`, `acqRel`, `seqCst`; `Order.toNat` is the `__ATOMIC_*` value).

**What is proved, and what is not.** Kraken's semantics is sequential: one thread, no memory
model. A `lock`-prefixed instruction means the same as the unprefixed one (Kraken records the
prefix and gives it no effect), and `mfence` does nothing. So every theorem here is about one
thread running the block alone: it shows the block computes the right values (the object's new
value, the value returned, the success flag), not that it is atomic or ordered. Atomicity and
ordering rest on the SDM (Vol. 3A, "Multiple-Processor Management", the sections on locked
atomic operations and memory ordering: locked instructions and `xchg` with memory are atomic
and fully ordered; plain loads and stores of naturally aligned objects up to 8 bytes are
atomic; x86-TSO only lets a load pass an earlier store) and on the mapping below, which is
GCC's (checked by `tests/atomics/compare.sh`). The x86-TSO model is out of scope;
`tests/atomics/run.sh` tests atomicity and the seq_cst order under pthreads. Every object must be
naturally aligned (16-byte objects 16-byte aligned: `cmpxchg16b` faults otherwise, and the
16-byte contracts require it), which the theorems do not need for 1-8 bytes.

| operation | code | order dependence |
|---|---|---|
| load | `mov (a), %dst` | none |
| store | `mov %src, (a)` (relaxed, release); `xchg %src, (a)` (other orders) | `Order.plainStore` |
| exchange | `xchg %src, (a)` | none |
| add/sub/and/or/xor, result unused | `lock op %src, (a)`; nand: the `cmpxchg` loop | none |
| fetch_add | `lock xadd %src, (a)` | none |
| fetch_sub | `neg %src; lock xadd %src, (a)` | none |
| fetch_and/or/xor/nand | `mov (a), %rax; retry: mov %rax, %tmp; op %src, %tmp` (nand: `and`, `not`) `; lock cmpxchg %tmp, (a); jnz retry` | none |
| compare_exchange (strong = weak) | `mov (e), %rax; lock cmpxchg %des, (a); sete %res8; jz done; mov %rax, (e); done:` | none |
| thread fence | `mfence` (seq_cst); nothing (other orders) | |
| signal fence | nothing | |

Blocks (checked constructors, `Except String`, which reject a displacement that does not fit
and the register conflicts listed; the `…V` forms take the conditions as proofs). The ghost
`CellG w` is the object's value `v` and the rest of memory `F`; `CellG.Holds g a s` is
`s.dmem =⋆ Cell w (a.val s) g.v ⋆ g.F` (`Cell`: the `w` bytes at the address, little-endian).
Postconditions are about the initial state's address `a.val s`; `mergeLow w x v` is `x` with
its low `w` bits replaced by `v` (a 32-bit write zero-extends: Kraken's `Width` semantics).

* `Atomic.load w a dst` (`loadV`, theorem `load_spec`). Clobbers `dst`. Effect:
  `dst = mergeLow w dst₀ v`, memory unchanged.
* `Atomic.store w ord a src` (`storeV`, `store_spec`, from `storeMov_spec` and `xchg_spec`;
  rejected for an order C11 does not allow for a store, consume, acquire or acq_rel,
  `Order.storeOk`; `storeV` maps them to the seq_cst code). The other blocks take no order
  (load, exchange, read-modify-write, compare-exchange: the code is the same for every order),
  so there is nothing else to reject.
  Clobbers nothing for `mov`, `src` for `xchg` (it gets the old value). Effect: the object holds
  `low w src`.
* `Atomic.exchange w a src` (`exchangeV`, `xchg_spec`). Clobbers `src`. Effect: object
  `low w src₀`, `src = mergeLow w src₀ v`.
* `Atomic.rmw w op a src tmp retry` (`rmwV`, `rmw_spec`; nand via `fetchOpV`). Clobbers the
  flags (nand: also `%rax`, `tmp`). Effect: object `op.apply v (low w src)` (`RmwOp.apply`;
  nand is `~~~(v &&& x)`).
* `Atomic.fetchOp w op a src tmp retry`: add (`fetchAddV`, `fetchAdd_spec`) and sub
  (`fetchSubV`, `fetchSub_spec`, needs `src ≠ base`) clobber `src` and the flags and return the
  old value in `src`; and/or/xor/nand (`fetchOpV`, `loop_spec`; needs `src`, `tmp`, `%rax`
  distinct and `base ∉ {%rax, tmp}`) clobber `%rax`, `tmp` and the flags and return the old
  value in `%rax` (`mergeLow w rax₀ v`). Effect: object `op.apply v (low w src)`.
  **The loop's contract is total correctness in the sequential semantics**: the first
  `cmpxchg` compares the object with the value just loaded from it, so it succeeds and
  `jnz` falls through; `loop_spec` steps that single iteration, with no loop invariant. Under
  concurrency the loop may retry (another thread changed the object); each retry reloads the
  observed value into `%rax` and recomputes, which is the usual argument, not a theorem here.
* `Atomic.compareExchange w a e des res done` (`casV`, `cas_spec`; needs `des`, `res`,
  `a.base`, `e.base` not `%rax`, and `e.base ≠ res`). The ghost `CasG w` is the object's value
  `cur`, the expected slot's `exp` (a `w`-byte cell at `e`) and `F`, all separate. Clobbers
  `%rax`, `res`, flags. Effect (`CasResult`): if `exp = cur`, the object holds `low w des`,
  the slot keeps `exp`, and `res`'s low byte is 1; otherwise the object keeps `cur`, the slot
  gets `cur`, and `res`'s low byte is 0 (bits 63:8 of `res` kept: `sete`); `%rax`'s low `w`
  bits hold `cur`. Strong and weak are the same code: `cmpxchg` does not fail spuriously.
* `Atomic.fence ord` (`fenceV`, `fence_spec`). Clobbers nothing; the state is unchanged.

**16 bytes: libatomic by default.** Every 16-byte access goes through libatomic's 16-byte
entry points (`Atomic.libCall` with a 16-byte `LibSpec`, below), as GCC does even with `-mcx16`. The inline
`cmpxchg16b` blocks are an explicit opt-in (`inline16 := true` on `load16`, `store16`,
`compareExchange16`, `fetchOp16`; without it they are rejected, `requireInline16`), correct only
when **every** access to the object, in every unit and library, uses `lock cmpxchg16b`, that is,
with a runtime known to be compatible. The reason: `lock cmpxchg16b` is atomic only against
other locked accesses, and libatomic may implement a 16-byte object with a lock (whether it uses
`cmpxchg16b` depends on the libatomic build and the CPU); an inline access racing with a
lock-based libatomic access can tear the object or lose an update. The harness does not race
the two (the outcome is not deterministic).

**Read-only 16-byte objects.** `lock cmpxchg16b` writes the object even when it only loads
(with its own value), so the inline load needs writable memory; and libatomic's
`__atomic_load_16` may itself use `cmpxchg16b`, so it is not guaranteed not to write either. The
object of every 16-byte atomic load must be in writable memory, unless the runtime is known not
to write.

**Inline 16 bytes** (`LeanX86Asm.Atomic.Wide`; needs `Feature.cx16`, which `checkInstr` requires
for `cmpxchg16b`). Values are `BitVec 128` with the high half in `%rdx` (`%rcx`) and the low half
in `%rax` (`%rbx`) (`pair hi lo`); `Cell16 A v` is the 16 bytes at `A`; `Cell16G` is `v` and
`F`, and its `Holds` also asks for `isAligned 16 (a.val s)`. Every block is built on
`lock cmpxchg16b (a)` (`cx16_spec`: compares `%rdx:%rax` with the object, stores `%rcx:%rbx`
and sets ZF on a match, else loads the object into `%rdx:%rax` and clears ZF; the object is
written either way).

* `Atomic.load16 a true` (`load16V`, `load16_spec`; `base ∉ {%rbx, %rcx}`):
  `mov %rax, %rbx; mov %rdx, %rcx; lock cmpxchg16b (a)`. Clobbers `%rax`, `%rbx`, `%rcx`,
  `%rdx`, flags (`%rbx` is callee-saved: save it). Effect: `%rdx:%rax = v`, the object still
  holds `v`. It writes the object, so the object must be writable.
* `Atomic.store16 a retry true` (`store16V`, `store16_spec`; `base ∉ {%rax, %rdx}`), also the
  exchange: `retry: lock cmpxchg16b (a); jnz retry` with the desired value in `%rcx:%rbx`.
  Clobbers `%rax`, `%rdx`, flags. Effect: the object holds `%rcx:%rbx`, `%rdx:%rax` the old
  value `v`. Total correctness in the sequential semantics: at most two iterations (a first
  failure loads `v` into `%rdx:%rax`, which the second then matches); `store16_spec` steps
  both cases.
* `Atomic.compareExchange16 a e res done true` (`cas16V`, `cas16_spec`; `Cas16Regs`: bases and
  `res` not `%rax`/`%rdx`, `e.base ≠ res`): `mov (e), %rax; mov 8(e), %rdx; lock cmpxchg16b (a);
  sete %res8; jz done; mov %rax, (e); mov %rdx, 8(e); done:`, desired value in `%rcx:%rbx`.
  The expected slot is two quadwords (`Slot16`, low first, 8-aligned is enough). Clobbers
  `%rax`, `%rdx`, `res`, flags. Effect `CasResult16`, as `CasResult`; `%rdx:%rax` = the
  observed value.
* `Atomic.fetchOp16 op a lo hi retry true` (`fetch16V`, `fetch16_spec`; `Fetch16Regs`: `a.base`,
  `lo`, `hi` none of `%rax`, `%rbx`, `%rcx`, `%rdx`), every `RmwOp`, the operand in `%hi:%lo`:
  the `load16` code, then `retry: mov %rax, %rbx; mov %rdx, %rcx;` the operation on the halves
  (`add`/`adc`, `sub`/`sbb`, the bitwise ones on each half; nand: `and`, then `not` of each
  half) `; lock cmpxchg16b (a); jnz retry`. Clobbers `%rax`, `%rbx`, `%rcx`, `%rdx`, flags.
  Effect: the object holds `op.apply v (pair hi lo)` (128-bit arithmetic: `pair_add` and
  `pair_sub` relate the carry and borrow `add`/`sub` compute to it), `%rdx:%rax` the old value
  `v`. As for the narrow loop, in the sequential semantics the body runs once (`fetch16_loop`).

**libatomic** (`LeanX86Asm.Atomic.Lib`), for every 16-byte object (the default) and for sizes
other than 1, 2, 4, 8. A `LibCall` is the argument setup (`setupV`, a `Verified Unit`: afterwards
`%rdi`, `%rsi`, … in psABI order hold the arguments, memory is unchanged, only those registers
changed; it needs the operands' base and value registers not to be argument registers,
`SetupOk`) and `call sym@PLT` (a libatomic entry point is never defined in the unit). The
entry points are what gcc calls (observed as a black box):

`Atomic.libCall spec` builds the call from a `LibSpec`, which gives both the entry point
(`LibSpec.op`) and the arguments (`LibSpec.args`):

* the 16-byte entry points, values in register pairs (`val = (lo, hi)`): `.load16 obj o`
  (`__atomic_load_16(obj, order)`, result in `%rdx:%rax`), `.store16 obj val o`,
  `.exchange16 obj val o`, `.fetch16 op obj val o` (`__atomic_fetch_<op>_16`, old value in
  `%rdx:%rax`), `.compareExchange16 obj exp des o f` (`__atomic_compare_exchange_16(obj, exp,
  des, success, failure)`, flag in `%al`); the expected slot's address `exp` is a required
  argument and must not overlap the object;
* the generic ones, `n`-byte operands by address: `.load n obj ret o`, `.store n obj val o`,
  `.exchange n obj val ret o`, `.compareExchange n obj exp des o f`.

It is rejected for a displacement out of range, memory orders C11 does not allow
(`LibSpec.ordersOk`: a release or acq_rel load; a consume, acquire or acq_rel store; a
compare-exchange failure order that is release or acq_rel or stronger than the success order,
`Order.casOk`), an expected slot that visibly overlaps the object (same base register,
`casOverlap`, comparing the displacements modulo `2^64` as the address computation does, so 0
and `2^64` overlap; overlap through different registers cannot be seen, and the contracts
require the slot separate), a generic size of `2^64` or more (`sizeOk`; `2^64 - 1` is
accepted), or a base or value register that is an argument register (`SetupOk`). A `LibCall`
carries the proofs of `SetupOk`, `ordersOk` and `shapeOk` (displacements in range, `sizeOk` and
no visible overlap), so a directly constructed one meets them too.

The consumer places the call where `%rsp` is 16-byte aligned; it clobbers every caller-saved
register. The whole call is proved at the call boundary (`LeanX86Asm.Link.LibAtomic`):
`libCall_through` shows the setup and the call reach the entry point in a System V entry state
with the arguments in place (`LibEntry`), and each entry point's behaviour is a callee contract
(`Load16Ret`, `Store16Ret`, `Exchange16Ret`, `Fetch16Ret`, `Cas16Ret`, `LoadRet`, `StoreRet`,
`ExchangeRet`, `CasRet`, stated with the entry state's argument registers): `load16_through`,
`store16_through`, `exchange16_through`, `fetch16_through`, `cas16_through`, `load_through`,
`store_through`, `exchange_through`, `cas_through` show that in every return state satisfying
the contract (the premise of an inner implication, never a hypothesis) the object and the
results are the operation's, in terms of the caller's state, with `%rsp`, the callee-saved
registers, DF and the thread pointer back (`LibBack`). Each theorem takes `c.spec` equal to its
operation (`hc : c.spec = .fetch16 op obj val o`, …), which fixes both the entry point called
and the arguments, so no call can be proved against another entry point's contract. Each
contract starts with what the entry point requires (`Wide16Pre`: the 16-byte object 16-byte
aligned; `GenericPre`: every operand as long as the size `n` in `%rdi`), the theorems require it
of the caller (alignment; operand lengths `n`; `n < 2^64` follows from the `LibCall`) and show
the entry state meets it. `load16Ret_exists`: the load contract can be met from every aligned entry state
(`wide16Pre_example`: an aligned one). An object accessed through libatomic must be accessed only
through libatomic (it may use locks), which C does for the same sizes.

**Compared with `gcc -O2 -S`** (GCC 11 and 14, `tests/atomics/compare.sh`: the object accesses,
fences and libatomic calls, with the immediate order arguments and the size argument in their
registers at the call, of 443 of 444 functions are the same, including the 74 libatomic calls,
55 at 16 bytes and the generic ones at 24 bytes, a partial write of an argument register
invalidating its tracked value, and a string instruction (`movs`, `stos`, `lods`, `cmps`,
`scas`, any suffix and operands; `movs` with a register operand is a sign-extending move)
invalidating only the registers it writes (`%rsi`/`%rdi`; all with `rep`); the generated wrappers, and the driver's table, must be exactly
an independently computed set of every operation and C11-allowed order, including the inline
16-byte and generic ones; mutations of an order argument, a partial-register write and a dropped
wrapper, a row dropped from the driver's table alone, and an order unknown on both sides (which
never counts as a match, the diagnostic showing `%rsi` unknown on both) and string instructions
with explicit operands after the order or size is set (`scas`/`stos` making only `%rdi` unknown)
are self-tests that must be caught): the register choice differs (e.g. our
`fetch_add` returns the old value in `src`, gcc moves it to `%eax`; our loop's old value is in
`%rax`); the seq_cst thread fence is `mfence` here (the script checks it) and
`lock orq $0, (%rsp)` in gcc (both full barriers; PLAN.md asks for `mfence`).

**Tests.** `tests/atomics/run.sh` (atomics-gen: 518 functions, every operation, size 1-16 and
order C11 allows; atomics-gen also checks that invalid orders, sizes of `2^64` or more and
overlapping CAS slots are rejected, and all 36 compare-exchange order pairs, at 16 bytes and
generic, against a written-out table of the 14 C11 allows, the opt-in inline 16-byte blocks, the 16-byte libatomic calls and the generic ones at 16
and 24 bytes, checked by `Program.check`, `checkCodeModel .pie` and `checkInstr [cx16]`,
assembled with `as --fatal-warnings`): each function single-threaded against C (at 16 bytes,
fetch_add and fetch_sub across a carry and a borrow), then four pthreads racing on one object
(counters, per-thread bits with concurrent toggling of others, exchange conservation, CAS-loop
counters, torn-value checks for loads and stores, libatomic counters with C's generic CAS
racing; every load order C11 allows under contention), and the store-buffering litmus test,
which must never give `r0 = r1 = 0` with seq_cst stores or with the seq_cst fence. At 16 bytes
the libatomic functions race with C's 16-byte atomics and the inline ones only with each other.
Every thread has its own generator and counters, merged after the join.

### Tls.address

`LeanX86Asm.Tls`: `Tls.address cm syms sym dst iePic : Except String Access`, the address of
the thread-local `sym` in the current thread (`Tls.access`, when accepted: `address_ok`). An
undefined weak thread-local symbol (`nullableName`, possibly absent) is **rejected**: no TLS
sequence yields a null address for an absent symbol (ld resolves such a general-dynamic access
in an executable to the thread pointer plus 0, a valid address). Otherwise the model
(`Tls.model`) is `CodeModel.tlsModel cm (cm.preemptibleName syms sym) iePic`:

| | `nonPic`, `pie` | `pic` | `pic`, `iePic` |
|---|---|---|---|
| preemptible | initial-exec | general-dynamic | initial-exec |
| not preemptible | local-exec | local-dynamic | initial-exec |

The code is `Emit.tlsAddrSeq` ("Code models" above). `Access.result` is `dst` for the static
models and `%rax` for the dynamic ones; `Access.clobbers` is `dst` (and the flags for
initial-exec), and for the dynamic models every caller-saved register, every vector register and
the flags; `Access.symbols` is `__tls_get_addr` for the dynamic models. The dynamic models are
calls: they need `%rsp` 16-byte aligned. `iePic` (initial-exec in a shared library) needs the
library to be loaded at startup or the loader to have static TLS space for it.

* **Static models** (`address_static_correct`, from `tlsAddr_static_correct`, `localExec_runs`,
  `initialExec_runs`): under `Wf` and the loader assumptions (`%fs:0` holds the thread pointer,
  the GOT slot holds the TP offset), the code leaves `tlsAddr sym` in `dst`; `model_exec`: in an
  executable every accepted symbol gets a static model.
* **Dynamic models** (`LeanX86Asm/Link/Tls.lean`): `address_localDynamic` and
  `address_generalDynamic` reduce to `localDynamic_correct` and `generalDynamic_correct`.
  Both are stated at the call boundary (`LeanX86Asm.Link.CallOut`), since `__tls_get_addr` is
  outside the unit and Kraken cannot run it. From `DynPre` (aligned stack, DF clear,
  return-address slot and `d` reserved bytes owned below `%rsp`, the GOT pair `tlsgd sym` or
  `tlsld sym` filled by the loader, `TlsIndexFilled`, holding `module sym` and `dtpoff sym` or
  0), with the PLT resolving to `tga`: the code reaches `tga` in a System V entry state with
  `%rdi` pointing to the pair (`TlsCallEntry`, `tls_out`), and from **every** return state
  satisfying `__tls_get_addr`'s ABI contract (`TlsGetAddrRet`: `SysV.Ret`, `%rax` =
  `tlsBlock m + off`, the segment bases kept; the premise of an inner implication, not a
  hypothesis of the theorem) the rest of the sequence gives `DynPost` (`tls_back`):
  `%rax = tlsAddr sym`; `%rsp`, the callee-saved registers, DF, the segment bases and memory
  kept. The general-dynamic theorem is about `gdCore` (the `lea` and `call` without the
  padding): Kraken holds the prefixes as data bytes and does not execute them
  (`generalDynamic_padding`, `gdPrefix_not_executed`; `docs/KRAKEN.md`, milestone 10 gap 1).
  Both prefixed instructions carry `REX.W`, which overrides `0x66` (SDM Vol. 2A, 2.2.1.2). So
  the emitted general-dynamic code has no theorem of its own: that it runs as `gdCore` rests on
  the SDM and the byte check below. `tlsGetAddrRet_exists` shows the contract can be met from
  every entry state the code reaches, and `sampleModel_hyps` gives a link model meeting the
  theorems' link-model hypotheses, so the statements are not vacuous.
* **Bytes** (`tests/tls/bytes.sh`): the general-dynamic sequence assembles to
  `66 48 8d 3d` + `R_X86_64_TLSGD`, `66 66 48 e8` + `R_X86_64_PLT32 __tls_get_addr`
  (`data16 lea; data16 data16 rex.W call`, 16 bytes), local-dynamic to `48 8d 3d` +
  `R_X86_64_TLSLD`, `e8` + `R_X86_64_PLT32`, then `R_X86_64_DTPOFF32`: byte for byte what gcc
  emits (`objdump -dr`). gcc writes the padding as `data16` and `.value 0x6666; rex64`; we emit
  `.byte` directives with the same bytes.
* **Tests** (`tests/tls/run.sh`, tls-gen): accessors of a counter defined by the C executable, a
  variable of a C shared library and variables defined by the generated code (global, local,
  hidden), under all three code models, linked into a `-no-pie` executable, a PIE, a shared
  library linked (with initial-exec accessors), a general- and local-dynamic-only shared library
  `dlopen`ed (which must not have the `STATIC_TLS` flag), and `gen_pic.o` linked into a PIE (where ld relaxes general- and
  local-dynamic, which it only does for the ABI's exact sequences); in the main thread and two
  more, each accessor's address must be C's, the increments must reach the thread's own
  instance, and the instances must be distinct (each thread counting its own checks, merged
  after the join); no TEXTREL; lazy and eager binding. `Tls.address` must reject an undefined
  weak symbol under every code model, with and without `iePic`.

## Building blocks, encoder, peephole, JSON

TODO (milestones 3, 5–11): each building block's contract, the instruction forms the encoder
accepts, the observation relation of the peephole pass, and the JSON program format.
