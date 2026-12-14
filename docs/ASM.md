# The assembly program: a guide for backend authors

This document describes the types a compiler backend builds to target this library, and what
the library does with them. It is meant to be read instead of the Lean sources. The Lean
modules are:

| Module | Contents |
|---|---|
| `VerifiedAsm.Program.Basic` | `Arch`, sections, items, symbols, programs, data constructors |
| `VerifiedAsm.Program.Names` | name validity, quoting, local labels |
| `VerifiedAsm.Program.Print` | `Program.print`: GNU `as` source (architecture-neutral) |
| `X86Asm.Program.X86` | `x86_64 : Arch`: AT&T rendering, operand-form checks, modifier data words |
| `VerifiedAsm.Program.Check` | `Program.check`: structural errors (architecture-neutral) |
| `VerifiedAsm.Diagnostics` | the text of the structural errors (`Pos.describe`, `ErrorKind.describe`) |
| `VerifiedAsm.Json.Program` | the JSON format over an architecture's instruction codec: `Program.encodeJson`, `Program.decodeJson` (see *JSON*) |
| `X86Asm.Json.Program` | x86-64's instruction codec, and the format at `x86_64`: `Program.toJson`, `Program.fromJson` |
| `X86Asm.Interface` | `Target`, `check`, `CheckedProgram`, `print`, `emit` (see *The phase-safe API*) |
| `X86Asm.InlineAsm` | `parseTemplate`, `checkClobbers`: GNU inline-asm templates into checked instructions (see *Inline assembly*) |
| `X86Asm.Att.Parse` | `Att.parseInstr`: the pure AT&T parser for the printer's language, on the lexer `X86Asm.Att.Lex` (see *Inline assembly*) |
| `X86Asm.Sse.Step` | stepping lemmas for scalar SSE, register and memory sources; no builtins (see *Stepping scalar SSE*) |

The architecture-neutral modules (`VerifiedAsm.*`, the core library) are in the
`VerifiedAsm` namespace (names in `VerifiedAsm.Names`), the x86-64 ones in `X86Asm`, where
`X86Asm.Program` abbreviates `VerifiedAsm.Program x86_64` (and `Item`, `Section` likewise).
Instructions, registers, operands and constant expressions are Kraken's (`Instr`, `Operand`,
`AddrExpr`, `ConstExpr`, …, in the root namespace); this library does not define its own
instruction language.

## Overview

A program is a list of **sections** and a **symbol table**:

```lean
structure VerifiedAsm.Program (A : Arch) where
  sections : List (Section A)
  symbols  : List Symbol
  files    : List String := []      -- `.file n "name"` entries, numbered from 1
```

Each section has a name and a list of **items**: instructions, labels, data, alignment, line
information and CFI. The symbol table says, for each symbol, its binding, visibility, type and
how (or whether) it is defined here. Labels and symbols are related by name: a symbol defined
here "at a label" is defined at the label item of the same name.

The pipeline is: build an `X86Asm.Program` (in Lean, or as JSON: see *JSON*), run `check`
for a `Target` (which runs every checker and returns a `CheckedProgram`), then `print` it and
assemble the text with GNU `as`; `emit` does both, and the `lean-verified-asm` CLI does the same from
a JSON file (see *The phase-safe API* and *The CLI*).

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
  printCodeAlign : Nat → List String        -- align code, padding with no-ops only (no jumps; `AlignFill.explicit`)
  cfiOffsetAlign : Nat                      -- CFI offsets `as` factors are multiples of this
  cfiInitialCfaOffset : Int                 -- the CFA offset at `.cfi_startproc` (8 on x86-64)
  commentPrefix : String                    -- what starts a comment to the end of the line (`#`; AArch64 `//`)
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
  | align (log2 : Nat) (fill : AlignFill)   -- AlignFill: explicit | assembler
  | loc (file line column : Nat)
  | cfi (c : CfiDirective)
  | comment (text : String)
```

| Item | Meaning | Printed as |
|---|---|---|
| `kraken (.instr i)` | an instruction | `Arch.printInstr` (x86-64: Kraken's AT&T printer), after a tab |
| `kraken (.label l)` | defines `l` at the current offset | `l:` (quoted if needed) |
| `kraken (.byteArray b)` | the bytes of `b`, exactly | `.ascii "…"` lines (64 bytes each) when at least half the bytes are printable ASCII, else `.byte 0x..` lines (16 each) |
| `kraken (.word n e)` | an `n`-byte data word with value `e` (1, 2, 4 or 8 bytes) | `Arch.printWord`: `.byte`/`.short`/`.long`/`.quad e` |
| `zero n` | `n` zero bytes | `.zero n` (nothing for `n = 0`) |
| `align k .explicit` | pad to a multiple of `2^k` | in code, `Arch.printCodeAlign k` (x86-64: `.p2align 1, 0x90`, `.p2alignw 2, 0x9066`, `.p2alignl k, 0x00401f0f`, as far as `k` needs: at most one `nop`, at most one `xchg %ax, %ax`, then 4-byte `nopl 0(%rax)`; never `as`'s own fill, which jumps over large paddings); `.p2align k` in `@nobits` sections; `.p2align k,0` elsewhere |
| `align k .assembler` | pad to a multiple of `2^k`, with the fill the assembler chooses | `.p2align k` in every section (`.p2align 0` included): in code GNU `as` pads with its own multi-byte no-ops, starting with a `jmp` over the rest for large paddings (see "Alignment with the assembler's fill" below); zeros elsewhere |
| `loc f l c` | the following instructions come from line `l`, column `c` of file `f` | `.loc f l c` |
| `cfi c` | a call-frame directive | `.cfi_*` |
| `comment t` | a free-form comment or annotation; no bytes, no meaning | a tab, `Arch.commentPrefix` (`#` on x86-64), a space and `t` (`\t#` for an empty `t`) |

**Alignment with the assembler's fill.** `AlignFill` says who chooses the padding's bytes;
the padding's size is the same either way (from the offset to the next multiple of `2^k`), so
the layout, its bounds and theorems, the checker (`alignTooLarge`, symbol alignment, mergeable
sections, `jrcxz` spans), the landing-pad rule (only `align 0` is transparent) and the
peephole pass (alignment ends a chunk) treat both forms alike. Use `.assembler` to get the
padding a compiler driving `as` gets between functions; the object writer reproduces it. It
was characterised as a black box against GNU `as` 2.46 (the CI runner's), for every padding
below 512 at every alignment up to `2^9` and a sample up to `2^16 - 1`
(`tests/elf/asfill.sh`, `X86Asm.Elf.asCodeFill`):

* The `n`-byte no-ops it uses, `1 ≤ n ≤ 11`: `90`, `66 90`, `0f 1f 00`, `0f 1f 40 00`,
  `0f 1f 44 00 00`, `66 0f 1f 44 00 00`, `0f 1f 80 00 00 00 00`, `0f 1f 84 00 00 00 00 00`,
  `66 0f 1f 84 00 00 00 00 00`, `66 2e 0f 1f 84 00 00 00 00 00`,
  `66 66 2e 0f 1f 84 00 00 00 00 00`.
* `m` bytes of no-ops are the `m mod 11`-byte one (if any) followed by `m div 11` 11-byte ones.
* When the last directive in the section (in any earlier entry of it) that emitted anything
  was data (`.byte`, `.ascii`, `.zero`, `.long`, … — even an empty one, which the printer never
  writes) rather than an instruction, the fill starts with a 1-byte `90`. Labels, `.loc`, CFI,
  comments, section switches and alignments (either fill) do not change this.
* Of what is left, `m` bytes: `m ≤ 87`, just the no-ops; `88 ≤ m ≤ 129`, `eb m-2` and `m - 2`
  bytes of no-ops; `m ≥ 130`, `e9` with `m - 5` as a 32-bit displacement and `m - 5` bytes of
  no-ops. So paddings of 88 bytes (89 after data) or more begin with a jump over the rest.
* In data sections the padding is zeros, and in `@nobits` sections nothing.

Other `as` versions choose differently: 2.41 puts the 11-byte no-ops first (paddings up to 11
bytes, and 12 after data, are the same), so an object assembled by another version can differ
from the direct object in these padding bytes only. The choice also depends on `as`'s tuning
options (`-mtune`); the table is for the default. A maximum skip (`.p2align k,,max`) is not
supported.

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
`defCfaOffset off`, `offset reg off`, `restore reg`, `rememberState`, `restoreState`, and the
two relative forms `adjustCfaOffset delta` and `relOffset reg off`. Register operands are DWARF
register numbers, printed as numbers (`.cfi_offset 6, -16`). The frame code generates the
absolute forms (milestone 5).

The relative forms are measured from the current CFA offset, which `as` tracks through a
procedure (GNU `as` manual, "CFI directives"; module `VerifiedAsm.Cfi`): it starts at the
CIE's at `.cfi_startproc` (`Arch.cfiInitialCfaOffset`, 8 on x86-64: `%rsp + 8` after a call),
`.cfi_def_cfa` and `.cfi_def_cfa_offset` set it, `.cfi_adjust_cfa_offset` adds to it,
`.cfi_remember_state` saves it and `.cfi_restore_state` restores the saved one; the CFA
register does not matter. `.cfi_adjust_cfa_offset delta` is written as `.cfi_def_cfa_offset
(cfa + delta)`, and `.cfi_rel_offset reg, off` (the register is saved at `off` from the current
CFA register) as `.cfi_offset reg, (off - cfa)` (`Cfi.resolve`). The checker checks those
absolute forms, the object writer encodes them, and `as` chooses the CIE on them too: a
procedure starting with `.cfi_adjust_cfa_offset 8` shares a CIE with one starting with
`.cfi_def_cfa_offset 16`. Proved: resolving keeps the tracked state at every directive
(`Cfi.step_resolve`), so it is idempotent (`Cfi.resolveAll_resolveAll`); it leaves a procedure
without relative directives unchanged (`Cfi.resolveAll_of_absolute`); and `Cfi.relativeFrom`,
which rewrites `def_cfa_offset`/`offset` into the relative forms (the frames harness uses it),
is undone by it (`Cfi.resolveFrom_relativeFrom`).

**Comments.** `comment t` prints `t` as an assembler comment on a line of its own. It occupies
no bytes (`Item.zeroSize`, and every size bound counts it as 0) and has no effect on layout,
encoding or meaning: the object writer ignores it, the structural, code-model and hardening
checks treat it as absent (it may come between an alignment and the label it aligns, in
`@nobits` and mergeable sections, between a label and its landing pad, between the items of a
dynamic TLS sequence or the entries of a jump table, …), and the peephole pass optimises the
program as if it were not there (a comment inside a rewritten window is put before the
replacement). So a program with valid comments (`commentOk`) inserted anywhere is accepted
exactly when the program without them is, with the same errors, and gives the same direct
object (`--emit=obj`), plain and with `--peephole`; its source assembled by `as --64` (the
invocation the harnesses use) gives the same object too. Other `as` options can see comments:
with `-g` and no `.loc`, `as` attaches each instruction's source line number to it, so a
comment line changes the line numbers of the instructions after it (it adds no row of its
own); with `--multibyte-handling=warn` (and `--fatal-warnings`), a comment with a
non-ASCII character such as `café` is a warning (an error). Tested by `tests/comment-probe.sh`,
on the JSON corpus and every generator of the golden corpus (`scripts/golden.sh`; not the calls
harness). Its text must be one line of printable characters (`commentOk`: no ASCII
control character, which excludes line feed, carriage return, tab and NUL, nor `0x7f`; any
other Unicode is allowed), else `badComment`: the comment runs to the end of the line, so
nothing in it is read as assembly (`Print.item_comment`: the item prints as one line without
`\n` or `\r`). The leading tab matters: at the start of a line, `# 5 "file"` is read by `as`
as a line marker.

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
  labels, `.loc`, CFI, comments, empty zero fill and alignment items in between; the checker carries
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
  followed by ASCII letters, digits, `_`, `.` and `$`. Every other valid name is printed in
  double quotes with `"` and `\` backslash-escaped (`Names.quote`), wherever it appears: label
  definitions, symbol directives, data words. Names starting with `.` other than `.L`, names
  starting with `$`, and names starting with a digit are quoted.
* **`$` in names** (issue #39; C compilers emit it for GNU `$`-in-identifier code). GNU `as`
  (2.41 and 2.46, x86-64 ELF; 2.46 for AArch64) reads `foo$bar`, `a$1` and `w$` unquoted as
  names everywhere: in instruction operands (`movq foo$bar(%rip), %rax`, `call foo$bar@PLT`,
  `movq $a$1, %rax`, `jmp .L$x`), directives and data words. They are plain, so instructions
  may refer to them. A *leading* `$` is ambiguous with the AT&T immediate prefix: `as` rejects
  `movq $foo(%rip), %rax` and `call $foo`, and reads `movq $$foo, %rax` as the immediate
  `$foo`. Such names (`$foo`, `$1`, `$`) are quoted, `"$foo"`, which `as` accepts everywhere,
  under relocation modifiers too (`.long "$foo"@GOTPCREL`), so data words may refer to them
  also under a modifier (`Names.isDollarPlain`, an exception to `quotedNameUnderModifier`).
  Instructions may not (`quotedNameInInstr`), until Kraken gap 1 (quoting) is fixed: Kraken's
  `ATT.const` and branch printers write names raw, and Kraken's `Label` is a `String`, so the
  symbol type itself takes any name.
* **Instruction operands.** Kraken's instruction printer writes labels raw, so an instruction
  may only refer to plain names; the checker rejects others (`quotedNameInInstr`). Data words
  may refer to any valid name, except under a relocation modifier, where `as` misparses some
  quoted names (with `,`, `;` or `"`), so only plain names, and names that are plain but for a
  leading `$` (`Names.isDollarPlain`, printed `"$foo"`), are accepted there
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
  cet : Bool := false          -- --cet: emit Arch.cetNote
  shstk : Bool := false        -- with cet: declare SHSTK too
  declsAtUse : Bool := false   -- --decls-at-use: declarations where each symbol is first mentioned

def VerifiedAsm.Program.print {A : Arch} (p : VerifiedAsm.Program A) (opts : PrintOptions := {}) : String
```

The output is, in order:

1. `.file n "name"` for each entry of `files`;
2. symbol declarations (see *Symbols*), in symbol-table order (but see `declsAtUse` below);
3. each section fragment: its `.section` directive, then its items;
4. `.size` and `.comm` directives;
5. `.section .note.GNU-stack,"",@progbits`, always, so the stack is never executable by
   default;
6. with `cet`, `Arch.cetNote`; for x86-64 a `.note.gnu.property` section (`"a",@note`, 8-byte
   aligned) holding one `NT_GNU_PROPERTY_TYPE_0` note owned by `GNU` with the property
   `GNU_PROPERTY_X86_FEATURE_1_AND` (`0xc0000002`, 4 bytes, padded to 8) whose value is IBT
   (bit 0), plus SHSTK (bit 1) when `PrintOptions.shstk`.

**Declarations at first use** (`declsAtUse`, the CLI's `--decls-at-use`). Step 2 is spread
over the sections: each symbol's declarations (`.globl`/`.weak`/`.local`, the visibility and
`.type`) are printed immediately before the first item that mentions it: its label, or an
instruction or data word referring to it (`Arch.instrRefs`, `Arch.wordShape`). The
declarations of symbols no item mentions (commons and imports nothing refers to, …) follow the
sections, in symbol-table order, before the `.size` and `.comm` directives, which stay where
they are. GNU `as` creates symbols in source order, so with the declarations up front every
symbol is created before any section symbol. At first use the order is closer to a compiler's
output, where section symbols, untyped local symbols and `_GLOBAL_OFFSET_TABLE_` are usually
created among the program's symbols, but it is not guaranteed to give the same indices: a
compiler may declare less or elsewhere. For example, GCC writes no `.globl ext` for an
undefined `ext` reached only through `ext@GOTPCREL`, so `as` creates `_GLOBAL_OFFSET_TABLE_`
before `ext` at that instruction, while here `.globl ext` precedes the instruction and `ext`
comes first. Every declaration still precedes every use, so each symbol's attributes (value,
size, type, binding, visibility, section) and every non-debug section and relocation are the
same. Two orders can change: the symbol table's, and, with line information (`.loc`) and
sized functions declared in another order than they are first mentioned, the order of the
`DW_TAG_subprogram` records GNU `as` 2.46 adds to `.debug_info` (and with them `.debug_str`
and `.rela.debug_info`), which follow the order in which the functions' symbols are created.
`tests/json/run.py` checks this on every fixture and generated program: the object of the
source printed with `--decls-at-use` against the default one, through `tests/elf/compare.py`,
which counts the named symbols as a multiset and compares the line rows and the compilation
unit's attributes but not the subprogram records nor the debug sections' bytes. The data
oracle checks its `u-…` and `a…` programs against the same model, symbol by symbol. The direct object (`--emit=obj`) has the object writer's
own symbol order ("Direct ELF output", **Symbols**: section symbols first, then local symbols,
then global ones), which is neither of these: for `tests/json/valid/debug_lines.json`, for
instance, `as` puts the local `twice` before the debug sections' section symbols, and
`encodeObject` puts the section symbols first. `compare.py` compares the symbols as a
multiset, so this order is not checked. The CLI refuses `--decls-at-use` with `--emit=obj`
(exit 1).

`Interface.print` sets `shstk` exactly when the shadow-stack check finds every function
compatible (`Hardening.shstkCompatible`, see "Hardening"). Some `as` builds also add their own
"x86 ISA used" property note to the same section, so the object then holds two property notes.
The linker ANDs the property over its inputs, so one object without it (C compiled without
`-fcf-protection`) clears IBT and SHSTK in the output.

The printer does not check the program; it is faithful on programs `Program.check` accepts.

## Checking

`VerifiedAsm.Program.check : VerifiedAsm.Program A → List CheckError`, where

```lean
structure CheckError where
  pos : Pos          -- .section si | .item si ii | .symbol i | .file i  (indices from 0)
  kind : ErrorKind
```

returns every structural error, grouped by kind of check (sections, items, labels, symbols,
references, files). The CLI prints an error as `Pos.describe` and `ErrorKind.describe` write it
(`VerifiedAsm.Diagnostics`), and `toString` on an `X86Asm.Error` does the same: that text,
line breaks included, is what milestone 13 kept byte for byte. `toString` on a `CheckError`
itself is plain `repr`, with the qualifiers `VerifiedAsm.Pos.`, `VerifiedAsm.ErrorKind.` (they
were `X86Asm.`) and `repr`'s line breaks for those lengths. `Program.wellFormed p` is
`p.check.isEmpty`. A well-formed program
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
  `badCfiOffset`). The two cases differ in `as`: an unaligned register save offset is an
  error ("register save offset not a multiple of 8"), while an unaligned negative CFA offset
  is factored by the data alignment and rounded silently. A relative directive's operands are
  in that range, and the absolute directive it resolves to (see *Items*, CFI) passes the same
  checks (`badCfiOffset` with the resolved offset): the register save offset
  `.cfi_rel_offset` makes is in range and aligned (`as` 2.41 and 2.46 reject `.cfi_rel_offset
  3, -5` at CFA offset 8 as they reject `.cfi_offset 3, -13`), and the CFA offset
  `.cfi_adjust_cfa_offset` makes is in range and, if negative, aligned (`as` would round it,
  as for `.cfi_def_cfa_offset`). Comments are allowed in every section, with one line of
  printable text (`badComment`).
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
assembles with GNU `as` `--fatal-warnings` (2.46, the CI runner's, and 2.41; see STATUS.md,
*Binutils*), and the object has exactly the sections,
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
| Operand expressions are an integer, `l`, `l@m`, `a + i` (`i` not `Int64.minValue`), `a - i` with `i ≥ 0` (`a` a label or modified symbol), or `l₁ - l₂` | `operandShape` | 2 (grouping) |
| A direct branch target (`jmp`/`call` `.rel`) is `t - after_current_instruction` with `t` an atom plus an optional addend, printed `t`, or an integer `k` in `[-2^31, 2^31)`, printed `jmp .+(2+k)`, `{disp32} jmp .+(5+k)` or `call .+(5+k)` | `unanchoredBranch` | 3 (unanchored targets; integers fixed) |
| A `(%rip)` displacement is an integer, or `t - after_current_instruction` with `t` an atom plus an optional addend (not, e.g., a label difference, which `as` would read as a displacement), printed `t(%rip)` | `unanchoredRipDisp` | 3 |
| `nop N` has `1 ≤ N ≤ 9` and no `lock`; lengths 2–9 print as the SDM's recommended single instructions (`data16 nop`, `nopl (%rax)`, `{disp8} nopl 0(%rax)`, …), which take `.loc` rows like any instruction | `nopLength` | 4 (fixed; other lengths have no single-instruction form) |
| `@GOTPCREL`, `@gottpoff`, `@tlsgd`, `@tlsld` only in `(%rip)` displacements, `@PLT` in those and direct branch targets (`as` rejects `jmp x@GOTPCREL`); `@tpoff`, `@dtpoff` only elsewhere | `misplacedModifier` | 5 (placement; also a semantic rule) |
| Address size 32 or 64 bits (printed with `addr32` or `%eip` where the operands would not show it); no 32-bit address size on direct `jmp`/`call`/`jcc` (`as` skips `addr32` with a warning; `jecxz` is fine) or on `nop N` (`as` lengthens it by the prefix, or rejects the memory forms) | `addressSize` | 6 (fixed; 16-bit addressing does not exist in 64-bit mode) |
| `leave` is 16- or 64-bit (`leavew`, `leave`) | `leaveWidth` | 7 (fixed; other widths print as rejected spellings) |
| `cbw`/`cwd` are not 8-bit (printed as the rejected `cbwb`/`cwdb`) | `signExtendWidth` | none (no such instruction) |
| `notrack` only on indirect branches (`as` rejects it on direct ones) | `notrackDirect` | none (no such instruction) |
| `@tpoff`/`@dtpoff` only in signed 32-bit fields: displacements at 64-bit address size (except in a `lea` into a 16- or 32-bit register, which keeps only the low address bits) and immediates of 64-bit operations (`as`: "relocated field and relocation type differ in signedness" for 32-bit ones and narrow `lea`, operand mismatch for 8/16-bit ones and 8-bit immediates such as shift counts, `bt` indices and AVX selectors) | `modifierField` | none (no such relocation) |
| In a `(%rip)` operand, `@gottpoff` only in `movq`/`addq sym@gottpoff(%rip), %r64` and `@tlsgd`/`@tlsld` only in `leaq sym@tlsgd(%rip), %rdi` (any addend): the psABI forms, which the linker's TLS relaxations rewrite, and the only ones GNU `as` 2.46 accepts ("@GOTTPOFF operator cannot be used with `lea'", "requires 64-bit dest register", "requires `%rdi' as dest register", "requires `%rip' as base register"); `@GOTPCREL` and `@PLT` are accepted in every instruction | `modifierInstr` | none (no such relocation) |
| No `lea` with a segment override (`lea` ignores it; `as` warns that it is ineffectual) | `leaSegment` | none (rejected to keep the printed text equal to the AST) |
| No `notrack` with a `%fs`/`%gs` override (`notrack` is the `%ds` prefix; `as`: "same type of prefix used twice") | `notrackSegment` | none (not encodable) |
| No `nopalign` pseudo-instruction: it prints as `.align`, whose fill need not be a no-op; use `Item.align` | `nopAlign` | 8 (`nopalign`) |
| Names in instructions are plain | (`quotedNameInInstr`) | 1 (quoting) |

**Floating point.** Kraken's semantics of the scalar SSE instructions are lean-hardware-float's
default-environment functions (`X86Float.F64.add`, `X86Float.F64.cvtt32`, …): round to nearest
even, no flush-to-zero or denormals-are-zero, all exceptions masked, the exception flags not
recorded. Kraken does not model MXCSR, so every theorem about floating-point code here
(`X86Asm/Feasibility/Float.lean`: `addsd`, `addss`, `addsd` from a constant pool, over
`%xmm0`–`%xmm15` as `ConstPool.constLoad_correct` is, and `cvttsd2si`) assumes that environment, which is the one the System V ABI sets up at process
start. Code that changes MXCSR (or calls code that does) is outside them. Kraken states this assumption, with the psABI's callee-saved MXCSR control bits and x87
control word, on `Kraken.X64.SysV.Call` (`docs/KRAKEN.md`, "Floating-point environment"). `comiss`/`comisd` and
`ucomiss`/`ucomisd` therefore have the same semantics: they differ only in which NaNs raise
invalid. The comparisons write the status flags (ZF, PF, CF; OF, SF and AF cleared) and
`cvttss2si`/`cvttsd2si` a general-purpose register; the hardening scan and the peephole pass
treat them so (`Hardening.writes`; the pass takes every SSE instruction as a stop).

**Fused multiply-add (FMA3).** The 24 scalar forms `vfmadd`, `vfmsub`, `vfnmadd` and `vfnmsub`
in the orders `132`, `213` and `231`, `ss` and `sd`, are Kraken's `AvxOperation.vfmadd231sd dst
src2 src3` and so on (AT&T `vfmadd231sd src3, src2, dst`; `Instr.avx aw .W128 op`). `dst` and
`src2` are `%xmm0`–`%xmm15`; `src3` is one of them or memory (`m32` for `ss`, `m64` for `sd`,
any alignment, every addressing form at 64- and 32-bit address size, a `%fs:`/`%gs:` override,
`sym(%rip)` and `sym@GOTPCREL(%rip)`, which stays `R_X86_64_GOTPCREL`). With Intel's operands
`dst, src2, src3`, `132` computes `dst * src3 + src2`, `213` `src2 * dst + src3` and `231`
`src2 * src3 + dst`; `fmsub` subtracts the addend, `fnmadd` negates the product and `fnmsub`
does both, with a single rounding. Kraken's semantics are lean-hardware-float's `F32.fma`/`F64.fma`
in the default environment above (a NaN operand is returned quieted, with its own sign: the
negations do not apply to it); the low 32 or 64 bits of `dst` get the result, bits up to 127
are kept and bits 128 and up cleared (VEX). The encoder writes the three-byte VEX form
`VEX.LIG.66.0F38.W0` (`ss`) or `W1` (`sd`), `L = 0`, `src2` in `VEX.vvvv`, exactly GNU `as`'s
bytes (opcodes `99`/`A9`/`B9` for `vfmadd`, `9B`/`AB`/`BB` for `vfmsub`, `9D`/`AD`/`BD` for
`vfnmadd`, `9F`/`AF`/`BF` for `vfnmsub`). They need the CPU feature `fma`
(`--features=fma`; the CPU and the operating system must also support AVX, as every processor
with FMA3 does); without it the checker refuses them (`featureDisabled`). Refused: a
`%xmm16`–`%xmm31` operand (unsupported: `as` writes EVEX, AVX-512), `ymm`/`zmm` operands, and
`@gottpoff`, `@tlsgd`, `@tlsld` (unencodable: `as` refuses TLS relocations in VEX
instructions). The hardening scan and the peephole pass treat them as vector instructions
(no general-purpose register or flag written; a stop for the pass). C's `fma`/`fmaf` is the
`Builtin.fmaVerified` block (Builtins, `fma`).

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

Found by the data oracle (`tests/data-oracle.sh`), GNU `as` 2.41 unless noted (2.46 behaves
the same except where noted; both were probed as black boxes):

* `call f@PLT` for a local `f` becomes `R_X86_64_PC32` against `f`'s section (or is resolved
  in the same section); `jmp h@PLT` to a global hidden, protected or internal `h` in the same
  section is resolved (a short `jmp`), while `call h@PLT`, `leaq h@PLT(%rip)`,
  `jmp *h@PLT(%rip)`, `jmp h@PLT` to such an `h` in another section, and `jmp w@PLT` to a weak
  `w` of any visibility keep `R_X86_64_PLT32`. A direct `call u` without `@PLT` to an
  undefined `u` is `R_X86_64_PLT32` anyway.
* `@tpoff`/`@dtpoff` (`R_X86_64_TPOFF32`/`DTPOFF32`, signed) are rejected in 32-bit
  immediates, 32-bit-address displacements and the displacement of `leal`/`leaw`;
  `@GOTPCREL` and `@PLT` are accepted with `%eip` and in `leal`, and so, by 2.41 only, are
  `@gottpoff`, `@tlsgd` and `@tlsld`.
* 2.41 rejects `@gottpoff` and `@tlsld` in every SSE, AVX and AVX-512 instruction and in
  `mulx`/`shlx`/`shrx`/`sarx`/`rorx`, but accepts them in `adcx`/`adox` (legacy encoding) and
  every other general-purpose instruction, and `@tlsgd` everywhere. 2.46 accepts `@gottpoff`
  only in `movq`/`addq sym@gottpoff(%rip), %r64` and `@tlsgd`/`@tlsld` only in
  `leaq sym@tlsgd(%rip), %rdi` (and in `.long` words); the checker (`modifierInstr`) and the
  encoder follow 2.46.
* `pushq sym@GOTPCREL(%rip)` gets `R_X86_64_GOTPCREL` from 2.41 and `R_X86_64_GOTPCRELX` from
  2.46 (the encoder refuses it as unsupported; `pushw` and `popq` keep `R_X86_64_GOTPCREL`).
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

* `.p2align k` in code fills with multi-byte no-ops, but for paddings of 88 bytes or more (89
  after data) it starts with a `jmp` over the rest (see "Alignment with the assembler's fill"
  for 2.46's exact choice); an explicit `0x90` fill changes nothing. Literal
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
  alignment and rounded. So is a negative CFA offset made by `.cfi_adjust_cfa_offset` (`-12`
  after `.cfi_def_cfa 6, -16` and `.cfi_adjust_cfa_offset 4` is written as `-8`).
* `.cfi_adjust_cfa_offset` and `.cfi_rel_offset` follow the CFA offset through
  `.cfi_remember_state`/`.cfi_restore_state` (as 2.46 observed), and are written with it as the
  absolute directive they resolve to, in the same encoding variant `as` picks for that one
  (`DW_CFA_def_cfa_offset`, or `DW_CFA_def_cfa_offset_sf` for a negative offset;
  `DW_CFA_offset`, or `DW_CFA_offset_extended_sf` for a negative factored offset), also when
  they move into a CIE.
* `#` starts a comment to the end of the line; inside it `;`, `/*` and `#` are text. A carriage
  return does not end it, but a line feed does, and at the very start of a line `# 5 "x.c"`
  is a line marker that renames the file in diagnostics (hence comments are printed after a
  tab and must not contain control characters). Numeric CFI register operands wrap (`4294967303` is register 7).
* `.zero` counts from `2^63` are read as negative and ignored with a warning; a local common
  symbol of such a size fails with `attempt to move .org backwards`.
* `sh_entsize` from `2^31` warns (`invalid merge entity size`), and larger values become `1`.
* Any reference to `_GLOBAL_OFFSET_TABLE_`, quoted or not, becomes `R_X86_64_GOTPC…`.
* `.byte` expansions are not instructions for `.loc`: a row before one attaches to the next
  instruction (hence the multi-byte no-ops are printed as instructions).

## Code models

`CodeModel` is `nonPic` (position-dependent executable), `pie` or `pic` (shared library),
always with the small address-size model: code and data within ±2 GiB, and under `nonPic` in the
low 2 GiB. It is one option per program. `X86Asm/Program/CodeModel.lean` has the emitters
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

The emitters reach preemptible symbols through the GOT under every code model, `nonPic`
included. Unlike GCC's position-dependent code, nothing they emit relies on copy relocations or
canonical PLT addresses, so every reference to a symbol, from any module, binds to the same
definition. (With `--assume-copy-relocs` the checker also accepts GCC-style direct references
to copyable data under `nonPic`: see *Copy relocations* below.) Calls go through the GOT
too (as with GCC's `-fno-plt`): for an absent undefined weak function the slot holds 0, which
is what the link model's binding says, while `ld` resolves `call w@PLT` to an absent hidden
weak `w` to the image base (image-relative address 0, with no PLT entry or dynamic
relocation). `ld` relaxes `call *s@GOTPCREL(%rip)` to a direct call when `s` binds locally.

**Copy relocations** (issue #39; **opt-in**, `Target.assumeCopyRelocs`, CLI
`--assume-copy-relocs`, the `assumeCopy` argument of `Program.checkCodeModel`,
`Program.relocErrors` and `Program.checkLink`; off by default). The always-sound way to reach
extern data, under `nonPic` too, is through the GOT: `movq stdout@GOTPCREL(%rip), %rax` (what
the emitters produce, `CodeModel.dataAddr`), which `ld` relaxes when the name binds locally and
which needs nothing of the rest of the link. Without the flag the checker treats preemptible
data objects as before issue #39: it refuses every direct reference to them
(`preemptibleDirect`) except the absolute `.quad s` in an allocated, writable, non-TLS
section, which stays a symbolic dynamic relocation (`R_X86_64_64`, applied by the loader). The flag
exists to match GCC's `-no-pie` output. A `-fno-pic` C compiler refers to extern data directly:
`movq stdout(%rip), %rdi` or `movq $stdout, %rax` for `fprintf(stdout, …)`, and likewise for a
common symbol. In a non-PIC executable `ld` resolves such a reference by giving the executable a
copy of the object: it allocates it in the executable (in `.bss`, or, for an object in a
library's read-only data, such as a `const long`, in `.data.rel.ro`) and emits `R_X86_64_COPY`,
which the loader applies by copying the shared library's initial contents (psABI). In the
usual lookup scope the executable comes first, so every reference that looks the name up, the
libraries' GOT entries included, then binds to the copy. Copying does not make a read-only
object writable: with RELRO (`-z relro`, GCC's default) the loader makes `.data.rel.ro`
read-only after relocation, so a store through a direct reference to a copied `const` object
faults, as a store to it in its library would. The stores the checker accepts are only as valid
as the object's own writability. A common symbol that no library defines is the executable's own allocation.
Whether `ld` makes the copy, and whether every module then sees it, is a property of the
whole link and of the loader, which no checker of one object can establish.

**The contract of the flag: actual resolution.** Every direct reference the flag admits must
resolve, in the final link and at load time, to a single definition local to the executable
(its copy of the object, or a definition linked into it statically), and every module's
lookup of the name must reach that same definition. The user (or the compiler driving this
library) guarantees this for the final link; the checker only narrows which references it
admits (below). Known ways to defeat it, as examples, not an exhaustive list:

* **output-section placement**: the forcing rule assumes the input section's read-only flags
  reach the output; a linker script that puts `.rodata` into a writable output section can
  make `ld` keep dynamic relocations instead of copying (not exercised by the oracle);
* **`-z nocopyreloc`**: `ld` makes no copies. Observed with GNU `ld` 2.46: a `leaq s(%rip)`
  fails to link ("can not be used when making a PDE object"), but without `-z text` a
  `.quad s` in `.rodata` and a `.long s - .` in `.data` link as dynamic relocations (with
  `DT_TEXTREL`), and the loader reports the `R_X86_64_PC32` overflow;
* **`--gc-sections`**: the copy-forcing reference can be dropped while a reference it licensed
  survives. With the section of the forcing `leaq` dropped, a `.long s - .` in `.data` becomes
  a dynamic `R_X86_64_PC32`, and the loader reports "Symbol `s' causes overflow in
  R_X86_64_PC32 relocation";
* **canonical PLT entries**: a PLT or branch reference to the name from any object of the
  executable (`call s`, `call s@PLT`, `jmp s`) makes `ld` give it a canonical PLT entry instead
  of a copy, and `leaq s(%rip)` yields the PLT entry's address (a load reads its code). The
  checker sees only this object's references (`viaPlt` below);
* **symbol versions**: with a library exporting `s@V1` and `s@@V2`, the copy is of `s@@V2`,
  while a client library built against the old version binds to the library's `s@V1`, another
  object;
* **`-Bsymbolic`, `--dynamic-list` or protected binding**: a library binds its own references
  locally and misses the copy (`Wf.lookup`);
* **`RTLD_DEEPBIND`, or lookup scopes where the executable does not come first** (for example
  a library loaded with `dlopen` and `RTLD_DEEPBIND`): its lookups reach its own or another
  library's definition;
* **inaccurate `st_size`**: the copy has the size the providing library's symbol records. With
  `st_size` 0 nothing guarantees storage or initialised contents: `ld` makes no
  `R_X86_64_COPY`, and may give the symbol an address shared with another copied object. In the
  oracle's fixture (`size 0`) the executable's reference reads 0 instead of the library's
  0x7777. A size smaller than the object leaves the rest uncopied.

The link oracle shows `ld`'s behaviour for four of these (`LinkSample.outsideContract`:
`--gc-sections`, another object's `@PLT`, versions, `st_size` 0; reported, not checked).

**What the theorems use of the contract.** The model side of actual resolution is
`LinkModel.inUnit` with `Wf.sel_inUnit` (an `inUnit` name selects the executable's definition)
and `Wf.lookup` (no module binds it locally). **`Wf.sel_inUnit` and `Wf.lookup` are
assumptions about the loader's lookup scopes and the other modules, not ELF guarantees**: they
fail in the cases above. Theorem by theorem:

* `Program.relocs_ok` and `Program.instr_relocs_ok` (range) use only `hunit`: with
  `assumeCopy`, a fixup whose kind is `RelocKind.direct` (`R_X86_64_32`, `_32S`, `_PC32`,
  `_PC64`, and the 8- and 16-bit kinds the checker never admits) against a copyable name needs
  `M.inUnit` of that name, so that its binding is in the small-model window. For other kinds
  `hunit` is vacuous: a `.quad s` in `.rodata` (`R_X86_64_64`, allowed for any symbol) uses no
  part of the contract, although the checker counts it as copy-forcing; so is every fixup
  without `assumeCopy`. The range theorem does not use `Wf` at all;
* `dataAddr_copy_correct` and `dataLoad_copy_correct` (lowering) take `M.inUnit sym` and `Wf`,
  and use `Wf.sel_inUnit` (through `Wf.bind_inUnit`): the direct sequences reach `bind sym`,
  the executable's definition, the address other modules reach through the GOT if `Wf.lookup`
  and the lookup scopes hold;
* no theorem establishes that the copy is initialised, that it covers the bytes accessed (the
  load theorem is about the 8 bytes at `bind sym`, whatever they hold), or that `ld` makes it
  at all: that is the contract, which the checker cannot discharge.

`Symbol.copyable cm s` (in `VerifiedAsm/Program/CodeModel.lean`) is exactly the symbols for
which the checker may rely on this, with the flag: under `nonPic`, a preemptible symbol of type `object` that
is not an undefined weak symbol (an undefined global data object, or a default-visibility global
common symbol). Not every direct reference makes `ld` copy, so even with the flag the checker
relies on the copy only when the program itself forces it, a narrowing heuristic that does
not replace the contract (`Program.checkCodeModel`, `Check.forcesCopy`,
`Check.copyExempt`; GNU `ld` 2.41 and 2.46, `gcc -no-pie -Wl,-z,text`, checked by the link
oracle's `copyCases`):

* a direct reference (no modifier, not a branch target) from an allocated read-only section,
  code included, forces the copy: `leaq s(%rip)`, `movq s(%rip)`, `movq $s`, `movl $s`,
  `movq s`, stores, and `.quad s`, `.long s`, `.long s - .`, `.quad s - .` in `.rodata`;
* references from writable data do not: alone, `ld` keeps `.long s - .`, `.quad s` and
  `.quad s - .` there as dynamic relocations (`R_X86_64_PC32`, `R_X86_64_64`,
  `R_X86_64_PC64`; the PC-relative ones may overflow at load time) and refuses `.long s`
  (`R_X86_64_32`: "can not be used when making a PDE object"). Of these only `.quad s`, the
  checker's usual dynamic word, is accepted without a forced copy;
* references from a non-allocated section do not either (alone, `ld` reports them
  unresolvable);
* a branch to `s` (`call s`, `jmp s`: `as` emits `R_X86_64_PLT32`) or an `s@PLT` reference
  makes `ld` give `s` a PLT entry (`R_X86_64_JUMP_SLOT`), and, with direct references, a
  *canonical* PLT entry whose address they would then reach, instead of a copy. So any branch
  or `@PLT` reference to `s` cancels the copy, and the branch itself is refused
  (`preemptibleDirect`) like a branch to any preemptible name. GOT references do not prevent the
  copy.

When the copy is forced (`SymInfo.copy`), every direct reference to `s` that is not a branch
is checked like one to a direct symbol, in any non-TLS section, with any addend: the forms
above, and also `.long s - .`, `.quad s`, `.quad s - .` in writable data and `.quad s`,
`.long s` in non-allocated sections, which `ld` resolves to the copy. Still refused:

* every such reference under `pie` and `pic` (`preemptibleDirect`): a shared library cannot have
  copy relocations (`ld`: "relocation R_X86_64_PC32 against symbol `s' can not be used when
  making a shared object"). GNU `ld` does make copy relocations in PIEs too (a PIE with
  `leaq s(%rip)` against a library's object links), but the `pie` model keeps reaching every
  preemptible name through the GOT;
* functions (`type function`; a direct reference would need a canonical PLT entry), untyped
  symbols (`notype`: the kind of the definition is unknown, so a backend must declare extern
  data `object`), thread-local symbols, and undefined weak symbols (`nullableDirect`: they may be
  absent, and an absent symbol has no copy);
* `.long s` in an allocated writable section, also with the copy forced (`ld` refuses the
  `R_X86_64_32`), and every direct reference from a TLS section;
* label differences with a copyable symbol as either operand, and narrow (8- and 16-bit)
  fields, as for any symbol.

The symbol's `object` type is a claim about the definition: the link relies on it being a data
object (`STT_OBJECT`) of default visibility. A protected definition cannot be copied (its
library's own references would miss the copy), and GNU `ld` 2.41 and 2.46 refuse such a link
("copy relocation against non-copyable protected symbol"); for an `STT_FUNC` definition `ld`
would make a canonical PLT entry instead, whose bytes a data load would read. The link model's
side is `LinkModel.inUnit` (*Link model* below).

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
  undefined weak symbol is `nullableDirect` too. Under `nonPic` with `assumeCopy`, a
  copyable symbol whose copy the program forces (`SymInfo.copy`, *Copy relocations* above) is
  exempt, except in label differences.
* `narrowReference`: a relocated field is at least 4 bytes. Exempt are the references `as`
  resolves itself (`Ref.resolvedByAs`): PC-relative ones to a direct label of their own
  section, which in an instruction must not be a global or weak symbol. `as` keeps a
  relocation against a global even in its own section, so `jrcxz g` to a global `g` gets an
  `R_X86_64_PC8`, which fails to link once `g` is out of reach. A narrow branch `as` resolves
  must also fit: `as` rejects `jrcxz .Lf` over 128 bytes ("value of 128 too large for field of
  1 byte"; 127 is accepted). The checker accepts it only when `.Lf` is in the same list of
  items and the largest distance the items in between allow fits the signed field
  (`narrowInRange`: instructions count `instrMaxSize`, 15 bytes except a `jrcxz` 2 and a
  `jecxz` 3, the branch itself included for a backward one; alignments `2 ^ k − 1`). It over-rejects branches that are in range but whose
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
(`X86Asm/Link/Relocs.lean`) adds `relocKind` errors for the relocations actually emitted:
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
The copy-relocation sample (`LinkSample.copySample`, `nonPic` with `assumeCopy`) refers directly, in every form of
*Copy relocations* above, to glibc's `stdout` and `stderr`, to `lx_copy_obj` of a test library
`libcopy.so`, and to a common symbol that `libcopy.so` also defines. It is linked with
`gcc -no-pie -Wl,-z,text` against `libcopy.so` (the C harness built `-fPIC`, so that only the
sample creates copies); the oracle checks that `readelf -r` shows an `R_X86_64_COPY` for each of
the four, and the harness that the direct references, the GOT accesses, the data words and C's
`&s` agree, that the copies hold the library's initial values, that the library's own (GOT)
references reach the copy and see stores made through the direct ones, and that `stdout` and
`stderr` loaded by the sample print. The same sample is rejected without the flag, and under
`pie` and `pic` with or without it, with `preemptibleDirect` for every name, and the negative `pic` sample `direct-extern-data` (`leaq
s(%rip)` against an undefined data object) fails to link as a shared library. The forcing rule
is checked case by case (`LinkSample.copyCases`, 17 programs referring to `lx_copy_obj`): for
each, the checker's verdict under `nonPic` and the outcome of linking it against `libcopy.so`
with a trivial `main` (a copy, no copy, or a link failure), which must be exactly the listed
one: `.long s`, `.long s - .`, `.quad s`, `.quad s - .` alone in `.data` and alone in `.rodata`,
`.quad s` alone in a non-allocated section, the writable and non-allocated words with a copy
forced from code, and `leaq s(%rip)` alone, `call s` alone and both (with the flag; without
it, only the dynamic `.quad s` in `.data` is accepted). The four counterexamples of the flag's
contract are linked and reported as well (`LinkSample.outsideContract`). The JSON fixture
`valid/copyreloc.json` does the same through the CLI (with `--assume-copy-relocs`, run with
`-no-pie`; without the flag it exits 4 with `preemptibleDirect`, and `--pie` and `--pic`
exit 4).
(With the harness defining the imports, `ld` relaxes those accesses to local forms.) It also
checks that each negative sample, which the checker rejects, fails to link: absolute
references in PIE/PIC, a direct reference to a preemptible or undefined weak symbol, `jrcxz` to
a global symbol out of reach, `leaq s@gottpoff(%rip)` in a PIE, and a `.quad t@dtpoff` in code.
(`as` 2.46 already refuses `leaq s@gottpoff(%rip)`, and so does `Program.check`
(`modifierInstr`); the oracle accepts that refusal, with its message, and with an older `as`
checks that `ld` rejects the object.)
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
(`RTLD_LAZY`, local, so that `LD_BIND_NOW` decides its binding too). Each runs with lazy and
with eager (`LD_BIND_NOW`) binding. In the `dlopen` PIE a probe checks which one happened:
`libgen.so` also contains `lx_lazy_probe`, which calls the preemptible `lx_late` through its
PLT; the program `dlopen`s `liblate.so`, which defines `lx_late` too, with `RTLD_GLOBAL` before
the first call, so a lazily bound slot reaches `liblate.so`'s definition and an eagerly bound
one the library's own (each run is told which to expect; forcing eager binding in the lazy
run, by `RTLD_NOW` or `LD_BIND_NOW`, fails it). The checks:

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

`X86Asm/Link/` models what linking and loading decide, and proves the lowering and range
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
  pairs, and each module's TLS block in this thread (`tlsBlock`);
* `inUnit`: whether each name's selected definition is local to the unit, a non-PIC
  executable, although the object sees the name as preemptible: `ld` resolved it statically, to
  a definition in another object file or archive member, to the executable's own allocation of
  a common symbol, or to its `R_X86_64_COPY` copy of a shared library's data object. That
  definition is the unit's, `localDef`. `remote l` (`pre l && !inUnit l`) is what may bind
  outside the unit. `inUnit` defaults to `fun _ => false`;
* `localBound`: whether some other module binds its own references to each name locally
  instead of through symbol lookup (a shared library linked `-Bsymbolic` or with
  `--dynamic-list`, or defining the name protected). Defaults to `fun _ => false`.

`LinkModel.Wf` holds of every link and load, except its two fields about `inUnit` names,
`sel_inUnit` and `lookup`, which are assumptions about the loader's lookup scopes and the
other modules (*Copy relocations* above). A direct name selects the unit's own definition
(`sel_local`), so it binds to it (`Wf.bind_local`) and, if thread-local, is the unit's own
object (`Wf.tlsAddr_local`). An `inUnit` name, although preemptible, selects the unit's definition
(`sel_inUnit`, an assumption: the loader resolves every lookup of it, the libraries' GOT
entries included, to the executable's definition or copy, which comes first in the usual
lookup scope, per the psABI; not under `RTLD_DEEPBIND` or other scopes), so
it binds to it (`Wf.bind_inUnit`; `Wf.bind_of_not_remote` for both). That this describes the
*other modules'* references too is an assumption, `Wf.lookup`: no module binds a preemptible
`inUnit` name locally (`localBound`). It is not an ELF guarantee: a library linked
`-Bsymbolic` may export a default-visibility object and still bind its own GOT slot to its own
definition, and GNU `ld` 2.41 still makes the executable's `R_X86_64_COPY` for it (a store
through the executable's copy is then not seen by the library's GOT load). `ld` refuses a
copy of a protected object; `-Bsymbolic` it cannot detect, so the user must rule it out.
For static TLS, `tp + tpoff` is the symbol's address through its
module's block (`tls_static`, with `LinkModel.tlsAddr`). Preemptible names that are not copied bind anywhere:
`LinkModel.interpose l d` selects the definition `d` for a preemptible `l`, so the TLS module
and offsets follow the binding. With a consistent `d`, and `l` not `inUnit`, it keeps the
model well formed (`interpose_wf`; an `inUnit` name cannot be interposed: the executable's
definition comes first in the lookup scope), and the interposed definition wins, for the address (`interpose_bind`) and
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
  `∀ l, label? l = M.defAddr l` (an `inUnit` name's definition or copy is part of the unit's
  layout);
* for an `inUnit` name, the loader resolves every lookup to the executable's definition
  (`Wf.sel_inUnit`; for a copy relocation, after copying the object), no module binds it
  locally (`Wf.lookup`), and `ld` resolved into the executable every copyable name the
  executable refers to with a `direct` relocation (`hunit` of `Program.relocs_ok`: statically
  to another object's definition, or by making the copy the checker's forcing rule requires);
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

* `dataAddr_copy_correct` and `dataLoad_copy_correct`: for an `inUnit` name (`M.inUnit sym`,
  a copy or a static definition, under `Wf.lookup` for other modules' view), the
  direct sequences, `movq $sym`/`movq sym` (the `nonPic` direct lowering) and
  `leaq sym(%rip)`/`movq sym(%rip)` (the `pie`/`pic` one, which GCC's non-PIC code also uses),
  leave the binding, the executable's definition, in `dst` or load from it: the same address as the GOT access of
  `dataAddr_correct` from this or any other module.

They follow from one theorem per sequence, each proved for all 16 registers by `cases` (`absAddr_runs`, `ripAddr_runs`, `gotAddr_runs`,
`absLoad_runs`, `ripLoad_runs`, `gotLoad_runs`, `directCall_runs`, `gotCall_runs`,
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
The link oracle runs both. What `__tls_get_addr` must preserve is the frame `R` as a predicate
(it holds again after the call), so `R` may assert only facts the real callee preserves: not,
for example, the exact contents of the DTV or of dynamically allocated TLS blocks, which a
first access may change (covering such memory by ownership alone is fine); the
return-address slot and the reservation below it are owned again afterwards, not byte-for-byte
unchanged.

The TLS theorems, static and dynamic, are results about **resolved directives**: the link
model supplies the values the semantics uses (`M.bind` for the jump to `__tls_get_addr`, the
`tls_index` pair's and the `gottpoff` slot's addresses, `dtpoff`, `tpoff`), and the theorems
hold for every model meeting their hypotheses. They do not establish that the ELF relocations
(`PLT32`, `TLSGD`/`TLSLD`, `DTPOFF32`, `GOTTPOFF`, `TPOFF32`) fit their fields and are filled
consistently with that model, nor what the linker's TLS relaxations make of the sequences.
For instance `sampleModel_hyps` holds with `plt := none`, so it does not resolve the call's
`PLT32` field; and `Agrees` ties the static model selection to the symbol table without showing
that a `TPOFF32` offset fits. Relocation fitting is the range theorems' subject (below, for the
small model); relaxation is checked only against `ld` as a black box (`tests/tls/`).

**Range theorems** (`Range.lean`):

* `CodeModel.kindOk cm pre`: the relocation kinds the rules allow for a remote (`pre`) or
  other symbol. 8- and 16-bit kinds are excluded; `R_X86_64_32`/`_32S` are allowed only
  under `nonPic`, and like `R_X86_64_PC32`/`_PC64` only for symbols that are not remote (the
  `RelocKind.direct` kinds; `kindOk_true`, `kindOk_of_not_direct`).
* `LinkModel.SmallModel` is the small-model assumption. The bindings of names that are not
  remote (direct names, and `inUnit` ones), the PLT entries, the GOT slots and the patched
  fields lie in one window of `2 ^ 31 − 2a` bytes, which starts at `a` under `nonPic`. A
  remote name's binding may be anywhere canonical: a
  small-model executable may call a DSO function mapped far away, since only its GOT slot
  (or PLT entry) need be in reach. Addends are at most `a`, and TLS offsets are within `2 ^ 31 − a` of zero.
* `Fixup.value_ok`: under the small model, every fixup of an allowed kind resolves without
  overflow to exactly `S + A − P` (or `S + A`).

`Relocs.lean` ties this to programs. `Program.relocs_ok`: if `Program.checkLink cm iePic
assumeCopy` finds nothing, then for a link model agreeing with the symbol table, and, with
`assumeCopy`, in which every copyable name a `direct` fixup refers to is `inUnit` (`hunit`: its
selected definition is local to the final executable, by static resolution or a copy; the
whole-link contract of *Copy relocations*, which the checker cannot discharge), every relocation the program
emits (`itemFixups`: the encoder's fixups of each instruction, and each data word's
relocation) that `as` does not resolve is representable under the small model. The link
checker allows a fixup when `as` resolves it or `kindOk cm (pre && !(assumeCopy && copy))`
holds of its symbol (`copy`: `SymInfo.copy`, the symbol is copyable) (`Fixup.allowed`).

**What the copy-relocation change (issue #39) changed in the theorems.** Nothing that was
proved became weaker for models without such names (`inUnit = fun _ => false`, the default),
where `remote` is `pre`:

* `LinkModel` has the new fields `inUnit` and `localBound`, and `LinkModel.Wf` the new fields
  `sel_inUnit` and `lookup` (the assumption about other modules): stronger hypotheses, which
  every model without `inUnit` names satisfies trivially;
* `interpose_wf` has the new hypothesis `inUnit l = false`. Before, it said that any
  preemptible name may be interposed; with `inUnit` names in the model that is false for them,
  so it is refined to the other names, rather than weakened;
* `SmallModel.bind` and `Fixup.value_ok` were stated for `pre l = false` and
  `kindOk cm (pre l)`; they are now stated for `remote l = false` and `kindOk cm (remote l)`,
  which say the same without `inUnit` names, and also cover them (whose binding is in the unit,
  so in the window);
* `Program.relocs_ok` and `Program.instr_relocs_ok` take the checker's new `assumeCopy`
  argument and have the new hypothesis `hunit`: with `assumeCopy`, when the fixup is a
  `direct` relocation against a copyable name, the model has the name `inUnit`. Without
  `assumeCopy` (the default) `hunit` holds trivially and the theorems say what they said
  before. `hunit` is the whole-link contract (`ld`'s side of the psABI rule; retention, no
  canonical PLT, accurate size), and it is needed: without a copy, a PC-relative reference to a
  library's object far away would not be representable, which is why the checker used to
  reject it. The statement that the checker's references to indirect names are only through
  the GOT, the PLT and dynamic relocations was true of the checker before and is no longer: it
  is now "only through the GOT, the PLT, dynamic relocations, or, under `nonPic` with
  `assumeCopy`, a copy";
* the lowering theorems (`dataAddr_correct` and the rest) are unchanged: the emitters still
  reach preemptible names through the GOT, also under `nonPic`; `dataAddr_copy_correct` and
  `dataLoad_copy_correct` are new.
`Program.instr_relocs_ok` states it for an instruction's encoded fragment. For example, there
are no `R_X86_64_32S` relocations under `pie` or `pic`, and every PC-relative field fits in
32 bits.

## Frames

Frames (`FrameConfig`, `Frame.layout`, the red zone, `Frame.enter`/`Frame.leave`, the frame
invariant, CFI, the dynamic area) are specified in [`FRAMES.md`](FRAMES.md), and the calling
convention (`Call.classify`, varargs) in [`CALLS.md`](CALLS.md). The stack protector's layout
and code are in `FRAMES.md` too; the dynamic area and the protector are building blocks below.

## Hardening

`X86Asm.Program.Hardening` has two syntactic checks of a whole program.

**Shadow-stack compatibility** (`shstkIssues`, `shstkCompatible`), for the SHSTK bit of the CET
note. With a shadow stack, every `ret` faults unless the return address it pops equals the one
its `call` pushed, so a function is compatible when it returns only to its caller. The check
decides whether the bit may be set, so it is sound and deliberately conservative: whenever it
cannot establish compatibility it reports an issue and the bit stays off. SHSTK is an opt-in
optimisation, so the check stays small: a form it cannot justify simply turns the bit off, and
the forms that do are listed below. It is an abstract interpretation of `%rsp` over each code
section (the section's entries concatenated in program order, as `as` assembles them, so a
fall-through crosses entries), from every function entry (a label of a function, global or
weak symbol in code, or a `.cfi_startproc`) at `d = 8`.

The state at a program point: `d`, the distance from `%rsp` up to the CFA, when known; `lo`, a
lower bound on it (when `d` is unknown); whether `%rbp` is a frame pointer (`%rbp = CFA - 16`,
the caller's `%rbp` saved there); the marks (`movq %rsp, m`) known intact, with the depth
they saved; the slot known to hold the stack-protector canary; and a register known to be below
a bound (`cmpq $N, %r; jb` taken). The rules, each of which refuses (an issue, so no SHSTK)
when it does not hold:

1. **Moves of `%rsp`.** Only the frame's own operations: `push`/`pop` (`d ± 8`; a `pop` at
   `d = 8`, or at an unknown depth with `lo < 16`, would pop the return address, and a `pop` or
   `push` with no lower bound is refused), `subq $k, %rsp`, `addq $k, %rsp` (which must stay at
   least 8 below the CFA: `d - k ≥ 8`, or `lo - k ≥ 8`), and with a frame pointer `andq $k,
   %rsp` (`d` unknown, `lo` kept), `subq %r, %rsp` (`lo` kept only when `%r` is below a known
   bound, which rules out a wrap-around; otherwise no bound), a release `movq m(%rbp), %rsp`
   (the mark's saved depth if the mark is known intact, else no bound), `leaq k(%rbp), %rsp`,
   `movq %rbp, %rsp` and `leave` (`d` known again). Any other write of `%rsp` (`mov`, `xchg`, a
   `pop %rsp`, arithmetic without a frame pointer, a load from other memory) is stack switching
   or `longjmp`-like and refused.
2. **Returns and tail calls.** `ret` needs `d = 8`; so does a direct jump to a function entry or
   to a name outside the code (a tail call). A direct jump to a label of another section that
   is not a function entry is refused.
3. **Stores.** No explicit memory destination of any instruction (every scalar destination,
   `cmpxchg16b` (16 bytes), every vector store at its width, `movss` 4 bytes, `movsd` 8, the SHA
   instructions 16) may overlap the return-address slot `CFA - 8`. From `%rsp` at a known `d`
   the overlap is exact; at an unknown depth a store is accepted only when it lies wholly below
   the slot for every depth `≥ lo` (with no `lo`, never); from `%rbp` with a frame pointer the
   overlap is exact; a store with `%rsp` or the frame pointer as base and an index register, or
   a non-constant displacement, is refused. The same test, against the mark's slot or the
   canary's, drops a mark or the canary fact.
4. **Stores the check does not model**, refused wherever they are: `pop` to memory, `bts`,
   `btr` and `btc` to memory with a register bit offset (the offset can reach any address), and
   any store at a 32- or 16-bit address size, the implicit destination of `stos` and `movs`
   (with `rep` or not) included. Each also forgets every mark and the canary (so
   under `--stack-protector` the next `ret` is refused too).
5. **Pointers to the return address's slot.** A `lea` from `%rsp` (or the frame pointer) whose
   address may lie in the slot (by the same overlap test, so an indexed one or one at an
   unknown depth not known to be below the slot is refused, and any at a narrow address size),
   and a copy of `%rsp` as a value (`mov %rsp, x`, `push %rsp`) while `%rsp` may point at the
   slot (`d = 8`, or an unknown depth not known to be above 8), are refused (that is how code
   rewrites its return address). Other pointers into the frame are not followed: a store
   through them that hits the return address is a memory-safety bug (an overflow), which is
   what the shadow stack catches at run time.
6. **Calls.** A direct call to a code label that is not a function entry is refused (its return
   is not known to be balanced; this covers the `call 1f; 1: pop` PC idiom), as is a call to an
   address that is not a plain name. **Every indirect call is refused** (`call *%r`,
   `call *m`): its target is not known to be a function entry. The exception is a call through
   a name's GOT slot, `call *f@GOTPCREL(%rip)` at the 64-bit address size (`gotCallTarget`),
   the form `CodeModel.call` emits for a preemptible or nullable name: its target is `f`'s
   binding, as for `call f@PLT`, so it is a direct call to `f` under the rules above. At a
   32-bit address size (`call *f@GOTPCREL(%eip)`) the slot's address is truncated, and the
   call is an ordinary indirect call (refused). A call to `__stack_chk_fail` (direct, through
   the PLT or through the GOT) does not return, unless the program defines a code label of
   that name (then it is an ordinary call); see the trust assumption below. A call may write the caller's outgoing stack arguments, which lie at and
   above `%rsp`, so **a call forgets every mark**: a release after a call restores an unknown
   depth (and the stack operations after it are then refused until `%rsp` is set from the
   frame pointer).
7. **Indirect jumps.** **Every indirect jump is refused**, `Jump.tableChecked`'s bounds-checked
   dispatch included (`jmp *T(,%idx,8)`, `jmp *%r`, with or without `notrack`): code with
   switch tables does not get SHSTK. A compiler that wants SHSTK lowers its switches without
   tables (compare-and-branch trees, direct jumps).
8. **Escaping code addresses.** The only references to a code label other than as a direct
   branch or call target (`call f`, `call f@PLT`, `jmp f`, `jcc l`) are, classified by the
   whole operand or data word: `leaq f(%rip), %r` (no index, no other base, no segment, 64-bit
   address size, addend 0), `movq $f, %r` and `movl $f, %r` (addend 0, under `nonPic` only;
   `shstkIssues` takes the code model, `pic` by default), and the data word `.quad f` (addend
   0, in any section), where `f` is a function entry (a global or weak symbol, or a local one
   of type `@function`, defined at a label). Anything else naming a code label is refused: an
   indexed or based operand (`leaq f(,%r,1)`, `movq f(%r)`), a load from it (`movq f(%rip)`),
   `@GOTPCREL`, an offset (`f + 4`), a label difference (so also exception tables and
   `.long c - .` table entries), and any reference to a local label that is not a function
   entry (so every switch table): code the address escapes to could enter it with any stack
   state.
9. **Entry markers.** A fall-through into a function entry label or a `.cfi_startproc` must
   arrive at `d = 8` (with its stack facts known).
10. **Labels.** The state at a label is the fall-through state joined with every direct jump to
   it (a fixed point over loops; if it does not converge within the fuel, refused). States with
   different frame-pointer facts, or different depths without a frame pointer, are refused;
   otherwise the join keeps the common facts (`d` if equal, the smaller `lo`, the marks both
   have). A point is *reachable* when it is reached by falling through from a reachable point,
   is a function entry, or is the target of a jump the scan follows; reachability is tracked
   separately from the state, so a reachable point whose stack facts were lost (after a refused
   move of `%rsp`, or a conflicting join) is never treated as unreachable: its fall-through
   into a label is joined as a conflict, not ignored.
11. **Marks.** A mark is recorded only from a fully modelled store `movq %rsp, m`: 64-bit
   address size, `m` with base `%rsp` at a known depth or the frame pointer, a constant
   displacement, no index and no segment, into a slot known to be at or above `%rsp` (a slot
   below it is outside the live frame). Every write of `%rsp` at a 32- or 16-bit address size
   (a release or `lea` whose address is truncated) is refused. A mark is dropped as soon as its
   slot is not known to be at or above `%rsp` (after a move of `%rsp` up past it, or one by an
   unbounded amount): the slot is no longer in the live frame, a signal frame may overwrite
   it, and a release from it would restore a stale depth.
12. **Uninterpreted bytes.** Bytes, data words and zero fill reached by the scan (at a
    reachable point) are refused, except the TLS general-dynamic padding (`data16`,
    `data16 data16 rex64`) of a recognised `__tls_get_addr` sequence; after them nothing is
    known of the stack (no depth, no frame pointer, no marks). Code at no known state
    (unreachable, or after lost facts) may not `ret` or move `%rsp`. `ud2` and `hlt` are
    assumed to fall through (stricter than needed).

**Trust assumption: `__stack_chk_fail`.** Both checks take a call to `__stack_chk_fail` (not
defined in the program) not to return, so the code after it is not scanned. This holds when
the name binds to the C runtime's handler (glibc's aborts the process); a definition supplied
by another object, a preloaded library or an interposer that returns would make the code after
the call reachable unchecked. The checks cannot see the binding: this is the same trust as in
the C runtime itself, and a program that cannot extend it should not rely on the SHSTK bit or
the protector check.

Rules 4, 6 and 7 (unmodelled stores; calls to unnamed addresses, to local labels that are not
function entries, and indirect calls; indirect jumps and relative jumps to unnamed addresses)
are syntactic (`syntaxIssues`): they refuse the instruction anywhere in a code section, whether
the scan reaches it or not.

Every frame `Frame.function` emits (static, realigned, dynamic, `alloca`, protected) passes, as
do the TLS sequences of every code model, except that a `Frame.release` after a call (rule 6),
any call through a function pointer, any switch table (rule 7), and any taken address of a
local code label turn the bit off.

**The stack-protector shape** (`protectorIssues`, under `Target.stackProtector`). The canary
must be saved in the frame, and checked against the saved copy before every `ret`:

* The save: `movq %fs:0x28, %r` immediately followed by `movq %r, m`, where `m` is a frame slot
  below the return address (from `%rsp` at a known depth or from the frame pointer; after a
  realignment, from `%rsp` within the bound `lo`). The slot is tracked like the stack depth
  (it follows `%rsp` moves, survives joins only when both states agree, and is forgotten when a
  store may overlap it, when the frame is torn down, and at function entries).
* The check, after the last label before the `ret`: `movq m, %r` loading the saved canary's
  slot, `xorq %fs:0x28, %r` (or `cmpq %fs:0x28, %r`), `jne L` with `L` a label of the same
  section entry whose next instruction is `call __stack_chk_fail` (direct, through the PLT, or
  through the GOT as `CodeModel.call` emits it),
  then only epilogue instructions (`pop`, `addq $imm, %rsp`, `leaq k(%rbp), %rsp`,
  `movq %rbp, %rsp`, `leave`).

`Frame.functionWith` emits exactly this for a protected frame. Tail calls are not checked; the
frame layer emits none. The protector scan follows no call. A call whose target it recognises
as local code that is not a function entry (`call l` or `call l@PLT` to such a label, or
`call *l@GOTPCREL(%rip)` at the 64-bit address size), and a relative call to an unnamed
address (which may enter such code), are protector issues: the code entered runs at another
stack state, whose `ret` the scan would otherwise credit with the caller's facts. Every other
call is accepted as returning balanced: a named call to a function entry or to a name defined
elsewhere, and every indirect call (`call *%r`, `call *m`, which the protector, unlike the
SHSTK check, does not refuse) is **assumed to enter a function at its entry**. The canary slot and the marks are tracked by the same scan as the
shadow-stack check, with three differences: a call keeps the marks at or above `%rsp` (the
protector check trusts a callee to write only its own stack arguments, so a release after a
call keeps its depth), and the canary survives calls (an overwrite by the callee is what the
check detects); and it follows `Jump.tableChecked`'s dispatch, instruction for instruction (its
exact operand forms, scales, load width and address size, consecutive with no label or other
item in between: `cmpq $n, %idx; jae dflt`, then `jmp *T(,%idx,8)` (absolute) or
`leaq T(%rip), %tmp; movslq (%tmp,%idx,4), %idx; leaq (%tmp,%idx), %idx; jmp *%idx`
(relative), with or without `notrack`), into the first `n` entries of the table `T` (a label
defined once, in `.rodata`, followed by entries of the dispatch's form in the same entry), whose
case labels (local to the section, none a function entry) get the dispatch's state. A dispatch
whose table is not found, too short, or has a case outside the section is a protector error at
the dispatch. Any other reachable indirect jump, or relative jump to an unnamed address, is a
protector error at the jump, with no exception (also after lost stack facts, which a direct
branch from a reachable point carries to its local target): the check does
not know where it goes. A protected function makes an indirect tail call an ordinary indirect
call while its frame is live (`call *%r`, which keeps the saved canary), then the canary check,
the epilogue and `ret`. The call is an ordinary one: stack arguments the tail call would have
forwarded from the incoming argument area are laid out again in an outgoing argument area of the
live frame, at `offset(%rsp)` with `%rsp` aligned as the call needs (`docs/CALLS.md`, "Calls":
`stack offset`, `stackAlign`), below and not overlapping the canary slot; a direct `jmp f` to a named function or external symbol at
`d = 8` is accepted as a tail call (rule 2) and not checked. Whenever the scan loses the
stack facts on a reachable path (rules 1 and 10: a refused move of `%rsp`, a conflicting join),
that is a protector error too, even if no `ret` follows. Bytes, words and zero fill the check cannot interpret are a protector error when
the scan reaches them (and, reachable or not, forget the guard register and the saved canary);
a store the scan does not model (rule 4) forgets the canary. A code label `__stack_chk_fail`
defined in the program is not the runtime's failure handler: a `jne` to a call of it does not
count as the check.

The library cannot add protection to code it is given: a backend builds its frames with
`Target.frame` (which sets `FrameConfig.stackProtector`) and `Frame.functionWith` with
`Target.fnOptions`.

Both checks are executable and tested (`tests/HardeningTests.lean`, the frames and hardening
harnesses); they have no correctness theorems.

## Building blocks

Each building block is a `Verified G` fragment (`X86Asm/Verified.lean`): Kraken directives,
CFI, explicit `Clobbers`, and a contract proved as a Kraken `FragmentSpec` for every layout.
The contract's postcondition comes with `Clobbers.Agree c s s'`: every general-purpose
register, vector register (whole `%zmm`), the status flags and DF not named in `c` are as
before, and so are the `%fs`/`%gs` bases.

A block that refers to labels outside itself (a jump table in `.rodata`, a constant-pool entry
in `.rodata.cst*`, the case labels a dispatch jumps to) is a `Linked G` fragment instead
(`X86Asm/Linked.lean`, "Linked fragments" below): its contract holds at every position of
every link unit that resolves those labels, with the table or pool bytes an explicit
memory-image conjunct of the precondition. Fragments compose with `Verified.seq` and, for
linked ones, `Linked.seq`, `Verified.thenLinked` and `Linked.thenVerified`.

Blocks in this section: `Block.copy`/`Block.set`, `Jump.table`, `Const.loadFloat` and the
constant pool, `Const.zero`, the builtins (`bswap`, `clz`, `ctz`, `trap`, `fabs`, `fneg`,
`fma`), `Select`, the dynamic area (`Frame.dynAlloc`, `Frame.alloca`, `Frame.mark`,
`Frame.release`), the stack protector, the atomics, `Tls.address`, `fmin`/`fmax` and the
conversions between `uint32_t`/`uint64_t` and `float`/`double`. The floating-point arithmetic
blocks (`fma`, `fmin`, `fmax`, the conversions) are proved in the default environment (round
to nearest even, exceptions masked, no DAZ or FTZ), the one Kraken models: it has no MXCSR
state, so the contracts say nothing about the MXCSR exception flags the code sets. `fabs`,
`fneg` and the loads are bit operations, which MXCSR does not affect.

### Builtins

`import X86Asm.Builtin.Spec` (code in `X86Asm.Builtin`). Integer builtins on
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
  index `i` (at the induced layout; `X86Asm.Guarded`), a run of `W` from `t`'s start reaches
  a `ud2` of `W`. This is the form for a trapping arm reached by a jump, such as a bounds check's
  `ja .Ltrap` (`AtUd2.sub` transports the `ud2` along `Sub`).

### `fabs` and `fneg`

`import X86Asm.Builtin.Float`. The sign-bit operations on the `float` (`.f32`) or `double`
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

### `fmin` and `fmax`

`import X86Asm.Builtin.MinMax`. C's `fmin`/`fminf` and `fmax`/`fmaxf` (C11 Annex F, F.10.9.2
and F.10.9.3) of the `float` (`.f32`) or `double` (`.f64`) low lanes of `%xmm{d}` and
`%xmm{x}`, into `%xmm{d}`:

```lean
Builtin.fmin (fw : FloatWidth) (d x t : LegacyXmm) (nan done : Kraken.Label) :
  Except String (Verified Unit)
Builtin.fmax (fw : FloatWidth) (d x t : LegacyXmm) (nan done : Kraken.Label) :
  Except String (Verified Unit)
```

`t` is a vector scratch register and `nan`, `done` are fresh local labels the fragment
defines (it is label-closed). The constructors reject `t = x`, `t = d`, `x = d` and
`nan = done`. The code (`s` is `ss` or `sd`; `mins` for `fmin`, `maxs` for `fmax`; `orps` for
`fmin`, `andps` for `fmax`, at both widths):

        ucomis  %x, %d          ; PF: unordered (a NaN)
        jp      nan
        movaps  %x, %t
        mins    %d, %t          ; t = (b < a) ? b : a
        mins    %x, %d          ; d = (a < b) ? a : b
        orps    %d, %t          ; fmax: andps
        movs    %t, %d          ; the low lane only
        jmp     done
    nan:
        ucomis  %d, %d
        jnp     done            ; a is a number, so b is the NaN: keep a
        adds    %x, %d          ; a is a NaN: d = a, quieted
        ucomis  %x, %x
        jp      done            ; both NaNs: a quieted
        movs    %x, %d          ; only a is a NaN: b
    done:

`mins`/`maxs` return their second (source) operand when the operands compare equal, so on two
numbers the two orders agree except on two zeros of opposite signs, where one gives +0 and the
other −0; `orps` of the two gives −0 (`fmin`) and `andps` gives +0 (`fmax`). `mins`/`maxs`
never see a NaN.

**Contract** (`minmax_spec`; `minmaxVerified`): with `a`, `b` the low lanes of `%xmm{d}`,
`%xmm{x}`, the low lane of `%xmm{d}` becomes `minmaxValue fw isMax a b`, which is lean-x86-
float's `C.Single.fmin`/`C.Double.fmin` (`fmax`) `a b`; bits 511:lane of `%zmm{d}` are kept
(`legacyLow`); memory is unchanged and so is everything outside
`minmaxClobbers d t = { vecs := [t, d], flags := true }`. Every input is covered:

* two numbers (infinities included): the smaller (larger), with `fmin(±0, ∓0) = −0` and
  `fmax(±0, ∓0) = +0` (C allows either zero; this is the sign-sensitive choice F.10.9.2's
  footnote calls ideal);
* one NaN, quiet or signalling: the other operand, as F.10.9.2 specifies for quiet NaNs. A
  signalling NaN is treated as a quiet one (Annex F's rule is for quiet NaNs; libm may return a
  NaN for a signalling one instead);
* two NaNs: the first (`a`), quieted (`adds` of two NaNs returns its first operand quieted).

The `ucomis` and `adds` set MXCSR's invalid flag for a signalling NaN; Kraken does not model
it. The harness (`tests/builtins/run.sh`) runs every pair of edge values (zeros, ±1, ±2, ±0.5,
infinities, quiet and signalling NaNs of both signs, subnormals, extremes) and random pairs at
both widths, against this policy (computed in C from comparisons) and against libm's
`fmin`/`fminf`/`fmax`/`fmaxf` wherever that is determinate (no signalling NaN, not two zeros of
opposite signs; two NaNs compared as NaNs), with the bits above the lane, every other register
and the flags.

### Unsigned integer conversions

`import X86Asm.Builtin.Convert`. SSE2 converts only between signed integers and floating
point, so the `uint32_t`/`uint64_t` conversions are sequences. `fw` is `.f32` (`float`) or
`.f64` (`double`); `s` stands for `ss` or `sd`.

```lean
Builtin.u32ToFloat (fw : FloatWidth) (dst : LegacyXmm) (src tmp : Reg64) :
  Except String (Verified Unit)
Builtin.u64ToFloat (fw : FloatWidth) (dst : LegacyXmm) (src tmp : Reg64) (done : Kraken.Label) :
  Except String (Verified Unit)
Builtin.floatToU32 (fw : FloatWidth) (dst : Reg64) (src : LegacyXmm) :
  Except String (Verified Unit)
Builtin.floatToU64 (fw : FloatWidth) (dst tmp : Reg64) (src t1 t2 : LegacyXmm) :
  Except String (Verified Unit)
```

| Block | Code |
|---|---|
| `u32ToFloat` | `movl %src32, %tmp32; cvtsi2sq %tmp, %dst` |
| `u64ToFloat` | `movl %src32, %tmp32; andl $1, %tmp32; addq %tmp, %tmp; orq %src, %tmp; shrq $1, %tmp; testq %src, %src; cmovns %src, %tmp; cvtsi2sq %tmp, %dst; jns done; adds %dst, %dst; done:` |
| `floatToU32` | `cvtts2si %src, %dst` (64-bit destination) |
| `floatToU64` | `movl $imm, %tmp32; bswap %tmp; movq/movd %tmp, %t1; movaps %src, %t2; subs %t1, %t2; cvtts2si %t2, %tmp; movl $0x80, %dst32; bswapq %dst; xorq %dst, %tmp; cvtts2si %src, %dst; ucomis %t1, %src; cmovae %tmp, %dst` |

* `u32ToFloat` zero-extends and converts the nonnegative 64-bit value (exact for `double`,
  one correct rounding for `float`).
* `u64ToFloat`: below `2^63` the signed conversion is right. Otherwise it converts
  `h = (n >> 1) | (n & 1)` (halving with the discarded bit kept as a sticky bit: rounding to
  odd at 63 bits) and doubles it; rounding `h` and doubling equals rounding `n` once
  (lean-hardware-float's `Consumer.u64ToF64_eq`/`u64ToF32_eq`). The code is branch-free up to the
  final doubling.
* `floatToU32` converts to a signed 64-bit integer, which holds every `uint32_t`.
* `floatToU64` (branch-free): `2^63` (`imm` is `0xE043` for `double`, `0x5F` for `float`,
  byte-swapped to `0x43E0000000000000` or `0x5F000000`) goes to `%t1`; `%tmp` gets
  `cvtt(x − 2^63) ^ 2^63` (the subtraction is exact in `[2^63, 2^64)`); `%dst` gets `cvtt(x)`,
  replaced by `%tmp` when `x ≥ 2^63` (`ucomis` clears CF exactly when `x ≥ 2^63`, ordered).

**Contracts** (`u32ToFloat_spec`, `u64ToFloat_spec`, `floatToU32_spec`, `floatToU64_spec`;
the `…Verified` definitions). Memory is unchanged, and so is everything outside the clobbers.

* `u32ToFloat`: the low lane of `%xmm{dst}` becomes `fw.ofUInt32 (low 32 bits of src)`, i.e.
  `C.Single.ofUInt32`/`C.Double.ofUInt32` (C's `(float)`/`(double)` of a `uint32_t`), bits
  511:lane kept; clobbers `{ gprs := [tmp], vecs := [dst] }` (the flags are kept). `src` may
  equal `tmp`; the constructor rejects `tmp = %rsp`.
* `u64ToFloat`: the low lane becomes `fw.ofUInt64 src` (`C.Single.ofUInt64`/
  `C.Double.ofUInt64`), bits 511:lane kept; clobbers `{ gprs := [tmp], vecs := [dst],
  flags := true }`. The constructor rejects `tmp = src` and `tmp = %rsp`; `done` is a fresh
  local label.
* `floatToU32`: `dst` (all 64 bits) becomes `fw.toU32Bits x = cvtt64 x`, the 64-bit
  `cvtts2si` of the low lane `x` of `%xmm{src}`; clobbers `{ gprs := [dst] }` (the flags are
  kept). Where C defines `(uint32_t) x` (`−1 < x < 2^32`, `C.Single.toUInt32? x = some u`),
  this is `u` zero-extended (`toU32Bits_of_toUInt32?`).
* `floatToU64`: `dst` becomes `fw.toU64Bits x` (lean-hardware-float's `Consumer.f64ToU64With`/
  `f32ToU64With` model of this compare-and-subtract sequence, in the default environment);
  clobbers `{ gprs := [tmp, dst], vecs := [t1, t2], flags := true }`. Where C defines
  `(uint64_t) x` (`−1 < x < 2^64`) this is the C value (`toU64Bits_of_toUInt64?`). The
  constructor rejects `dst = tmp`, `t1 = t2`, `t1 = src`, `t2 = src` and `%rsp` for `dst` or
  `tmp`.

**Out of range.** The value contract above is ordinary C's: where `(uint32_t) x` or
`(uint64_t) x` is defined (`−1 < x < 2^32`, or `2^64`), `dst` gets it. Outside that range
ordinary C makes the cast undefined behaviour, and Annex F (F.4) instead requires the invalid
floating-point exception with an unspecified result. Neither gives a value, so the results
below are **these blocks' own policy**: defined for every input, proved
(`toU32Bits`/`toU64Bits` are total), and not a C semantics. In particular a negative `x` is not
reduced modulo `2^32` or `2^64` by C (there is no such C rule); the block's value is just what
its `cvtts2si` computes.

| Input `x` | `floatToU32` (`dst`, 64 bits) | `floatToU64` |
|---|---|---|
| NaN | `0x8000000000000000` | `0x8000000000000000` |
| `−2^63 ≤ x ≤ −1` | two's complement of `trunc x` (64 bits) | two's complement of `trunc x` |
| `x < −2^63`, `−∞` | `0x8000000000000000` | `0x8000000000000000` |
| `2^32 ≤ x < 2^63` | `trunc x` (64 bits) | (in range) |
| `x ≥ 2^63`, `+∞` | `0x8000000000000000` | `x ≥ 2^64` and `+∞`: `0` |

So `floatToU32(−1.0)` is `0xffffffffffffffff` (all ones) and `floatToU64(2^64)` is `0`.

**Not Annex F's exception.** The blocks do not implement Annex F's out-of-range behaviour:
they do not guarantee the invalid exception. Some out-of-range inputs raise it as a side effect
(a NaN, or a `cvtts2si` of a value outside the signed 64-bit range), but many do not:
`floatToU32` of `−2^63 ≤ x ≤ −1` (for example `−1.0`) or of `2^32 ≤ x < 2^63`, and `floatToU64`
of `−2^63 ≤ x ≤ −1`, set no invalid flag. The
contracts say nothing about MXCSR, because Kraken does not model it. Other MXCSR effects, also
not modelled: the conversions set inexact when they round; `floatToU64` also runs the
conversion it does not select, so it sets invalid for in-range `x ≥ 2^63` and can set inexact
spuriously; a signalling NaN sets invalid in `ucomis`/`subs`. With exceptions masked (the
default) none of this changes a result.

The harness (`tests/builtins/run.sh`) compares the integer-to-float blocks with GCC's casts
(edge values around `2^24`, `2^53`, `2^63` and `2^64`, ties both ways, inputs that need the
sticky bit, then random ones; garbage above bit 31 for `u32ToFloat`) and the float-to-integer
blocks with GCC's casts in range (only there: outside it the casts are undefined, and the
harness is clean under `-fsanitize=float-cast-overflow`) and with the table above out of it
(zeros, ±0.5, values next
to −1, `2^32`, `±2^63` and `2^64`, infinities, quiet and signalling NaNs, subnormals, extremes,
then random values of magnitude `2^−2` to `2^66`), with the bits above the lane, every other
register and the flags (where kept). For every block of this section and `fmin`/`fmax`, the
harness also enters with DF set at random and checks it is kept, and on AVX machines checks
that bits 255:128 of every `%ymm` register are kept (legacy SSE). `BuiltinTests` runs each
checked fragment in Kraken from a state with every register set and checks its declared
`clobbers` against the whole final state (all 32 vector registers at 512 bits, the flags, DF,
the segment bases, memory).

### `fma`

`import X86Asm.Builtin.Fma`. C's `fma(x, y, z)` and `fmaf`, `x * y + z` rounded once, on the
`float` (`.f32`) or `double` (`.f64`) low lanes of three registers:

```lean
Builtin.fmaVerified (fw : FloatWidth) (acc x y : LegacyXmm) : Verified Unit
```

It is the single instruction `vfmadd231ss`/`vfmadd231sd %xmm{y}, %xmm{x}, %xmm{acc}`: the
addend `z` is in `%xmm{acc}`, which gets the result. The three registers may coincide (both
sources are read before the write), so there is no `Except` constructor. It needs the CPU
feature `fma` (`--features=fma`), which the instruction checker asks for.

**Contract** (`fma_spec`), for both widths and every choice of registers: `%zmm{acc}` becomes
`fmaValue fw acc x y`, where

* the low lane is `fw.fmaLane x y acc` of the old lanes (`fmaValue_lane`), which is
  lean-hardware-float's `F32.fma`/`F64.fma` (`fmaLane_eq_f32`, `fmaLane_eq_f64`): one rounding to
  nearest-even, NaN operands propagated quieted as the SDM says;
* bits 127:32 (`f32`) or 127:64 (`f64`) of `%xmm{acc}` are kept, and bits 511:128 are cleared
  (`fmaValue_hi`; a VEX encoding, unlike the legacy SSE `fabs`/`fneg`);
* memory is unchanged, and so is everything outside `{ vecs := [acc] }`: the flags, DF and the
  segment bases included.

As for every SSE operation in Kraken, MXCSR is assumed at its default and the exception flags
are not modelled. The harness (`tests/builtins/run.sh`) compares it against C's `fma`/`fmaf`
(libm) on edge patterns, on random bit patterns and on cancelling inputs (`z = -(x * y)`
rounded, so the result is the product's rounding error), with aliased registers, checking bits
127:w of `%xmm{acc}` (and, on AVX machines, that bits 255:128 of `%ymm{acc}` are cleared and
those of every other `%ymm` kept), every other register, the flags and DF; a NaN result need
only be a NaN there, since the NaN libm returns may differ in payload. `BuiltinTests` also runs
it in Kraken from the full state and checks `{ vecs := [acc] }` against the whole final state.

### `Const.zero`

`import X86Asm.Const.Zero`. `Const.zero (dst : LegacyXmm) : Verified Unit` is
`xorps %xmm{dst}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become zero, which is +0.0 as a
`float` and as a `double`, and bits 511:128 and everything else, the flags included, are
unchanged (`zero_spec`; clobbers `{ vecs := [dst] }`). It is resolver-free
(`zeroProg_resolverFree`, by `rfl`), so `Const.zeroLinked dst = (zero dst).toLinked _` is the
same contract linked against every resolver at every position of every unit. `Const.loadFloat`
emits it for +0.0 (`Const.isPosZero`; not -0.0), where its result is `FloatConst.Loaded`
(`Const.zero_loaded`). It needs neither the pool nor a scratch register (unlike `xorl %eax, %eax; movd %eax, %xmm0`,
which also clobbers the flags).

### Select

`import X86Asm.Select.Spec` (code in `X86Asm.Select`). A conditional move on the flags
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
case split on either): the proofs step the instructions with `X86Asm.Step`, which describes
each instruction's next state through `Reg64s.set64` and `mergeLow`.

**Tests** (both blocks): `lake test` (printed forms, feature gating, runs in Kraken's
semantics) and `tests/builtins/run.sh`, linked with GCC: every builtin against GCC's builtins
(and the defined result at zero) on edge and random values at every width, `Select` against C
ternaries for every condition code with the flags set by the trampoline or by a `cmp` of two
values, every register outside the clobbers (all general-purpose and `xmm` registers) and the
unclobbered flags preserved, `trap` raising `SIGILL`.

### Block.copy and Block.set

`X86Asm.Block.Code` (code) and `X86Asm.Block.Spec` (contracts). `Block.copy` copies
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
* unrolled forms of more than `maxUnrolled` = 4096 bytes (possible only with `repThreshold`
  raised above 4096): the move and instruction lists are built by non-tail recursion, one stack
  frame per move, so a much larger unrolled request could exhaust the stack while the program
  is built. The limit does not switch forms (`useRep` depends only on `repThreshold`): a request
  above 4096 bytes is accepted only if its threshold already selects the rep form, and is
  otherwise rejected (e.g. 4097 bytes with `repThreshold := 8192`); an accepted unrolled request
  is at most 4096 bytes (`CopyArgs.ok_unrolled_le`, `SetArgs.ok_unrolled_le`);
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
and return under the System V ABI. Memory outside the operands satisfies the same frame
predicate `R` before and after (the contracts preserve `R`; they do not by themselves equate
the two memory fragments, e.g. `R := fun _ => True` says nothing about their contents). A
caller states byte-for-byte preservation by instantiating `R` with equality to a concrete
fragment (`R := Eq m`). `Clobbers.Agree` says every register outside the clobbers, the flags and DF are unchanged.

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

`X86Asm.Linked` (`Linked G`) is the form of a building block that is not label-closed: it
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
`Fixup.value`/`RelocKind.range`, `X86Asm.Link.Range`, for a displacement that ends its
instruction), and `AbsFits a` for an absolute address held in a sign-extended 32-bit
displacement (`R_X86_64_32S`). The proofs do not use these conditions. They check field
ranges at the addresses `lv` supplies, not that `lv` matches the emitted instruction sizes or
can be realised by an assembler (a `WellFormedLayout` may give one `endbr64` `0x7fffffff`
bytes, as in `tests/ChainTests.lean`). The range guarantee is therefore conditional: when `lv`
is the layout of the actually encoded unit, every reference the contract covers fits its
relocation field.

Memory images are explicit separation conjuncts of the precondition: `DataImage A ds a` is the
bytes of the data directives `ds` laid out from `a` (a `.byteArray` as its bytes, a `.word n e`
as the little-endian value of `e` with labels at `A` and `.` at the word), `emp` for none.

**Resolvers.** The contract holds linked against every resolver, so linked blocks run in the
same execution as code proved with `Link.Runs R` (in a PIC body, `R` is the link model's
`M.resolver`). `Link.Runs.thenLinked` (`X86Asm.Link.Chain`) runs `Link.Runs` code and then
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

**CET landing pads.** `Program.checkLandingPads p pads` (`X86Asm.Program.LandingPads`)
reports `missingLandingPad l` for each `l ∈ pads` not defined in an allocated code section of
`p` with `endbr64` as the next item that occupies bytes (only labels, CFI, `.loc`, comments, empty
data and `.p2align 0` may come between, in the same `Section` entry); a `lock endbr64` does not count
(`as` rejects it). The section test is a conservative policy on the input section's flags
(`exec` and `alloc`), not a statement about the final mapping: a non-allocated section is
normally in no load segment, though a linker script could still collect it into an executable
output section. It indexes every label's first definition in one traversal
(`Program.padIndex`), so it is linear in the program and the pads. `Program.check` and
`Program.checkLink` do not know which labels are indirect-branch targets, so a backend emitting
`Linked` fragments under CET runs this check with the union of their `landingPads`.

### Jump.table

`X86Asm.Jump`: `table form cet jt cases r : Linked (Mem 64 → Prop)` is an indexed jump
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
  `Jump.rel_runs`. They reach a state whose pc is the case label's address; that an
  instruction is executable there is a separate premise (`Resolves` can hold for a label on
  data or at the end of the unit). Only a `Cet.endbr` dispatch (a tracked `jmp`) needs
  `endbr64` at its targets, which `Program.checkLandingPads` checks; `Cet.notrack` and `Cet.off`
  dispatches need no pads (their `landingPads` are empty).
* **Bounds-checked variant.** `tableChecked form cet jt dflt cases r`: `cmpq $n, %idx;
  jae dflt` before the dispatch, with `n = cases.length < 2^31`. Any index is allowed; the next
  pc is `A cases[i]` if `i < n` (unsigned) and `A dflt` otherwise (`CheckedPost`); the flags are
  clobbered as well (`checkedClobbers`). The precondition also requires the `jae`'s 32-bit
  displacement from its end (directive 2) to `dflt` to fit (`RipFits`) and the dispatch's
  `CodeFits` at directives `2 + k`. Theorem `Jump.checked_runs`.
* **Shadow stacks.** An object with any table dispatch, checked or not, does not get the SHSTK
  bit ("Hardening", rules 7 and 8); a compiler that wants SHSTK lowers its switches without
  tables. The stack-protector check follows the bounds-checked dispatch into its cases (it
  relies on the check to know which entries are read), but not an unchecked `Jump.table`.

### Const.loadFloat and the constant pool

`X86Asm.Const`: `FloatConst` is a `float` (`.f32 bits`) or `double` (`.f64 bits`) bit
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

`import X86Asm.Atomic.Spec` (1, 2, 4 and 8 bytes; code in `X86Asm.Atomic.Code`),
`X86Asm.Atomic.Wide` (16 bytes, `cmpxchg16b`) and `X86Asm.Atomic.Lib` (libatomic calls).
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
  old value in the low `w` bits of `src` (`mergeLow w src₀ v`); and/or/xor/nand (`fetchOpV`,
  `loop_spec`; needs `src`, `tmp`, `%rax` distinct and `base ∉ {%rax, tmp}`) clobber `%rax`,
  `tmp` and the flags and return the old value in the low `w` bits of `%rax`
  (`mergeLow w rax₀ v`). Effect: object `op.apply v (low w src)`.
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
when **every** access to the object, in every unit and library, uses an atomic implementation
compatible with it: hardware accesses that are atomic at 16 bytes with respect to the inline
`lock cmpxchg16b` (not necessarily the same opcode). The incompatible case is a software lock
the inline code does not take: libatomic may implement a 16-byte object with a lock (what it
does depends on the libatomic build and the CPU), and an inline access racing with a
lock-based libatomic access can tear the object or lose an update. The harness does not race
the two (the outcome is not deterministic).

**Read-only 16-byte objects.** `lock cmpxchg16b` writes the object even when it only loads
(with its own value), so the inline load needs writable memory; and libatomic's
`__atomic_load_16` may itself use `cmpxchg16b`, so it is not guaranteed not to write either. The
object of every 16-byte atomic load must be in writable memory, unless the runtime is known not
to write.

**Inline 16 bytes** (`X86Asm.Atomic.Wide`; needs `Feature.cx16`, which `checkInstr` requires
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

**libatomic** (`X86Asm.Atomic.Lib`), for every 16-byte object (the default) and for sizes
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
`Order.casOk`), operand buffers that visibly overlap (same base register, `LibSpec.overlap`,
comparing the displacements modulo `2^64` as the address computation does, so 0 and `2^64`
overlap), a generic size of `2^64` or more (`sizeOk`; `2^64 - 1` is
accepted), or a base or value register that is an argument register (`SetupOk`). A `LibCall`
carries the proofs of `SetupOk`, `ordersOk` and `shapeOk` (displacements in range, `sizeOk` and
no visible overlap), so a directly constructed one meets them too.

**Separation.** A call's operand buffers must be pairwise disjoint, as the contracts require
(`⋆`): the `n` bytes at `obj` and `ret` of a load, `obj` and `val` of a store, `obj`, `val` and
`ret` of an exchange, `obj`, `exp` and `des` of a compare-exchange, and the 16 bytes at `obj`
and `exp` of `compareExchange16` (`LibSpec.separate`). An exchange whose result buffer is the
object, for example, cannot deliver the old value. `libCall` rejects every such pair on the same
base register whose displacements are less than the size apart; overlap through different base
registers cannot be seen and is the consumer's obligation.

The consumer places the call where `%rsp` is 16-byte aligned; it clobbers every caller-saved
register. The whole call is proved at the call boundary (`X86Asm.Link.LibAtomic`):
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
overlapping operand buffers (`LibSpec.overlap`) are rejected, and all 36 compare-exchange order pairs, at 16 bytes and
generic, against a written-out table of the 14 C11 allows, the opt-in inline 16-byte blocks, the 16-byte libatomic calls and the generic ones at 16
and 24 bytes, checked by `Program.check`, `checkCodeModel .pie` and `checkInstr [cx16]`,
assembled with `as --fatal-warnings`): each function single-threaded against C (at 16 bytes,
fetch_add and fetch_sub across a carry and a borrow; a load must leave the object unchanged, a
successful CAS the expected slot, a generic call its input buffer), then four pthreads racing
on one object (counters, per-thread bits with concurrent toggling of others, exchange with
unique IDs at every size and for the generic calls, checked by occurrence counts: every ID put
in, and the initial one, is taken out or left in the object exactly once, with fewer exchanges
at 1 byte so the IDs fit; the generic object's every word checked after the join, CAS-loop counters, torn-value checks for loads and
stores from an object seeded with a valid value, libatomic counters with C's generic CAS
racing; every load order C11 allows under contention), and the store-buffering litmus test,
which must never give `r0 = r1 = 0` with seq_cst stores or with the seq_cst fence. Its control,
relaxed stores without a fence, must give `r0 = r1 = 0` at least 10 times (the rounds are
quadrupled until it does, each run at most about 20 million rounds, and the run is otherwise
inconclusive, a failure), and the checked runs use the control's number of rounds. With fewer
than two CPUs available (`sched_getaffinity`) the litmus test is skipped and says so;
`compare.sh`'s check that the seq_cst fence is `mfence` remains. At 16 bytes
the libatomic functions race with C's 16-byte atomics and the inline ones only with each other.
Every thread has its own generator and counters, merged after the join.

### Tls.address

`X86Asm.Tls`: `Tls.address cm syms sym dst iePic : Except String Access`, the address of
the thread-local `sym` in the current thread (`Tls.access`, when accepted: `address_ok`). An
undefined weak thread-local symbol (`nullableName`, possibly absent) is **rejected**: no TLS
sequence yields a null address for an absent symbol (ld resolves such a general-dynamic access
in an executable to the thread pointer plus 0, a valid address). Otherwise the model
(`Tls.model`) is `CodeModel.tlsModel cm (CodeModel.preemptibleName cm syms sym) iePic`:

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
  `initialExec_runs`): under `Wf`, a link model that agrees with the symbol table on
  preemptibility (`Agrees`), and the loader assumptions (`%fs:0` holds the thread pointer,
  the GOT slot holds the TP offset), the code leaves `tlsAddr sym` in `dst`; `model_exec`: in an
  executable every accepted symbol gets a static model.
* **Dynamic models** (`X86Asm/Link/Tls.lean`): `address_localDynamic` and
  `address_generalDynamic` reduce to `localDynamic_correct` and `generalDynamic_correct`.
  Both are stated at the call boundary (`X86Asm.Link.CallOut`), since `__tls_get_addr` is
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

### The dynamic area

`import X86Asm.Frame.Dynamic` (code in `X86Asm.Frame.Code`; the full description is in
`FRAMES.md`). For a frame with `FrameConfig.dynamic` (which forces the frame pointer; static
slots are then addressed from `%rbp`). Each takes a `CheckedFrameConfig` and returns
`Except String Fragment` (code with its `Clobbers`); the contracts are `FragmentSpec`
theorems about the code.

* `Frame.dynAlloc c size dst lbl (log2Align := 4)`: allocate `size` (`DynSize.reg r`, unchanged,
  or `DynSize.imm n`, `n < 2^31`) bytes aligned to `2^k`, `k = max 4 log2Align ≤ 30`, below
  `%rsp`; `%dst` gets the block. The new `%rsp` is `dynTarget C N k O = ((C - N) & -2^k) - O`
  (`C` the old `%rsp`, `O` the outgoing-argument area), so it stays 16-aligned and later calls
  find their stack arguments below the block. Unless the distance moved is zero (then nothing is
  touched), the byte below `%rsp` is read first and every page moved past is probed
  (stack-clash protection); a size that would wrap the stack pointer
  traps (`ud2`) before `%rsp` moves. Clobbers `%rsp`, `%r11`, `%dst` and the flags. `lbl` is a
  fresh label prefix.
* `Frame.alloca`: `dynAlloc` without a mark; the epilogue frees the block. The frame must have
  `FrameConfig.alloca`, under which `Frame.mark` and `Frame.release` fail (a release could free
  a live `alloca` block); unreleased `dynAlloc`s may be mixed in.
* `Frame.mark c i` / `Frame.release c i`: save `%rsp` in slot `i` / restore it (no flags, only
  `%rsp` for release). The slot must exist, be at least 8 bytes, 8-aligned, and not outgoing.

Proved (`docs/FRAMES.md`, "Dynamic frames"):

* `dynAllocProg_spec`: the allocation moves `%rsp` from `C` to the target, changes only `%r11`
  and the flags, and leaves memory satisfying `Reserve d C ⋆ F` (the probes are inside the
  reservation and rewrite words with their own values); `dynResult_spec` gives `%dst`.
* `dynBlock_le`, `dynBlock_aligned`, `dynTarget_aligned`: the block lies below the old `%rsp`
  and is `2^k`-aligned; `%rsp` stays 16-aligned.
* `FrameInvD.dynAllocProg`: the dynamic frame invariant (static slots from `%rbp`, the slot
  contents `S`, the save area and return address) holds across an allocation.
* `mark_spec`, `release_spec`, `mark_dynAlloc_release`: release restores the mark across an
  allocation, every register but `%r11` and `%dst` as before.
* `leave_dyn_spec`, `function_correct_dyn`: a dynamic frame's procedure goes from `SysV.Call` to
  `SysV.Ret` whatever its body left allocated, for any slot area size (a probed allocation of
  a page or more included, `probedAlloc_spec`).
* `function_correct_dyn_sp` (in `X86Asm.Frame.Protector`): the same with the stack
  protector, for `fnProgSP` (prologue, canary store, body, canary check and `jne`, epilogue,
  `ret`, failure path): an intact canary returns with `SysV.Ret`, an overwritten one reaches
  the failure label (the outcome is stated for the canary the body leaves, about which the
  body's postcondition says `K c`); `function_correct_dyn_sp_intact`: a body that keeps the
  canary returns.

Tested by `tests/BlockInvariantsTests.lean` (registers, memory footprint and results from
random states), the frames harness and the dynamic-stack harness (VLA loops, `alloca`,
unwinding, guard pages, three code models).

### The stack protector

`import X86Asm.Frame.Protector` (code in `X86Asm.Frame.Code`). With
`FrameConfig.stackProtector` the frame has an 8-byte canary above every slot and below the
saved registers (`canary_between`). The guard is the word at `%fs:0x28` (glibc's thread
control block `stack_guard`).

* The canary store, at the end of the prologue: `movq %fs:40, %r11; movq %r11,
  canaryOffset(%rsp); xorl %r11d, %r11d`.
* `Frame.canaryCheck c fail`: `movq canary, %r11; xorq %fs:40, %r11; jne fail` (the canary
  from `%rbp` in a dynamic frame, else from `%rsp`). Clobbers `%r11` and the flags.
* `Frame.protectedEpilogue c fail last`: the check, then `Frame.epilogue`.
* `Frame.failPath fail cm`: `fail: call __stack_chk_fail` in the code model's form
  (`CodeModel.call`: through the GOT, `call *__stack_chk_fail@GOTPCREL(%rip)`).
* `Frame.functionWith cfg name body opts` assembles a protected function: the store after the
  prologue, a protected final epilogue, and the failure path after it (`FnOptions.failLabel`,
  default `.Lssp_fail.<name>`; `FnOptions.endbr` for `endbr64`, `FnOptions.codeModel`).

Proved (the guard as a cell `Slot g G`, `G = fsBase + 0x28`): `canaryStore_spec` (the slot gets
`g`, `%r11 = 0`); `canaryCheckProg_rbp`/`_rsp` (`ZF` iff the canary equals `g`, nothing else
but `%r11` and the flags changed); and the epilogue contract `canaryCheck_contract`: an intact
canary falls through to the epilogue proper, an overwritten one reaches `fail`. These compose
with a dynamic frame in `function_correct_dyn_sp` (the body may change the canary slot, but must
keep the guard cell and the `%fs` base); for static protected frames the composition is not
proved (the blocks are). Tested by the
block-invariants test, the frames harness (protected random frames) and the hardening harness
(overflows abort in `__stack_chk_fail`, glibc's and a replacement). `Target.stackProtector`
makes `check` require this shape around every `ret` ("Hardening").

## Inline assembly

`X86Asm.InlineAsm` (issue #48; PLAN.md, "Inline assembly blocks") reads a GNU extended
inline-asm template, *after* the compiler has substituted the operands, into checked
instructions, or refuses it. Nothing is ever passed through as text. Everything is total and
pure.

```lean
def parseTemplate (template : String) (clobbers : List String := [])
    (features : FeatureSet := []) : Except InlineAsm.Error (Array Item)
def checkClobbers (items : Array Item) (outputs : List Output) (clobbers : List String) :
    Except ClobberCheckError Unit
def Att.parseInstr : String → Except Att.ParseError Instr
```

The result is a list of `Item.instr` items in the current section (none for the barrier `""`);
`clobbers` is checked for unknown names, `features` are the enabled CPU features for
`checkInstr`. The CLI hook is `lean-verified-asm inline-asm` (see "The CLI").

**Statements, separators and comments** (the GNU `as` manual, "Statements" and the i386
"Special Characters" node, checked against `as` 2.46 as a black box). A statement ends at a
newline or `;`; tabs are spaces, so `"\n\t"` joins are plain separators; empty statements are
skipped. `#` starts a comment to the end of the line, anywhere on it (`;` after it separates
nothing; `#APP` and `# 12 "f.c"` lines are comments and change no bytes). `/* … */` reads as one
space, even across lines (so it never separates statements: `nop /*⏎*/ nop` is one statement,
as for `as`); an unterminated one is refused. `/` is not a comment character on x86-64
GNU/Linux (`as` reads it as division). Strings and character constants are recognised (so the
`;` in `.ascii "a;b"` and the `#` in `$'#` neither separate nor comment) and refused.

**Statements.** A first word followed by `:` is a label definition, a first word starting
with `.` a directive, and both are refused, as are strings and character constants. Statements
that are only prefixes (`lock;`, `rep;`) apply to the next statement, as in `as`, when that
keeps the bytes: `as` emits such a prefix before the next instruction's own prefixes (`lock;
incw (%rax)` is `f0 66 ff 00`, but `lock incw (%rax)` is `66 f0 ff 00`), so a fold is kept only
when the encoder's bytes for the folded instruction are the prefix bytes followed by those of
the instruction alone, with the same relocations, and refused otherwise (`foldedPrefix`: 16-bit
operations, `%fs:`/`%gs:` and 32-bit addresses). Only `lock`, `rep` and `notrack` fold: `as`
2.46 warns about a standalone `data16` or `addr32` ("stand-alone prefix"), so both are refused
(an `addr32` alone also changes the encoding: `addr32; movl sym, %eax` is `67 8b 04 25` with
`R_X86_64_32S`); the other prefixes are refused as on any line (`unsupportedPrefix`). Every other
statement is one instruction, read by the AT&T parser below; it must then have no
`X86.instrIssues`, pass `checkInstr`, and print (`Arch.printInstr`) and parse back to itself.

**The AT&T parser** (`X86Asm.Att`, `X86Asm/Att/Lex.lean` and `X86Asm/Att/Parse.lean`) reads
exactly the language the printer writes (Kraken's `ATT.instr`, which is `x86_64.printInstr`),
plus the relaxations below. It is total and pure, with its own lexer after the GNU `as` manual
(symbol names, the integer forms, `%reg` in any case and with spaces after `%`, `$`, `*`,
`seg:disp(base,index,scale)`, `@modifier` in any case, `{pseudo-prefix}`; numbers are decimal,
octal `010`, hexadecimal and binary `0b101`, signed 64-bit: `0` to `2^63 - 1`, and with a
unary `-` down to `-2^63`; GNU `as`'s unsigned bit patterns above `2^63 - 1`, such as
`0xffffffffffffffff`, are refused; expressions are numbers, symbols,
`sym@modifier` and `.` joined by `+` and `-`, a number with an optional unary `-`, as the printer
writes them, so `$5--5` is `5 - (-5)` as for `as`). Kraken's own parser, which runs on Lean's
tokenizer at run time, is not used.

* **The mnemonic table is derived from the printer.** `Att.samples` lists every Kraken operation
  at every width, with the variants that change the mnemonic (condition codes, `rep`, the
  `movsx`/`movzx` source kinds, `notrack`, the `nop` lengths, prefetch hints, the integer width
  of `movd`/`movq`/`cvtsi2s*`); `Att.table` prints each at every address size, with and without
  `lock`, and files it under the mnemonic it prints (378 mnemonics); the prefixes the printer
  writes (`lock`, `addr32`, `rep`, `notrack`, `data16`, `{disp8}`, `{disp32}`) are collected
  the same way, and any other prefix is refused. `rebuildOp`/`rebuildAvx` fill a sample's
  operands from the parsed ones, with one case per constructor and no wildcard.
* **The printer decides.** A candidate is accepted only if it prints back to the statement: the
  same prefixes, mnemonic and operand tokens (numbers by value; a `0` displacement before `(` and
  an omitted index scale `1` normalised on both sides). Where the printer is not injective (a
  width index the operation does not use, as for `ret` or the scalar SSE operations), the first
  candidate in table order wins (`W64` first; `setcc` at `W8`; `W128`; address size `W64`).
* **Relaxations**, each assembling to the same bytes as the canonical spelling (the corpus
  differential checks each): any case, spaces between tokens (but a space must follow the
  mnemonic, as `as` refuses `movl%eax,%ecx`); the prefixes of a statement in any order
  (`rep addr32 movsb`), and a redundant `addr32` with 32-bit address registers; a size suffix
  the printer leaves out, on the mnemonics `as` 2.46 accepts it on (black-box checked: `lea`,
  ADX, BMI, bit scans, `cmovcc`, `setcc`, `shld`/`shrd`, `bswap`, the `cvt` conversions) when
  it is the operation's width, and `q` on `call`, `ret`, `leave` and an indirect `jmp` (not
  `jmpq foo` or `addll`); a size suffix the printer writes left out when exactly one width of
  a general-purpose instruction fits (`mov %eax, %ebx`; otherwise `ambiguousSuffix`, as for
  `mov $1, (%rax)`; never for vector instructions: `mov %rax, %xmm1`); the GNU and Intel
  aliases (`jz`, `setnae`, `cmovc` and the other condition-code synonyms, `sal`, `cqo`, `cdq`,
  `cwd`, `cdqe`, `cwde`, `cbw`, and `movzbl`/`movslq`-style names with a register source);
  `xchg` with the memory operand first; a shift or rotate without a count (by 1); `0(…)` for
  `(…)`, `(b,i)` for `(b,i,1)`, and a signed zero (`$-0`, `-0(%rax)`).

**Correctness evidence.** A theorem `parseInstr (print i) = .ok i` is not proved: the printer
is string formatting, and it is not injective (unused width indices). The evidence is tests:

* `att-roundtrip quick` (CI step "Inline-asm corpus") and `att-roundtrip large` (nightly,
  next to the large encoding oracle, with seed 20261212 and the run number): every
  instance of the encoding oracle's generator (`Encoding.acceptedCases`, seed 20261212; 28,234
  quick and 1,395,407 large), all accepted by the checker, prints and parses back to *exactly*
  itself (0 needing the unused-index allowance the tool also checks for);
* `att-roundtrip lines FILE…` on the golden corpus (`scripts/golden.sh`): every instruction line
  of every generated `.s` file parses and reprints to the identical line;
* `inline-asm-kraken-diff` (test only, with `supportInterpreter`): on every statement of the
  corpus and its printing, wherever both this parser and Kraken's run-time parser accept, they
  give the same instruction;
* the `as` corpus differential (below) and the unit tests in `tests/InlineAsmTests.lean`.

**Refusals** (`InlineAsm.Error`: the position, line and column from 1, the statement, and a
`Refusal`):

| Refusal | Construct |
|---|---|
| `directive` | any statement whose first word starts with `.` (`.byte`, `.pushsection`, `.p2align`) |
| `labelDefinition` | a first word followed by `:` (`1:`, `foo:`, `.L1:`, `foo: nop`) |
| `localLabelReference` | `Nb`/`Nf` (`jmp 1b`, `jne 1f`) |
| `pseudoPrefix` | a pseudo-prefix the printer does not write (`{vex}`, `{load}`, `{store}`) |
| `unsupportedPrefix` | a prefix the printer does not write (`repe`, `repne`, `fs`, `data32`, `xacquire`) |
| `danglingPrefix` | prefixes at the end of the template (`lock`, `nop; lock`) |
| `foldedPrefix` | a prefix in its own statement that `as` would emit before the instruction's own prefixes (`lock; incw (%rax)`, `rep; movsw`, `lock; addl %eax, %fs:(%rax)`), and any standalone `data16` or `addr32` |
| `unknownMnemonic` | an instruction Kraken lacks (`cpuid`, `pause`, `lfence`, `rdtsc`, `int3`, `syscall`, …) or an unknown word |
| `unsupportedInstruction` | a known mnemonic, but no instruction prints as the statement (`rep ret`, `movq %r8d, %rax`, `nop nop`, `jz .+2`) |
| `ambiguousSuffix` | no size suffix, and the operands do not determine the size (`mov $1, (%rax)`, `push $1`) |
| `movabs`, `mnemonicSuffix` | `movabs` (Kraken's AST does not record it: `movq $1, %rax` is not `movabsq $1, %rax`), `mov.s`/`.d8`/`.d32` |
| `stringLiteral`, `characterConstant`, `unsupportedCharacter`, `unsupportedNumber`, `syntax`, `unterminatedComment` | lexical and syntactic: strings, `'c`, `/`, `~`, `\`, `(` in an expression, non-ASCII and other characters, `1_0`/`0o10`/`1.5`/numbers beyond 64 bits, malformed operands (`(%eax,%rbx)`, `%es:`, `@bogus`), an open `/*` |
| `formIssues`, `rejected`, `roundTrip` | the printer would be unfaithful, the instruction checker refuses it (unencodable, unsupported, a feature disabled: `lock addl %eax, %ebx`, `movl $4294967296, %eax`, `popcnt` without `popcnt`), or it does not print back to itself |
| `unknownClobber` | a clobber name that is not a register, `cc` (or `flags`), `memory` or `redzone` |

References to symbols (`foo(%rip)`, `call foo`, `jne .Lcarry` for `asm goto`) are accepted; as
for every instruction, `Program.check` requires them to be defined or declared once the items
are in a program.

**Clobbers** (`checkClobbers`; GCC manual, "Extended Asm"). Clobber names are GCC's register
names, with or without `%`: `rax`/`eax`/`ax`/`al`/`ah` all name `%rax` (and so on; `r8`/`r8d`/
`r8w`/`r8b`), `xmmN`/`ymmN`/`zmmN` vector register `N`; the x87, MMX and mask registers are
accepted (no Kraken instruction writes them); `"cc"` (and GCC's alias `"flags"`), `"memory"`,
`"redzone"`. Outputs are register operands, `Output.gpr r` or `Output.vec n`; a memory output
(`=m`) grants nothing. Every issue is reported, with the item's index:

* a general-purpose or vector register written must be an output or a clobber;
* a status-flag write needs `"cc"`;
* a memory write needs `"memory"`, including a store to a memory output: that is sound
  whatever the output's size and however its address registers change in the block (GCC users
  routinely declare `"memory"` for an asm that stores); string stores, `push`, `call` and the
  memory forms of `bts`/`btr`/`btc` with a register bit index (which may write any word) are
  memory writes;
* the one exception is the red zone, `[%rsp-128, %rsp)` (System V ABI, 3.2.2): a store written
  with 64-bit addressing as `d(%rsp)`, a literal `d`, no index and no segment, that lies wholly
  in it needs only `"redzone"`;
* the red-zone rule, for the whole block and independent of the order of its instructions: if
  any instruction names the stack or frame pointer (`%rsp`, `%esp`, `%sp`, `%spl`, `%rbp`,
  `%ebp`, `%bp`, `%bpl`) in any operand, or writes `%rsp` (`push`, `call`; refused anyway,
  below), every memory write of the block (explicit, implicit as for `stos`/`movs`, or a
  bit-string write) needs `"redzone"` as well. Any register may then hold an address computed
  from the stack pointer, along any path (`leaq -8(%rsp), %rax; movq %rbx, (%rax)`, also
  before a backward `jmp`), and `%rbp` may be a frame pointer equal to it (so the barrier
  `lock orl $0, (%rsp)` needs `"redzone"` too). Without such a name
  a store is taken not to reach the red zone: values the compiler passes in through the
  operands are outside this check (pointing an operand into the red zone is the compiler's
  choice, and its red-zone data is not addressable from C);
* `%rsp` is never written (GCC: the stack pointer must be the same after the `asm`), so `push`,
  `pop`, `call`, `ret`, `leave` and `andq $-16, %rsp` are refused whatever the clobbers;
* the direction flag is clear at function boundaries (System V ABI) and compiled code relies
  on it: `cld` is always allowed; after `std`, `cld` must follow before any branch and before
  the end.

**Soundness of the write set** (`InlineAsm.effects`). It is syntactic, one exhaustive case per
Kraken `Operation`/`AvxOperation` constructor, and over-approximate (a shift by zero writes the
flags). It is not proved: Kraken has no footprint lemma, and none of this repository's
proved write sets covers the whole instruction set (the peephole pass's `RInstr.writes` is
proved for its few rewritable forms; `Hardening.writes` lists only general-purpose registers
and maps `%ah` to none). It is validated by `lake test` (`tests/InlineAsmTests.lean`): every
instruction of the corpus and 124 more, covering the integer, SSE and FMA operations the encoder
accepts (direct branches name a label and are not run: the synthetic layout defines none),
is stepped once with `Executable.step` from 200 pseudo-random states each (`LXA_INLINE_STATES`;
memory and vector registers from pools of 16 prebuilt random contents), and every
general-purpose register, vector register, status flag, the direction flag, the segment bases
and the program counter that change must be in the write set. For memory, every changed byte
must lie in the declared explicit stores at the addresses computed in the state (base, index,
scale, displacement, segment base, 32-bit truncation); with a dynamic or implicit store, or a
`%rip`-relative address, the test checks only that some store is declared, which is enough
because every such store needs `"memory"`, all or nothing.

**Tests.** `tests/inline-asm/run.py` (CI step "Inline-asm corpus") runs `inline-asm-gen` on
`tests/inline-asm/corpus.json`, 260 templates of common idioms (barriers, `nop`, `mfence`,
`lock`-prefixed read-modify-writes in both spellings, `xchg`, `cmpxchg`/`cmpxchg16b`, `bswap`,
`bsf`/`bsr`, `popcnt`/`lzcnt`/`tzcnt`, `add`/`adc` and `sub`/`sbb` chains, `mul`/`div`/`mulx`,
`adcx`/`adox`, `rep movs`/`stos`, shifts and rotates, `%fs:`/`%gs:` loads, SSE and FMA,
`%rip` and `@GOTPCREL` references, branches out for `asm goto`, comments, case, numbers, every
relaxation) and the refusals above. For every accepted template, `as --64 --fatal-warnings` on
the original text and on the printed items gives the same `.text` bytes and relocations, and
`checkClobbers` gives the entry's expected verdict; every refusal has its expected kind (and,
where given, line and column), and the corpus records whether `as` accepts the original, so
the refusals of valid GNU assembly (mostly Kraken's missing instructions, `docs/KRAKEN.md`)
are listed.
## Stepping scalar SSE

`X86Asm.Sse.Step` is for a client that proves its own emitted code correct by stepping it
instruction by instruction (symbolic execution in Kraken's semantics). It imports only Kraken
and `X86Asm.Feasibility.Float` (with `Feasibility.ConstPool` and lean-hardware-float), never the
builtins, `X86Asm.Step` or `X86Asm.Verified`; `tests/SseStepUse.lean` imports it alone.
`X86Asm.Step` and `X86Asm.Builtin.SseStep` re-export it.

**Read after write** (`X86Asm.Regs`): `get64_set64_self`/`_ne`/`get64_set64` for
`Reg64s`; `get512_set512_self`, `get512_set512_ne` (distinct `RegMm`), `get512_set512` (the
`if` form) for `RegZmms`; the legacy-SSE write of a 128-bit value to `%xmm{r}`, which replaces
bits 127:0 of `%zmm{r}` and keeps bits 511:128: `setLegacy_xmm`, `get512_setLegacy_self`/`_ne`
(`RegZmms.setLegacy`), `setAvxLegacyReg_xmm`, `get512_setAvxLegacyReg_self`/`_ne`
(`MachineData.setAvxLegacyReg`), `replaceLow_lo128`, `replaceLow_hi128`; on lanes
(`lane z r n`, the low `n` bits of `%zmm{r}`): `lane_set512_legacyLow` (after a scalar
operation), `lane_set512_replaceLow` (after a load or `movd`/`movq`), `lane_set512_ne`; and
`get_low`, `set_low32` (a 32-bit write zero-extends), `set_low64`.

**Steps** (`X86Asm.Step`). Each lemma steps the directive at index `k` of any program `p`
(`hk : p[k]? = some …`; `sseI o` is the legacy SSE instruction `o`): from `Eventually` at index
`k + 1` in the state after the instruction, it gives `Eventually` at `k`. The state after is
a record update of `s`, written with `RegZmms.set512`, `Reg64s.set64`, `legacyLow` (low `n` bits
of `%zmm{d}` replaced, the rest kept), `BitVec.replaceLow`, `Mem.storeInt` and lean-hardware-float's
functions, the ones Kraken uses (`X86Float.F64.add`, `F32.cvtt64`, `F64.cmpRflags`, …: default
environment, MXCSR not modelled; the arithmetic and the conversions to floating point round to
nearest even, while `cvttss2si`/`cvttsd2si` truncate toward zero, so `1.75` converts to `1`,
and give the integer indefinite value, `0x80000000` or `0x8000000000000000` for a 64-bit
destination, for a NaN, an infinity or an out-of-range result). Every memory form is at 64-bit
address size (`sseI` is `.avx .W64 .W128`); the address-size-prefixed forms (`.avx .W32 .W128`,
e.g. `addsd 16(%eax), %xmm0`, whose address Kraken truncates to 32 bits and zero-extends) are
not covered. A memory source `.mem a` is read at `ea p k s a` (its linear address in that
directive of the unlinked executable `p.toExecutable`, which resolves no symbol; `ea_baseDisp : ea p k s (baseDisp r d) = s.regs.get64 r + d.toBitVec`
evaluates `d(%r)`, e.g. `d(%rsp)`), from the `n.bytes` bytes starting there. The hypothesis
`Mem.loadInt s.dmem (ea p k s a) n.bytes = some i` says they are mapped and hold `i`, and the
value read is `BitVec.ofInt n.bits i`. `Mem.loadInt_sep` gives the hypothesis from a separating
conjunct `s.dmem =⋆ Eq (bs.At (ea p k s a)) ⋆ F` together with `bs.length = n.bytes` and
`n.bytes ≤ 2 ^ 64` (its premise on the span's size for 64-bit memory, `by decide` for the SSE
widths), with `i = Int.ofBytes bs`. Stores need the span mapped (`… = some j`) and leave
`Mem.storeInt s.dmem (ea p k s a) n.bytes v.toInt`.

**Effect equations.** Under `Effects.All` (so in the `Eventually` lemmas) Kraken's access checks
pass straight through. A client whose predicate on effect trees tells a permission fault from a
successful step (a weakest precondition with a fault branch for `require_read_access span` and
`require_write_access span`) needs the checks kept. Every lemma `X` of the table has an equation
`X_interp`, from which `X` is derived, for any `Labels` and `SymbolResolver` instances (an
executable's `labels` and `resolver`), any span `q` and any continuations `next`, `jmp`:

```lean
-- addsdMem_interp (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
Directive.interp (sseI (.addsd (.xmm d) (.mem a))) s q next jmp =
  .require_exec_access q fun _ =>
    Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
      next { s with zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
        (X86Float.F64.add (lane s.zmms d 64) (BitVec.ofInt 64 i))) }
```

A register form is `.require_exec_access q fun _ => next {…}`; a store has
`.require_write_access` and `next { s with dmem := Mem.storeInt s.dmem (eaAt q s a) n.bytes … }`.
These assume the operand's bytes are mapped (`hm`). Each memory form also has `X_interp_raw`,
which assumes nothing about memory and from which `X_interp` is derived: the access check comes
first, as in Kraken, and the lookup after it, `loadCont s (eaAt q s a) w (fun v s' => next …)`
or `storeCont s (eaAt q s a) w v next`. `loadCont`/`storeCont` are the value or store when the
bytes are mapped (`loadCont_of`, `storeCont_of`) and `nonmem_load`/`nonmem_store` otherwise, so
a client proves that a refused access faults without knowing whether the bytes are mapped
(`load_raw`, `store_raw` for `MachineData.load`/`store`).
`eaAt q s a` is the operand's linear address in a directive spanning `q` (`ea p k s a` is
`eaAt` at index `k` of `p`); `eaAt_baseDisp` evaluates `d(%r)`. `step_instr` gives
`Executable.step p.toExecutable ⟨s, addrOf k⟩ ret` at an instruction `i` as its
`Directive.interp` over `[addrOf k, addrOf (k + 1))`, continuing at `addrOf (k + 1)`.
`step_instr_withResolver R` does the same for the linked executable
`p.toExecutable.withResolver R` (the layout unchanged), interpreting with `R`, so that a
relocated memory operand has its linked address and span.

**Spans.** `Kraken.require_access acc addr n ok` is the check Kraken makes for an `n`-byte access
at `addr`, loads and stores alike. When `addr.toNat + n ≤ 2^64` it is one check of the span
`[addr, addr + n)` (`require_access_of_le`); when the span crosses 2^64 it is two checks, of
`[addr, 2^64)` and then of `[0, addr + n - 2^64)` (`require_access_of_lt`). The equations keep
`require_access` as Kraken produces it; these two lemmas turn it into the constructors.

| Form | Register source | Memory source |
|---|---|---|
| `adds*`, `subs*`, `muls*`, `divs*`, `sqrts*` (`ss`, `sd`) | `addss`, …, `sqrtsd` | `addssMem`, …, `sqrtsdMem` |
| `cvtss2sd`, `cvtsd2ss` | `cvtss2sd`, `cvtsd2ss` | `cvtss2sdMem`, `cvtsd2ssMem` |
| `ucomiss`, `ucomisd` (flags from `cmpRflags`) | `ucomiss`, `ucomisd` | `ucomissMem`, `ucomisdMem` |
| `cvtsi2ss`/`cvtsi2sd`, 32- (`l`) and 64-bit (`q`) source | `cvtsi2ssl`, `cvtsi2ssq`, `cvtsi2sdl`, `cvtsi2sdq` | `…Mem` of each |
| `cvttss2si`/`cvttsd2si`, 32- (`l`) and 64-bit (`q`) destination | `cvttss2sil`, …, `cvttsd2siq` | `…Mem` of each |
| `movss`, `movsd` | `movss`, `movsd` (register to register) | `movssLoad`, `movsdLoad`, `movssStore`, `movsdStore` |
| `movd`/`movq` into `%xmm` (`movIn n`, `n = W32`, `W64`) | `movIn` | `movInMem` |
| `movd`/`movq` out of `%xmm` (`movOut n`) | `movOut32`, `movOut64` | `movOutMem` |
| `movq` between `%xmm` registers (bits 127:64 cleared) | `movqXmm` | |
| `xorps` | `xorps`, `xorpsSelf` (`xorps %xmm{r}, %xmm{r}`: bits 127:0 cleared) | |

The generic forms `scalar`, `scalarNM` (an `n`-bit source and `m`-bit result, as for the
float/double conversions) and `scalarMem`, and `movScalar`, `movScalarLoad`, `movScalarStore`,
take the operation and a proof `ho` that Kraken's interpretation of it is `sseScalar`/
`movScalar` (by `fun _ _ _ => rfl`), so `mins*`/`maxs*` are covered too. Every form but
`ucomis*` leaves the flags unchanged.

**Linked runs.** The rules above step `p.toExecutable`. A linked run (`LRuns`) steps
`p.toExecutable.withResolver R`, whose symbol values are `R`'s, so a relocated memory operand
may be elsewhere: there it is at `eaL R p k s a` (`eaAt` with `p`'s labels, `R`, and the
directive's span), not at the unlinked `ea p k s a`; for `d(%r)` both are `%r + d`
(`eaL_baseDisp`). Every form `X` of the table has `X_linked R`, the same rule on
`step1 (p.toExecutable.withResolver R)` with its memory premise at `eaL R p k s a`. Each is its
effect equation through one adapter, `linked` (no data access), `linkedRead` or `linkedWrite`,
which a client can use for its own forms.

Example (`tests/SseStepUse.lean`, a hand-written sequence with spilled inputs): `movsd
8(%rsp), %xmm0; addsd 16(%rsp), %xmm0; cvttsd2si %xmm0, %rax` steps with `movsdLoad`,
`addsdMem` and `cvttsd2siq` (each memory hypothesis by `rw [ea_baseDisp]`), and the final `%rax`
and `%xmm0` lane are read with `get64_set64_self`, `lane_set512_legacyLow` and
`lane_set512_replaceLow`. `addsd_wp` steps the `addsd` through its effects instead
(`step_instr`, `addsdMem_interp`, `eaAt_baseDisp`, `require_access_of_le`) for a weakest
precondition with a fault branch. Both it and `addsd_denied` assume `hfit`,
`(%rsp + 16).toNat + 8 ≤ 2^64`: the read's span does not cross 2^64, so it is one check
(`require_access_of_le`; without `hfit` it would be the two of `require_access_of_lt`). Besides
execute permission on the instruction's own span (an explicit hypothesis, `hx`), the only read
check is then of `[%rsp + 16, %rsp + 24)`. `addsd_denied` shows the refused read faulting
without a `Mem.loadInt` hypothesis (`addsdMem_interp_raw`).

## JSON

A program can be given as JSON, so that a backend written in any language can target the
library (through the `lean-verified-asm` CLI or `Program.fromJson`). The format mirrors the Lean
types of this document and Kraken's AST one to one: every constructor has a JSON form and back.

| Module | Contents |
|---|---|
| `VerifiedAsm.Json.Basic` | JSON helpers and their lemmas |
| `X86Asm.Json.X86` | instructions, operands, constants: `X64.encInstr` / `X64.decInstr` |
| `VerifiedAsm.Json.Program` | `Program.encodeJson`, `Program.decodeJson`, `Program.encodeJsonString`, `Program.decodeJsonString` over any `Arch` with an instruction codec (`JsonFmt.Codec A`); they do not run the checker |
| `VerifiedAsm.Json.RoundTrip` | the round trip for every lawful codec (`JsonFmt.LawfulCodec A`) |
| `X86Asm.Json.Program` | x86-64's codec (`JsonFmt.codec`), and the functions above at `x86_64`: `Program.toJson`, `Program.fromJson`, `Program.toJsonString`, `Program.fromJsonString` |
| `X86Asm.Json.RoundTripX86`, `X86Asm.Json.RoundTrip` | the x86-64 round-trip theorems |
| `schema/program.schema.json` | the JSON Schema (draft 2020-12) of the x86-64 instance (`"target": "x86_64"`) |
| `scripts/json-v1-to-v2.py` | converts files of format version 1 to version 2, in place |
| `tests/json/` | fixtures (`valid/`, `invalid/`), their expectations (`cases.json`) and the test script `run.py` |

The rest of this section describes the x86-64 instance: the format as the x86-64 functions
(`X86Asm.Program.toJson`, `fromJson`, …), the CLI and the schema read and write it, with
`"target": "x86_64"` and Kraken's x86-64 instructions as payloads. Over another architecture
`A`, the generic decoder (`Program.decodeJson A`) requires `"target"` to be that architecture's
`Codec.target A`, and the instruction and constant payloads are its codec's; the rest of the
format is the same. The decoders take their target this way: `Program.decodeJson A` (and
`decodeJsonString A`) is for the target `A`, the x86-64 functions for `x86_64`, and each refuses
a program for another target (`target: expected "x86_64", got "aarch64"`).

### Versioning

The top-level object is

```json
{ "format": "lean-verified-asm", "version": 2, "target": "x86_64",
  "files": [ … ], "symbols": [ … ], "sections": [ … ] }
```

`format`, `version` and `target` are required; `files`, `symbols` and `sections` default to
empty. The decoder checks `format` and then `version` before anything else, and refuses every
version other than 2 (`unsupported format version 3: this decoder reads version 2 only`), so a
file of a later version is never half-read; the schema has `"version": {"const": 2}`. Any change
that a version-2 decoder would misread gets a new version number. `target` must be `"x86_64"`
(over another architecture, its codec's `Codec.target A`); the CLI also requires it to be its
`--target=` (see "The CLI").

**Version 1** was `{"format": "lean-x86-64-asm", "version": 1, "arch": "x86_64", …}`: the same
format but for those three fields (version 2 renamed the format, and the field `arch` to
`target`). It is no longer read: a file whose `format` is `"lean-x86-64-asm"` is refused,
whatever its version, with a message saying so (exit 3 in the CLI).
`scripts/json-v1-to-v2.py FILE...` converts files in place. It converts a file only if the
version-1 decoder would read its header: valid JSON without duplicate keys, an object at the
root, a decoded `format` of `"lean-x86-64-asm"` and a `version` whose exact value is 1 (`1.0`
and `10e-1` included); others are left alone. It rewrites the three fields in the text (so the
layout and the order of the keys stay) and uses that text only if it decodes to exactly the
expected version-2 object, re-serialising the object otherwise (with a note); the new file
replaces the old atomically. The fixtures under `tests/json/` were converted with it (six that
the version-1 decoder could not read either, by hand).

### Values

* **Integers** are JSON numbers with an integral value, of any size (`3`, `3.0` and `30e-1` are
  all 3; `1.0000000000000001` is not an integer). Decoders and validators must not round them
  through floating point: 64-bit values are common (`tests/json/run.py` reads numbers as
  Python `Decimal`s). A huge exponent is cheap to reject: `0e-999999999999` is 0, and
  `1e-999999999999` is not an integer, without computing `10 ^ 999999999999`.
* **The text parser's exponent limit** is separate from these integer semantics, which are
  `Program.fromJson`'s (on a `Lean.Json` value). The CLI and `fromJsonString` read text with
  Lean core's `Json.parse`, which refuses a positive exponent above 100000 before the decoder
  sees the number (`exponent too large`, exit 3), even where the value is a valid integer:
  `{"zero": 0e100001}` passes the schema as 0 but is refused. Negative exponents have no such
  limit. Producers should write integers without exponents.
* **Names** (labels, symbols) are JSON strings, exactly as in `Kraken.Label` (UTF-8). Any
  string decodes, the empty one included; which names GNU `as` can take (`invalidLabelName`) is
  `check`'s question, and the schema does not restrict them either.
* **Constant expressions** (`ConstExpr`):

  | `ConstExpr` | JSON |
  |---|---|
  | `int64 i` | `i` (a number in `[-2^63, 2^63)`) |
  | `label l` | `{"label": "l"}` |
  | `sym m l` (`l@m`) | `{"sym": "l", "modifier": "GOTPCREL"}`; modifiers `GOTPCREL`, `PLT`, `tpoff`, `gottpoff`, `tlsgd`, `tlsld`, `dtpoff` |
  | `before_current_instruction`, `after_current_instruction` | those strings |
  | `add a b`, `sub a b` | `["add", a, b]`, `["sub", a, b]` |

  So `call puts@PLT` is `{"rel": ["sub", {"sym": "puts", "modifier": "PLT"},
  "after_current_instruction"]}` and `leaq .LC0(%rip), %rdi` has the displacement
  `["sub", {"label": ".LC0"}, "after_current_instruction"]` (see *x86-64 instruction and data
  forms* for the shapes the printer accepts).
* **Registers** are strings without `%`: `rax`…`r15`, `eax`…`r15d`, `ax`…`r15w`,
  `al`…`r15b` (with `sil`, `dil`, `spl`, `bpl`), `ah`, `bh`, `ch`, `dh`; vector registers
  `xmm0`…`xmm31`, `ymm0`…, `zmm0`…. A register's width must be the operand's: the decoder
  rejects `"rax"` in a 32-bit operation.
* **Addresses** (`AddrExpr`): `{"base": "rbp" | "rip" | null, "index": {"reg": "rcx",
  "scale": 1 | 2 | 4 | 8} | null, "disp": const, "seg": "fs" | "gs" | null}`; every field is
  optional (`null`, displacement 0). Base and index registers are 64-bit names; the address size
  is the instruction's `addrSize`.
* **Operands**: a register-or-memory operand is a register or `{"mem": address}`; a source
  operand (`Operand`) is also `{"imm": const}`; a shift count is `"cl"` or `{"imm": const}`; a
  branch target (`RelRegOrMem`) is `{"rel": const}`, a 64-bit register or `{"mem": address}`.

### Instructions

An instruction is an object whose `op` is the Kraken constructor's name. A regular instruction
(`Instr.regular`) has `size` (the operation size: 8, 16, 32 or 64, required), `addrSize` (32 or
64; default 64) and `lock` (default `false`); a vector instruction (`Instr.avx`) has `vsize`
(128, 256 or 512) and `addrSize` instead. The operands are named fields:

| `op` | fields |
|---|---|
| `mov add adc sub sbb and or xor bts btr btc` | `dst` (reg/mem), `src` (operand) |
| `movsx movzx` | `dst`, `srcSize` (the source width), `src` (reg/mem) |
| `push` | `src` (operand) |
| `pop inc dec neg not` | `dst` |
| `setcc` / `cmovcc` | `cc`, `dst` / `cc`, `dst` (register), `src` |
| `movs stos` | `rep` (Boolean) |
| `lea` | `dst` (register), `addr` (address) |
| `adcx adox tzcnt lzcnt bsf bsr popcnt` | `dst` (register), `src` (reg/mem) |
| `cmp test bt` | `a` (reg/mem), `b` (operand) |
| `mul imul1 div idiv` | `src` (reg/mem) |
| `mulx` | `hi`, `lo` (registers), `src` |
| `imul` | `dst` (reg/mem or `null`), `src1` (reg/mem), `src2` (operand) |
| `shl shr sar rol ror rcl rcr` | `dst`, `count` |
| `shld shrd` | `dst`, `src` (register), `count` |
| `bswap` | `dst` (register) |
| `xchg xadd cmpxchg` | `dst` (reg/mem), `src` (register) |
| `cmpxchg16b` | `addr` |
| `rorx` / `shlx shrx sarx` | `dst`, `src`, `imm` (const) / `dst`, `src`, `count` (register) |
| `jcc` / `jrcxz` | `cc`, `target` (a label name) / `target` |
| `jmp call` | `target` (branch target), `notrack` (default `false`) |
| `nop` / `nopalign` / `prefetch` | `length` / `alignment`, `pad` (or `null`) / `hint` (`t0 t1 t2 nta`), `addr` |
| `leave cbw cwd cld std ret ud2 hlt endbr64 mfence` | none |
| `movups movaps movapd movdqu movdqa movss movsd andps andpd andnps andnpd orps orpd xorps xorpd addps subps paddd pand pandn por pxor pshufb` and the `v…`/`sha256…` moves | `dst`, `src` (vector register or memory) |
| `pshufd palignr pblendw vprord vpsrld` | `dst`, `src`, `imm` |
| `movIn vmovIn` / `movOut vmovOut` | `srcSize`, `dst` (vector register), `src` (reg/mem) / `dstSize`, `dst` (reg/mem), `src` (vector register) |
| `movq vmovq` | `dst`, `src` (vector registers) |
| `addss addsd subss subsd mulss mulsd divss divsd sqrtss sqrtsd minss minsd maxss maxsd cvtss2sd cvtsd2ss` | `dst` (xmm register), `src` (xmm register or memory) |
| `ucomiss ucomisd comiss comisd` | `a` (xmm register), `b` (xmm register or memory): the flags from comparing `a` with `b` |
| `vfmadd132ss` … `vfnmsub231sd` (the 24 FMA3 scalar forms) | `dst`, `src2` (xmm registers), `src3` (xmm register or memory), in Intel order |
| `cvtsi2ss cvtsi2sd` / `cvttss2si cvttsd2si` | `srcSize`, `dst` (xmm register), `src` (reg/mem) / `dstSize`, `dst` (register), `src` (xmm register or memory) |
| `vpaddd vpshufb vpermi2q vpermi2d` / `vpternlogd` / `vshufps vinserti64x4` | `dst`, `src1`, `src2` / `dst`, `src2`, `src3`, `imm` / `dst`, `src1`, `src2`, `imm` |
| `vzeroupper` | none |

Condition codes are Kraken's names: `o no c nc z nz be a s ns p np l ge le g`. Example:

```json
{"op": "mov", "size": 32, "dst": {"mem": {"base": "rbp", "disp": -4}}, "src": {"imm": 7}}
```

is `movl $7, -4(%rbp)`. Everything the AST can express can be written, including forms the
checker rejects (AVX, unencodable operands); the decoder checks only what the types need.

### Items, sections, symbols

Each item is an object with exactly one field, naming its kind:

| JSON | `Item` |
|---|---|
| `{"instr": instruction}` | `kraken (.instr i)` |
| `{"label": "l"}` | `kraken (.label l)` |
| `{"bytes": [0, 255, …]}` | `kraken (.byteArray b)` |
| `{"word": {"size": n, "value": const}}` | `kraken (.word n e)` |
| `{"zero": n}` | `zero n` |
| `{"align": k}`, `{"alignAssemblerFill": k}` | `align k .explicit`, `align k .assembler` (the assembler chooses the fill): pad to the next multiple of `2^k` (the boundary; `0` to `2^k - 1` bytes are emitted) |
| `{"loc": {"file": f, "line": l, "column": c}}` | `loc f l c` (`column` defaults to 0) |
| `{"cfi": {"op": "startproc" \| "endproc" \| "defCfa" \| "defCfaRegister" \| "defCfaOffset" \| "offset" \| "restore" \| "rememberState" \| "restoreState" \| "adjustCfaOffset" \| "relOffset", "reg": n, "offset": i}}` | `cfi c` (with the fields the directive has; `adjustCfaOffset`'s `offset` is its `delta`) |
| `{"comment": "text"}` | `comment t` (any string; the checker refuses one that is not a printable line) |
| `{"int": {"size": n, "value": v}}` | `Item.int n v` (`v` must fit; 1, 2, 4 or 8 bytes) |
| `{"float32": bits}`, `{"float64": bits}` | `Item.float32Bits`, `Item.float64Bits` (the IEEE bit pattern as an unsigned integer) |
| `{"string": "s"}`, `{"cstring": "s"}` | `Item.bytes` of the UTF-8 bytes, `Item.cstring` (with a NUL) |

The last five are input shorthands: `int`, floats and strings are bytes in the program, so
`Program.toJson` writes them as `bytes`.

A section is `{"name": n, "items": [ … ]}`, where `n` is the ELF name of a standard section
(`".text"`, `".data"`, `".rodata"`, `".rodata.str1.1"`, `".rodata.cst8"`, `".rodata.cst16"`,
`".bss"`, `".tdata"`, `".tbss"`) or `{"custom": "name", "flags": {"alloc": true, "write": false,
"exec": false, "merge": false, "strings": false, "tls": false, "entsize": 0, "nobits": false}}`
(every flag optional, with these defaults).

A symbol is `{"name": "f", "binding": "local" | "global" | "weak", "visibility": "default" |
"protected" | "hidden" | "internal", "type": "function" | "object" | "tls_object" | "notype",
"definition": d}`, with the `Symbol` defaults (global, default, notype, undefined) for omitted
fields, and `d` one of `null` (undefined), `{"atLabel": {"size": {"bytes": n} | {"untilLabel":
"l"}, "log2Align": k}}` (`log2Align` defaults to 0) and `{"common": {"size": n, "align": a}}`.
`files` is the list of source file names for `.loc` (numbered from 1).

`tests/json/valid/hello.json` is a complete example (a `main` calling `puts@PLT`).

### Decoding, strictness and errors

`Program.fromJson : Json → Except String X86Asm.Program` and
`Program.fromJsonString : String → Except String X86Asm.Program`. Unknown fields are errors,
so a misspelt optional field is never silently ignored. Errors name the place, as a path:
`sections[0].items[1].instr(mov).dst: "rax" is not a 32-bit general-purpose register`.

The decoder checks only what the Lean types need: field types, names of registers of the right
width, integers in range, known enumerations. It does **not** check that the program makes
sense: symbol resolution, operand legality, encodability, code-model rules and everything else
are `check`'s job, and decoded programs go through the same `check` as programs built in Lean.

### Encoding and the round trip

`Program.toJson : X86Asm.Program → Json` writes every field (no shorthands, data as `bytes`),
and `Program.toJsonString : X86Asm.Program → Except String String` pretty-prints it with object
keys in sorted order, so equal programs give byte-identical text. Lean's JSON parser reads at
most `JsonFmt.maxNesting` (10000) levels of nested arrays and objects, so `toJsonString`
refuses a program nested deeper (only a data word with a constant expression thousands of
operators deep can be) rather than print text `fromJsonString` cannot read back; `lake test`
checks a program at exactly the limit round trips and one level more is refused.

**Theorem** `X86Asm.JsonFmt.fromJson_toJson : Program.fromJson p.toJson = .ok p`, for every
program `p`: the core's `VerifiedAsm.Program.decodeJson_encodeJson`, which holds for every
architecture whose codec decodes what it encodes, with x86-64's codec lawful by
`X64.decInstr_encInstr` for every instruction (built from `X64.decAddr_enc`,
`X64.decOperation_enc`, …) and `X64.decConst_enc` for every constant expression (by induction
on it; `X64.decAddr_enc` uses it for displacements). This is at the level of `Lean.Json` values; Lean core's JSON printer and
parser (the text layer) are trusted and tested: `lake test` checks
`fromJsonString (toJsonString p)` on generated programs covering every `Operation` and
`AvxOperation` constructor, every item, CFI directive, symbol and section form, the encoding
oracle's instruction instances and the building blocks' sample programs.

### The schema

`schema/program.schema.json` (JSON Schema draft 2020-12) describes the same format, shorthands
included, and the same local constraints as the decoder where JSON Schema can say them (an
`int` item's size is 1, 2, 4 or 8, with the value range of that size). It cannot express
register widths, symbol resolution or operand legality; those are the decoder's and the
checker's. CI validates (with Python's `jsonschema`) every fixture and
every generated program against it, and runs the Lean decoder and checker on every fixture
(`tests/json/run.py`): the valid fixtures must pass both, and each invalid one must fail with
its expected error, whether the schema catches it or only the decoder or checker can.

## The phase-safe API

`X86Asm.Interface`:

```lean
structure Target where
  codeModel : CodeModel := .nonPic       -- --pie, --pic
  features : FeatureSet := []           -- --features=
  cet : Bool := false                    -- --cet
  landingPads : List Kraken.Label := []  -- tracked indirect branch targets (Linked.landingPads)
  iePic : Bool := false                  -- initial-exec TLS allowed in a shared library
  assumeCopyRelocs : Bool := false       -- --assume-copy-relocs: rely on copy relocations
  stackProtector : Bool := false         -- --stack-protector: every ret guarded by a canary check

def check : Target → X86Asm.Program → Except (Array Error) CheckedProgram
def print : CheckedProgram → (opts : PrintOptions := {}) → String
def emit : Target → X86Asm.Program → (peephole : Bool := false) → (opts : PrintOptions := {}) →
    Except (Array Error) String                                     -- check, then print
def emitJson : Target → String → (peephole : Bool := false) → (opts : PrintOptions := {}) →
    Except (Array String) String                                    -- decode, check, print
def peephole : CheckedProgram → (cfg : Peephole.Config := {}) → CheckedProgram
def encodeObject : CheckedProgram → (compDir : Option String := none) → Except Error ByteArray
def emitObject : Target → X86Asm.Program → (compDir : Option String := none) →
    (peephole : Bool := false) → Except (Array Error) ByteArray  -- check, then encodeObject
```

`print`'s `opts` are the printing options of "Printing": the target decides `cet` and `shstk`
(IBT under `Target.cet`, SHSTK when the shadow-stack check passes), and `opts`' values for them
are ignored; the caller decides the rest (`declsAtUse`).

`check` runs every checker, reusing them as they are, and reports all errors
(`Error.program` for a `CheckError` with its position, `Error.instr` for an instruction,
`Error.branchRange`, `Error.unsupported`, `Error.stackProtector`):

1. `Program.check` (structural);
2. `checkInstr t.features` on every instruction (encodable, CPU features enabled);
3. `Interface.branchRangeErrors`, short branches: `jrcxz` has only an 8-bit displacement (unlike
   `jmp`/`jcc`, which `as` relaxes to the near form when needed), and `as` rejects one whose
   target is out of reach. The distance to a target in the same section entry is bounded from
   above, counting every item in between at its largest size (`instrMaxSize`, shared with the
   link checker: an instruction as 15 bytes, the architectural maximum, whatever form `as`
   picks, a `jrcxz` 2 and a `jecxz` 3; data exactly; `.p2align k` as `2 ^ k - 1`
   bytes, the alignment capped at `maxLog2Align`; the `jrcxz` itself at its own 2 bytes, 3 for
   `jecxz`), and must be at most 127 bytes
   forward from the end of the `jrcxz` or 128 back. A target in another entry of the same
   section has no bound and is refused; one in another section is `checkLink`'s
   (`narrowReference`);
4. `Program.checkLink t.codeModel t.iePic t.assumeCopyRelocs` (code-model rules and emitted
   relocations);
5. under `cet`, `Program.checkLandingPads` for `Target.cetLandingPads`, below;
6. under `stackProtector`, `Hardening.protectorIssues` (see "Hardening"): every `ret` is guarded
   by a canary check branching to a call of `__stack_chk_fail` (`Error.stackProtector`;
   `CheckedProgram.stackProtected`).

`print` declares IBT under `cet`, and SHSTK too exactly when `Hardening.shstkCompatible` holds.
`Target.frame cfg` and `Target.fnOptions` give the frame configuration and function options for
the target (`stackProtector`, and `endbr64` under `cet`).

**CET landing pads.** Under `cet` the output declares IBT, so every place a tracked
(non-`notrack`) indirect `jmp` or `call` can reach must start with `endbr64`. **The guarantee
is syntactic and limited**: the checker does not follow values through registers and memory.
It refuses the specific address forms listed below, and requires `endbr64` at the address-taken
labels and exported symbols of code sections. **Of the inferred targets, only labels defined
in this program's executable sections are checked** (explicit `Target.landingPads` entries are
always required: one that is undefined or not in a code section gives `missingLandingPad`): a
reference to an external symbol, with or without an addend
(`.quad ext+4`, `ext+4(%rip)`), is the other object's business and is not checked, and neither
is a destination loaded from run-time state or a jump-table dispatch that does not add the
table base (see the end of this section). The IBT note means the program passed these checks,
not that it is IBT-compatible at run time.

First, a code address must be formed by naming its label (`Interface.unnamedCodeAddresses`,
`Error.unnamedCodeAddress`). Refused under `cet`:

* a `%rip`-relative operand with a literal displacement (`7(%rip)`);
* `label + k` with `k ≠ 0` for a label of a code section, in an instruction operand or an
  absolute data word (`.Lt+4(%rip)`, `.quad .Lt+4`);
* a PC-relative data word `l + k - .` to a code label (`k = 0` included), unless it is exactly
  `k` bytes past the last label `L` before it with only data, zero-size items and `.p2align 0` in
  between (it is then `l - L`, the jump-table entry form `Jump.table` writes);
* a tracked indirect `jmp`/`call` through a numeric absolute address (`jmp *0x1000`; a
  `%fs:`/`%gs:`-relative slot is not one).

**Assumption: a jump-table word `l - L` is dispatched as `L + word`**, so it reaches `l`. The
checker cannot verify the dispatch code of a program given as JSON; a dispatch that added the
word's own address instead would reach `l + k`, which is not checked. `Jump.table` dispatches
satisfy the assumption by construction (its proved contract, `Jump.table_jumps`: the dispatch
jumps to the indexed label). **Not covered:** a destination loaded from run-time state (a
`%fs:`/`%gs:`-relative callback slot, a function pointer stored at run time) names no label, so
no landing pad is checked for it. `CheckedProgram.namedCodeAddresses` states exactly the
syntactic property (`unnamedCodeAddresses = []`), not that every tracked destination is
covered.

Integer constants are not taken for addresses: code that makes a code address from a number,
or by arithmetic on an address (`lea .La(%rip), %rax; add $16, %rax`), is outside the check.
Then a landing pad is required at every label of a code section that could be a target
(`Target.cetLandingPads`):

* `landingPads`: labels the caller knows its tracked branches reach (none from the CLI);
* every global or weak symbol defined at a label of a code section (another object may branch
  to it indirectly);
* every label of a code section whose address the program takes: named by a data word, or by
  an instruction other than as a direct `call`/`jmp`/`jcc`/`jrcxz` target.

This over-approximates. The cases of a jump table are address-taken, so under `cet` they need
`endbr64` even when the dispatch is `notrack`: use `Jump.Cet.endbr` tables, or `Cet.notrack`
without `--cet`.

`CheckedProgram` has a private constructor and carries the proof that `checkErrors` found
nothing, so `print` can only be given a checked program. Its lemmas: `wellFormed`
(`program.check = []`), `checkLink` (so `Program.relocs_ok` applies), `instr_ok` (every
instruction passes `checkInstr`), `branchRange`, `landingPads`, `namedCodeAddresses`,
`noStackProtector`; `check_ok_iff` and
`check_ok` relate `check` to `checkErrors`. `print c` is `c.program.print { cet := c.target.cet }`.
`encodeObject c` and `emitObject` write the object instead (see "Direct ELF output").

**Determinism.** Decoding, checking and printing are pure functions of the input and the
target (the printer walks the program's lists in order), so the same program gives
byte-identical output; constant-pool labels are `.LCP<i>` in first-interning order, and a repeated constant
reuses its first label. `lake test` checks both (building the same pool and switch programs
twice), and `tests/json/run.py` runs the CLI twice on every fixture and generated program and
compares the outputs byte for byte.

**Debug line information.** `Item.loc f l c` before an instruction, with `files`, prints
`.file n "name"` and `.loc f l c`; `as` turns them into the DWARF line table. The fixture
`tests/json/valid/debug_lines.json` (two functions, from `src/a/util.c` and `src/b/util.c`: the
same basename in different directories, and every `.loc` with a nonzero column) is assembled,
and `run.py` decodes the line program from `readelf --debug-dump=rawline` and checks that the
row in effect at every instruction's address (`objdump -d`) has the full path (directory and
name), line and column of the last `.loc` before it.

## The CLI

```
lean-verified-asm input.json -o out.s --target=x86_64|aarch64 [--pic|--pie] [--features=f1,f2,...]
            [--cet] [--stack-protector] [--assume-copy-relocs] [--peephole] [--emit=asm|obj]
            [--decls-at-use]
lean-verified-asm inline-asm --target=x86_64 [--clobbers cc,memory,...] [--output REG]...
            [--features=...] TEMPLATE
```

`--target=` is required, in both forms (exit 1 without it). `x86_64` is the one target the CLI
has; `aarch64` is reserved and refused as not yet supported (exit 2), and any other name is a
usage error (exit 1). `--cet` is x86-64's own option: with another target it is refused
(exit 1, `--cet applies only to --target=x86_64, not --target=aarch64`), as are features the
target does not know; the other options are common to every target. The program's own
`"target"` (see "JSON") must be `--target`'s: `"aarch64"` is not yet supported (exit 2), and an
unknown target, a missing one or another backend's is an invalid program (exit 3; with one
backend, the last cannot happen). The tool is the core driver (`VerifiedAsm.Driver`, which owns
the options, the input, the format, version and target checks, the output and the exit codes)
over a table of backends (`VerifiedAsm.Driver.Backend`; `X86Asm.backend` for x86-64), which
decode, check and write a program for their target.

The first form reads a JSON program, checks it for the target the options describe (`check`), and writes the
GNU `as` source (`print`), or with `--emit=obj` an ELF relocatable object (`encodeObject`,
recording the working directory as `DW_AT_comp_dir`, as `as` does; see "Direct ELF output").
Features are `popcnt`, `lzcnt` (alias `abm`), `bmi1` (alias `bmi`), `cx16`, `adx` (`adcx`,
`adox`), `bmi2` (`mulx`, `rorx`, `shlx`, `sarx`, `shrx`) and `fma` (the FMA3 scalar forms,
`vfmadd231sd` and the like; see "Fused multiply-add"). `--peephole`
runs the peephole pass ("The peephole pass") on the checked program, before either output;
`--emit=asm` is the default. `--decls-at-use` prints each symbol's declarations where it is
first mentioned (`PrintOptions.declsAtUse`, see "Printing"); it is a printing option, and is
refused with `--emit=obj` (exit 1). Under `--stack-protector` a `ret` without
the canary check is a checker error (exit 4).
The CLI's target has no `landingPads`; under `--cet` the address-taken code labels must be
landing pads (see "CET landing pads").

| Exit code | Meaning |
|---|---|
| 0 | success: the output is written |
| 1 | bad command line (including no `--target=`, an unknown target, or `--cet` without `--target=x86_64`), or the input cannot be read |
| 2 | not yet supported: `--target=aarch64`, or a program whose `"target"` is `"aarch64"` |
| 3 | not UTF-8, not valid JSON, or not a valid program (including format version 1, an unknown format version, and a missing or unknown `"target"` or one other than `--target`'s) |
| 4 | the checker rejects the program (every error is printed, with its position) |
| 5 | the output cannot be written (a failed write or flush, e.g. to `/dev/full`) |

The output is opened only after `check` succeeds, so on exit codes 1–4 it is not touched. It is
then written as by any ordinary writer (following symbolic links, truncating an existing file
and keeping its permissions; `/dev/stdout` and pipes work), flushed explicitly, and every write
and the flush are checked: any failure is exit 5. **On exit 5 the output may be truncated or
partly written and must not be used.** A file-size limit (`ulimit -f`) gives exit 5 when
`SIGXFSZ` is ignored; under the default disposition the kernel terminates the process with
`SIGXFSZ`, as for any Unix program. `tests/cli-smoke.sh` checks the exit codes, and that
`--peephole` reaches both outputs: on `tests/json/valid/peephole.json` (a self-move and a
`movl $0` at a global function's `ret`) the object with `--emit=obj --peephole` must differ from
the one without and disassemble to the rewritten code, as must the source; and
`tests/json/run.py` runs the CLI on every fixture and assembles its output (and writes the
object with `--emit=obj` and compares it with `as`'s), and checks exit 5 with `/dev/full` and
under a file-size limit with `SIGXFSZ` ignored.

`inline-asm` runs `parseTemplate` on TEMPLATE (after operand substitution; `--clobbers` takes a
comma-separated list and may repeat; `--output` names a general-purpose or vector register
output and may repeat) and, when any `--clobbers` or `--output` is given, `checkClobbers`. It
prints one JSON object on standard output: `{"ok":true,"items":[…],"printed":[…]}` (the items
in the JSON program format's item encoding, and their printing), exit 0; a refusal
`{"ok":false,"kind":…,"message":…,"line":…,"column":…,"statement":…}` (`kind` as in the
refusal table under "Inline assembly"; no position for a clobber name), exit 4; or a failed
clobber check `{"ok":false,"kind":"clobbers","message":…,"issues":[{"index":…,"issue":…}]}`,
exit 4. A bad command line is exit 1 (also without `--target=`, which may come anywhere among
the arguments), and `--target=aarch64` exit 2. `tests/cli-smoke.sh` checks all three. With `-o`
among the arguments, `inline-asm` is the first form's input file instead (`lean-verified-asm
inline-asm -o out.s --target=x86_64` reads the JSON file `inline-asm`, as before the
subcommand).

## Direct ELF output

`X86Asm.Elf` (milestone 12) writes the ELF64 relocatable object for x86-64 that GNU `as`
makes from the printed source, without running `as`. The architecture-neutral half (the ELF
format, the symbol and string tables, the section table, the line information and
`.eh_frame`) is the core's `VerifiedAsm.Elf` (`Format`, `Dwarf`, `Object`'s `writeObject`),
parameterised by the machine (`ElfArch`: `e_machine`, the debug sections' relocation types,
the CFI convention); x86-64's parameters are `X86Asm.Elf.elfArch`, and `X86Asm.Elf.Object`
keeps the assembler (layout, encoding, relocation kinds and targets) and the CET note:

```lean
def Program.encodeObject (p : X86Asm.Program) (opts : Elf.ObjOptions := {}) :
    Except String ByteArray                                        -- X86Asm.Elf.Object
structure Elf.ObjOptions where
  cet : Bool := false              -- the .note.gnu.property note: IBT ...
  shstk : Bool := false            -- ... and SHSTK (as in PrintOptions)
  compDir : Option String := none  -- DW_AT_comp_dir of the line information
  keepLocals : Bool := false       -- keep every label as a local symbol (as `as -L` does)

def encodeObject : CheckedProgram → (compDir : Option String := none) → Except Error ByteArray
def emitObject : Target → X86Asm.Program → (compDir : Option String := none) →
    (peephole : Bool := false) → Except (Array Error) ByteArray  -- check, then encodeObject
```

`encodeObject` sets the CET note exactly as `print` does (IBT under `cet`, SHSTK when the
shadow-stack checker passes). Like `print` it is deterministic. `Error.object` reports what it
cannot write, and the CLI exits with 4: an instruction the encoder does not have (the
checker accepts some that `as` assembles: label differences in immediates such as
`btq $.Lb-.La`), an instruction `as` encodes with another length (`xchg`
of `%ax` or `%rax` with itself, which `as` writes as a `nop`; a `mov` between the accumulator
and an absolute address at a 32-bit address size, which `as` writes in the `moffs32` form; and
a displacement whose field the encoder makes narrower than `as`, from the constant it narrows
to signed 32 bits at a 32-bit address size or in a `lea` into a 16- or 32-bit register, such as
`-4294967295(%eax)` or `lea -4294967295(%rax), %ecx`, a `disp8` 1 for the encoder and a
`disp32` for `as`; docs/ENCODING.md, "Canonical choices and alternatives"), each refused naming
the `as` path, a
resolved field that does not
fit, a label difference across sections, or a layout-sensitive reference (see
"Layout-sensitive references are refused" below; such a program must use the `as` path). `as`
remains the default path (`--emit=asm`, `print`); the object path is an alternative that every
harness also runs (see "How it is tested").

### What the object contains

The rules below were observed with `as` 2.41 as a black box, and the writer follows them
(`X86Asm/Elf/Object.lean`, `VerifiedAsm/Elf/Object.lean` and `VerifiedAsm/Elf/Dwarf.lean`
document each one where it is implemented):

- **Sections.** A section name's entries are concatenated in program order. `.text`, `.data`
  and `.bss` always exist and come first; the others follow in order of first appearance, each
  followed by its `.rela` section if it has relocations. Then come `.note.GNU-stack` (always),
  the GNU property note under `cet`, the debug sections, `.eh_frame`, `.symtab`, `.strtab` and
  `.shstrtab`. Flags, types and entry sizes are as in the section's directive (TLS sections
  included). A section's alignment is its largest alignment item. Code alignment pads with
  the printer's no-op fill, or, for `align k .assembler`, with GNU `as` 2.46's own fill
  (`asCodeFill`, observed with 2.46; see "Alignment with the assembler's fill"), and other
  sections pad with zeros. Local commons are allocated at the end of `.bss`. Comment items
  contribute nothing.
- **Branch sizes.** Some branches are relaxable: a `jmp` to `label + k`, or a `jcc` to a label,
  where the label is defined in the same section and is not weak. They start short and
  become near when their displacement does not fit. Each round walks the branches in order,
  with the layout so far (earlier branches made near in the round included), and estimates a
  later target at its previous address plus the growth so far, carried through each alignment
  item in between: the padding may absorb the growth, or the growth may push the item past a
  boundary and move the target to the next one, as observed from `as`. Rounds repeat until
  nothing changes. Other
  branches to labels are near. A `jmp` to a constant displacement `k` is short exactly when
  `-128 ≤ k < 128`. `call` is always near, and `jrcxz` always short.
- **Layout-sensitive references are refused.** Some programs mean different things under
  different valid branch sizes, so the writer refuses them and names the `as` path. A value
  depends on a span of bytes when it is any reference except a plain label (addend 0) or a
  modified one:
  - `label + k`, in an instruction or a data word: `label .. label + k`;
  - a constant offset `k` from an instruction (a `jmp` to a displacement, `k(%rip)`):
    `end .. end + k`, with `k` the displacement the encoder writes (narrowed to signed 32 bits
    at a 32-bit address size and in a `lea` into a 16- or 32-bit register:
    `4294967287(%eip)` is `-9(%eip)`, and so is `lea 4294967287(%rip), %ecx`'s);
  - a PC-relative word `label + k - .`: both `label .. label + k` and `. - k .. .`, and, when
    `label` is in the word's own section (a number then, also for `k = 0`), `label .. .`;
  - a label difference `a - b` in a data word: `a .. b`.

  Every span must be stable: closed at both ends, it may contain no relaxable branch and no
  alignment item to `2 ^ k`, `k ≥ 1`, after the section's first relaxable branch, counting one
  that starts at either end even if it adds no bytes (`Item.align 0` never adds any, and
  prints nothing in code). Before a section's first relaxable branch, and between
  two places with neither in between, every byte is where `as` puts it.

  For example, Codex's `jmp .Lb + 5`, with a relaxable `jmp` at `.Lb`, is refused: `as` makes
  that `jmp` near, so `.Lb + 5` is the `ret` after it. Another valid layout makes it short and
  puts `.Lb + 5` in alignment padding. Also refused are `.quad .Lafter - 1` with an empty
  alignment at `.Lafter`, `.long .Lb + 5 - .` in `.data`, and `.quad .Lend - .Lb` over a
  branch (`tests/ElfTests.lean`).
- **Relative jump tables are exempt, under an assumption.** The entries `Jump.table` writes are
  `.long c + 4i - .` at `.Ltab + 4i`. They must form a run of such words directly after the
  label `.Ltab`, in a section with no relaxable branch. Each is read as `c - .Ltab`: a label
  difference, checked as above, when `c` is in the table's section, and otherwise a plain
  reference to `c`. Anything else in that position is refused: a wrong anchor or stride, a gap
  after `.Ltab`, or a relaxable branch in the table's section.

  The assumption is the peephole pass's precondition: **code addresses are abstract labels,
  never observed as numbers** (PLAN.md, "Peephole optimisation"). An entry's value may differ
  from `as`'s when code between the case labels changes size. It names the same case label as
  long as the consumer only adds `.Ltab` back and branches, as `Jump.table`'s dispatch does.
- **Resolved fields and relocations.** Some PC-relative fields without a modifier, whose label
  is defined in the same section, are filled in with no relocation:
  - every data word;
  - an instruction's field when the label is not weak and either is local or is the target of
    a relaxable branch.

  Label differences `a - b` in data are computed. Everything else gets a RELA entry, of the
  encoder's fixup kind or the data word's kind: `R_X86_64_8/16/32/32S/64`, `PC8/PC16/PC32/PC64`,
  `PLT32`, `GOTPCREL`, `GOTPCRELX`, `REX_GOTPCRELX`, `GOTTPOFF`, `TLSGD`, `TLSLD`,
  `TPOFF32/TPOFF64` and `DTPOFF32/DTPOFF64`. A direct `call`/`jmp`/`jcc` to a
  global, weak or undefined symbol itself is `PLT32` (to `sym + k`, `k ≠ 0`, it stays
  `PC32`). A relocation names the target symbol itself in these cases:
  - the target is global, weak, undefined or common;
  - the reference has a modifier;
  - the target is in a mergeable section and the reference is PC-relative or has an addend
    (a `.L` label then becomes a local symbol).

  Otherwise the relocation is against the section symbol, with the label's offset in the
  addend. `as` adds `0x67` for `addr32` on an instruction without a memory operand, and so
  does the writer.
- **Symbols.** The symbol table starts with section symbols, for the sections that relocations
  refer to. Then come the local symbols, the `.L` labels that relocations need (all labels
  under `keepLocals`), the global and weak symbols, undefined names referenced but not
  declared, and `_GLOBAL_OFFSET_TABLE_` when a modifier other than `@PLT` is used. Binding,
  visibility, type and size are as declared (`.size` from `SymSize`). An unreferenced
  undefined weak symbol is left out, as `as` does.
- **Line information** (from `Item.loc` and `files`):
  - `.debug_line` (version 3) has one sequence per section with rows, in the order of their
    first rows. The opcodes are those `as` chooses (`Elf.advanceRow`).
  - A version 3 compilation unit in `.debug_info`, `.debug_abbrev` and `.debug_str`, with
    `.debug_aranges`, and `.debug_ranges` when there are several sections.
  - A `.loc` with no instruction after it gives no row, nor does a `.loc` at line 0 (`as`
    ignores those); no rows means no debug sections.
- **`.eh_frame`** (from `Item.cfi`):
  - One FDE per `.cfi_startproc`/`.cfi_endproc` pair, with `R_X86_64_PC32` initial
    locations.
  - The relative directives are resolved first, as `as` does (`Elf.Fde.resolve`, from the CFA
    offset 8 of the CIE).
  - The CIEs follow `as`: the directives at a procedure's start (up to the first
    `remember_state`/`restore_state`, and before any alignment item to `2 ^ k`, `k ≥ 1`, even
    one that adds no bytes) move into the CIE's initial instructions. The FDE uses
    the newest CIE whose extra instructions are a prefix of them, or a new CIE with all of
    them is written first (`Elf.chooseCie`).
  - Entries are padded to 4 bytes with `DW_CFA_nop`, and the last FDE is padded to the
    8-byte section alignment.

### How it is tested (PLAN.md, Testing item 8)

`tests/elf/compare.py` compares `as`'s object for the printed source with the direct object,
through `readelf` and `objdump` only. Its docstring lists what it normalises. In short:

- **Every other section's bytes, headers and order.** This covers every section except the
  symbol, string and relocation tables, the GNU property note and the debug sections. If the
  bytes of a code section or `.eh_frame` differ, its disassembly, or its decoded frames and
  CIE headers, are compared instead. That is reported as "decoded-equal", and has not happened
  in any harness.
- **The symbols**, as a multiset, and in each object `.symtab`'s `sh_info` against the
  bindings (the first non-local symbol).
- **The relocation sections' headers**: the section each applies to and its symbol table, by
  name, and its flags, entry size and alignment.
- **Every relocation**, by offset, type, normalised target and addend. A local symbol is
  folded into its section and offset only for relocation types linear in the symbol's address,
  not for GOT slots. The summary also counts the sections whose entries come in the same
  order.
- **The x86 feature property**, and the type, flags and alignment of the note section that
  carries it.
- **The line rows and the compilation unit's attributes**, with the address ranges. Each row
  (with its `is_stmt` flag), and each sequence's end, is compared at its linked address. With one `R_X86_64_64`
  replacing the `DW_LNE_set_address` operand in effect, that is its type and target plus the
  advance since. With any other relocations there, it is all of them, the operand's bytes and
  the advance. With none, it is the bare address. Equivalent encodings therefore compare
  equal, and a row no relocation reaches, or one reached differently, does not. The other
  relocations of `.debug_line` (DWARF 5 directory and file-name strings) are compared by
  site: the table entry and field they relocate. The relocations of `.debug_aranges`,
  `.debug_ranges`, the unit header's abbreviation-table offset and the unit's address
  attributes are compared too, every relocation at each site in order (the abbreviation-table
offset is found in 32- and 64-bit DWARF units), and the summary counts
  the objects whose `.debug_line` and `.debug_aranges` are byte-identical.

`tests/elf/selftest.py` (CI) checks the comparator itself. It patches or reassembles objects
so that they link differently while agreeing on everything an earlier comparator looked at: a
relocation section's `sh_info`, a GOT relocation's target, a `.debug_aranges` relocation's
section, the CET note's `SHF_ALLOC`, the CIE's FDE pointer encoding, the section order, and
the value of a section symbol a GOT relocation names, a line row moved before its
`DW_LNE_set_address`, and a line table whose relocations are all `R_X86_64_NONE`. The list
continues with a second relocation on a line address operand, the upper word of an operand
that an `R_X86_64_32` leaves alone, a DWARF 5 file name relocation moved to another entry, a
payload byte of a section whose name has a space, a payload byte of a section `"foo "` or
`" foo"` or the UTF-8 `café` (which `readelf -SW` shows truncated) beside one named `foo`
(names are read exactly, by index from the section header string table), a `@nobits`
section `"foo "` renamed `foo`, a relocation against `g1` or `g2` in a section named
`data'quote` (whose relocation section `readelf -rW` quotes ambiguously: relocation sections are
found by their file offset, kept by section index, applied through `sh_info`, and each must have
as many entries as its header says), a changed call in the second of two COMDAT groups' `.text.foo`
(two relocation sections `.rela.text.foo`; the object also compares equal to its copy), `ext1`
and `ext2` swapped between the two groups (the relocations of grouped sections are also compared
per group signature, since the linker keeps or discards each group on its own), the unit header's abbreviation-table relocation dropped (in 32-bit
DWARF 3, and in 64-bit DWARF 4 and 5 objects from `gcc -gdwarf64`) or preceded by an
overflowing `R_X86_64_32` at the same offset, `.symtab`'s `sh_info` set to 0, and
`default_is_stmt` flipped. Each pair must be told apart. It also requires one line table written in two DWARF versions, with its
operands at different offsets, to compare equal, a DWARF 5 line table, with
`.debug_line_str` relocations all located at header fields, to compare equal to its copy, and
`--pairs` to fail on a missing directory beside a valid pair (which passes alone) and,
separately, on a directory without test programs.

`tests/elf/dispsweep.sh` (CI and nightly) checks the length rules against `as`. It writes every
memory operand form (loads, stores, `lea` into 16-, 32- and 64-bit registers, an immediate after
the operand, and accumulator moves) at 64- and 32-bit address sizes, with every kind of base
(none, with and without an index, `%rsp`, `%rbp`, `%r12`, `%r13`, `%rip`), constant
displacements at the `disp8`, `disp32` and narrowing boundaries written signed and unsigned,
and symbolic ones, as one-instruction programs that pass `check` (`tests/DispSweep.lean`). The
accepted ones, in one program, must be byte-identical to `as`'s object. For each refused one,
`as` must reject it, or the encoder must be unable to encode it, or `as` must encode it with
another length, so the writer refuses only what it must. So that it cannot pass after losing
its cases, it fails unless representative cases at both address sizes pass `check` and get
the expected answer from the writer, and unless, at each address size and for each form, at
least 150 cases pass `check` and the writer accepts at least 80. 64-bit mode has no 16-bit
address size, so the sweep has none.

`tests/elf/asfill.sh` (CI) checks the assembler's fill (`align k .assembler`) against `as`.
`tests/AsFillSweep.lean` writes one program with a code section per case: every padding at
every alignment `2^1` to `2^9` and a sample (around the 87/88 and 129/130 thresholds, and
`2^k - 1`) at `2^10` to `2^16`, each after an instruction and after data; the items that must
not change which came last (a label, `.loc`, CFI, `.p2align 0` of either fill, empty data, an
explicit-fill alignment) between data or an instruction and the alignment; a section left and
entered again after the other kind in another section; and alignments in `.data` and `.bss`.
With `as` 2.46 or later every section must be byte-identical to `as`'s and the objects equal
(`compare.py`); with an older `as`, which chooses other no-ops, only the section sizes are
compared. It fails if the program has fewer than 2000 code sections.

Each generator writes every test program as `BASE.s` and a direct `BASE.lxa.o`
(`tests/ElfOut.lean`). The harnesses source `tests/elf/lib.sh`. Under `LXA_EMIT=obj` they
link and run the direct objects instead of `as`'s, then compare every pair; with `-L`
programs they use the direct object written with `keepLocals`. The direct objects also run
through the unwinding checks in the frames, dynamic-stack and hardening harnesses.

- `tests/elf/run.sh quick` runs every linking harness this way in CI (the atomics and TLS
  harnesses included), and `long` runs them in the nightly job.
- The data oracle checks both objects against its model and compares them in every run, in
  quick mode and in large mode at night.
- `tests/json/run.py` writes `--emit=obj` for every fixture and generated program. It checks
  that the output is deterministic, compares it, and runs the `lines`, `ibt` and `shstk`
  checks and the `run` links on both objects.
- `tests/ElfTests.lean` (`lake build`) pins exact bytes: a multi-CIE `.eh_frame` and the
  line-program steps, as `as` writes them.
- `tests/elf/toy.sh` runs the core's writer for another machine: `tests/ToyArch.lean` lays
  out an AArch64 function by hand (`EM_AARCH64`, its relocation types, code alignment 4, return
  address `x30`), and `readelf` must read the object without a warning, with those relocations
  and that call frame information.

**Results** (`as` 2.41): on every program of every harness (quick and large data oracle, all
linking harnesses, the JSON fixtures), every compared section and every `.eh_frame` is
byte-identical. Relocation lists are identical in order. `.debug_line` and `.debug_aranges`
are byte-identical, and the section order is the same. Linked and run, the direct objects
behave as `as`'s do.

**Known differences** (all inside the normalisation):

- `.symtab` lists the same symbols, but the local symbols may come in a different order.
- `.debug_info`, `.debug_abbrev` and `.debug_str` differ:
  - `as` 2.41 adds a `DW_TAG_subprogram` per function symbol;
  - the producer string is `lean-verified-asm`;
  - `DW_AT_comp_dir` is present only when given (the CLI gives its working directory).
- `as` may add `x86 ISA used` / `x86 feature used` properties (a binutils configuration
  option); the writer adds only the CET feature property.
- The ELF header's and section headers' file offsets differ wherever those sections differ.
- Branch sizes can differ in rare layouts. Random programs of 25 to 250 items were packed with
  relaxable branches (all to `label + 0`) and alignments. 12 of 4100 such programs differ
  from `as` 2.41 in one branch: in 10, `as` makes the branch near; in 2, the writer does. All
  of these are layouts where growth reaches a target only through several alignments over
  several rounds. Every displacement fits in either layout.

  A different layout is acceptable only because the program means the same under both. Every
  label names the same instruction, and the values that depend on encoding sizes are refused
  (see "Layout-sensitive references are refused" above). The one exception is relative
  jump-table entries, whose values may differ but which name the same case labels, since code
  addresses are never observed as numbers. Those include the
  4500 offset-grid programs (`jmp label - k` across an alignment) used to measure the
  estimate; the writer matched `as` on them whenever the target lay inside the section. No
  harness program has hit either case.

The encoding oracle is not part of this comparison. It compares the encoder's bytes and fixups
for single instructions, which the printer does not print as programs, with `as` directly.
Every program the harnesses build goes through the comparison.

**Proved:** the LEB128 round trips `Elf.ulebDecode_uleb` and `Elf.slebDecode_sleb`. The rest of
the writer is tested, not proved. PLAN.md asks for no writer proofs: ELF loading and CFI
correctness are covered by the link model's loader assumptions and by tests.

## Encoder

TODO (milestone 3): the instruction forms the encoder accepts (see `docs/ENCODING.md`
meanwhile).

## The peephole pass

`--peephole`, or from Lean (`X86Asm.Interface`):

```lean
def peephole (c : CheckedProgram) (cfg : Peephole.Config := {}) : CheckedProgram
def emit (t : Target) (p : X86Asm.Program) (peephole : Bool := false) (opts : PrintOptions := {}) :
    Except (Array Error) String

structure Peephole.Config where
  abiFlags : Bool := true        -- the System V ABI's rule for the status flags (below)
  abiCallees : Std.HashSet Label := {}  -- set per chunk by the pass: callees whose `call` ignores the flags
  abiRet : Bool := false         -- set per chunk by the pass: `ret` ignores the flags
  size : Bool := false           -- also the size rules (add/sub $±1 to inc/dec)
```

`peephole c` optimises the program chunk by chunk (`Peephole.optimiseProgram`, below) and runs
`check` again for the same target; it returns `c` unchanged when the whole program is refused
(`peepholeEscapes`, below) or when the optimised program does not pass `check` (a rewrite may
change a shape a checker looks for, e.g. the stack-protector check's). `peephole_target`: the
target is kept; `peephole_program`: the program is `c.program` or `optimiseProgram cfg
c.program c.target.codeModel` (the code model decides which names bind locally, below).

### Regions, chunks and refusals

**Programs with jump tables or address-taken code are left unchanged.** The pass either
optimises the whole program or returns it as it is (`Peephole.analyse`, `Analysis.refuseAll`);
refusing is always safe. The one reference to a code label the pass allows is a direct `jmp`,
`jcc` or `call` to it (the relative target `l - .`, or `l@PLT - .`, with no addend). Any other
reference to a code label anywhere in the program (`Peephole.Use`) refuses the whole program:
`lea l(%rip)`, `$l`, a memory operand (so a read of code bytes, `movzbl l(%rip)`), `l@GOTPCREL`,
every data word naming one (`.quad l`, a PC-relative word `.long l - .`, a jump-table entry
`.long l + 4k - .`, a difference of labels), an addend (`jmp l+1`), other arithmetic, `.`
outside a branch, a literal `%rip` displacement and a branch to a numeric offset. This holds for
every code label, so for an alias of any kind (a label just before another's bytes, across
`.align` padding, at the end of a section fragment) as well. **Opaque bytes** in code (`.byte`/
`.ascii` data, a data word or `.zero`) refuse the whole program too: they may encode a branch
anywhere. The unnamed code addresses `unnamedCodeAddresses` reports refuse it as well
(`peepholeEscapes`). So a program with a jump table, with a function whose address is taken,
or with data in code is not optimised at all.

The pass also refuses the program where a computed address may be in code and that is cheap to
tell: an absolute memory operand with no label, unless it is `%fs:`/`%gs:`-relative with a
number or `@tpoff` symbols as its displacement (`Peephole.tlsOffset`: a heuristic resting on the
contract that the segment base is a nonzero thread pointer outside the image, not a guarantee;
with a zero `%gs` base `%gs:0x401000` would address the image, and a program reading code so
breaks precondition 1; a plain label, `%gs:.Lanchor-256`, is bounds-checked, and any other
symbol, `%gs:x@dtpoff` say, a module offset rather than a thread-pointer offset, refuses the
program, as it would without the segment) (`movzbl 0x401000,
%eax`, which in a non-PIE image may read `f` itself), and an address with an offset from a data label, or from `.` in a data
word, that may leave the label's section fragment (`.quad .Lslot-256`, `$arr+k`, `arr+k(%rip)`).
For the latter the analysis bounds each data label's offset in its fragment, and the fragment's
size, counting each `.align` as anywhere from no padding to the most (`Peephole.placed`); the
address must be inside the fragment for every padding. A distance (a difference of labels, a
PC-relative word `.quad .Ldata - .`) must have both ends in one data section: a distance from
`.rodata` to `.data`, say, may change with the code's size (with GNU ld's `-z noseparate-code`
`.rodata` follows the code, `.data` need not move), so it refuses the program, as does a distance
with an end in code or outside the program. An address expression of any other shape (two labels
added, a label negated) refuses the program too.

**Preconditions.** The correctness claim assumes, and the pass does not check, that

1. **the program never reads its own code bytes, and never observes any address as a number,
   except the difference of two addresses in the same data section** (as C allows only for
   pointers into one object). Code addresses (return addresses read from the stack included),
   distances between sections and absolute address values are all excluded, whether they are
   written symbolically or computed at run time; a code address may only be passed back, as an
   opaque value, to a branch or call;
2. **every `ret` returns to the instruction after the `call` that pushed its return address**
   (the shadow-stack discipline);
3. **every code address that comes from outside the program is the address of a label of the
   program** (a symbol or label; the pass deletes and rewrites only instructions, so every label
   stays, at the start of the corresponding code). A linker-defined `entry = g+3`, say, names the
   middle of `g`'s code, which a deletion may move to another instruction; and
4. **any alignment the program relies on for data is declared**: with `.align` in its section
   before the data (which `check` checks for a symbol's declared alignment, `Definition.atLabel`'s
   `log2Align`), and so by the section's alignment, which GNU `as` sets to its largest `.align`. An
   aligned access (`movaps .Lvec(%rip), %xmm0`) to data with no such `.align` may be aligned only
   by the accident of the code's size (with GNU ld's `-z noseparate-code`, `.rodata` follows the
   code), and fault once the code shrinks; and
5. **other linked objects enter this program's code only through ABI edges**: a `call` (or an
   ABI tail call) of one of its global or weak functions, and a return to the instruction after
   one of its `call`s. They do not fall through into its first section (an object whose last
   function falls off its end, placed just before this one's `.text`), and do not jump into its
   functions from code whose caller may read the status flags afterwards. The analysis sees
   only this program's sections (`Region.clean`, the fall-through between its own code
   sections), so this is assumed. It matters only under `Config.abiFlags`: `simulation` and
   `refines` take `Config.abiRet` as given and leave the status flags out at such a `ret`
   (`exitLive`); that those flags are dead there is the ABI argument (below), not part of either
   theorem, and it rests on this precondition; and
6. **every call the analysis classifies as an ABI call follows the ABI's flag convention**: a
   function `Analysis.abiCallee` accepts (a global or weak function, or a name defined
   elsewhere, below) does not read the status flags on entry, and the flags it returns are not
   observed by its callers outside this program, even when forwarded (a caller that returns
   them, unchanged, to its own caller that reads them; psABI: they are not preserved across
   calls). This includes helpers in this program: a global function of the program that reads
   a flag its caller set, outside the ABI, may see a different one after the pass. The pass
   does not check the entry side (it could only do so for code it sees, and only by a liveness
   analysis at the entry that the theorems do not cover). The return side it checks for the
   calls in this program (`Peephole.refineAbiRet`, below), so the assumption is only about
   callers elsewhere. Like `Config.abiRet`, `simulation` and `refines` take
   `Config.abiCallees` as given and leave the status flags out at such a `call`.

None of these can be decided statically in general: a function may read the bytes at its saved return
address (`call .Lpeek`, `.Lpeek: movq (%rsp), %rax; movzbl (%rax), %eax`), or at an address
computed at run time from numbers; a helper that loads `(%rsp)` may be called twice and the two
return addresses subtracted (their distance changes when code between the calls is deleted);
two `lea`s of addresses in `.rodata` and `.data` may be subtracted (with GNU ld's
`-z noseparate-code` `.rodata` follows the code and moves when it shrinks, while a page-aligned
`.data` may not); and a return address may be overwritten before a `ret`. The refusals above,
and the `ret` check below, are a **best effort**: they catch the symbolic cases that are cheap
to detect, and a program they accept may still break a precondition. The proof's model has the same split:
Kraken's machine state keeps the data memory `dmem` apart from the program. Instructions are
fetched from the program by address (`directivesAtAddress`), loads and stores read and write
`dmem`, a load from an address `dmem` does not hold is a fault (`nonmem_load`, which
`Effects.All` excludes), and nothing ties `dmem` at a code address to the code's encoding.
`simulation` relates the two runs' memories by `AgreeD`, which lets them differ (so the stacks may
hold different return addresses), windows do not touch memory, and every instruction that reads
memory is a stop where the segment ends; so it says nothing about the bytes at code addresses or
about addresses read as numbers, and a program that reads them is outside what it proves.

**What is proved, and what is argued.** `simulation` is stated for any layouts of a chunk and of
its output, with labels symbolic: the direct jumps and conditional branches within the chunk
that `classify` recognises (`jmp l`, `jcc l` to a label of the chunk) go to that label's address
in each run's own layout. Every other branch and every `call` (a direct jump to another chunk,
a `call` even of a label in the same chunk, an indirect branch, `ret`) is a stop: `simulation`
relates the states just before it and says nothing about where it goes. The two runs' states
are related by `AgreeD`, which requires **equal registers** (memory may differ), so the theorem
cannot relate states in which a register holds different pointer values in the two runs (a code
pointer `&g` in `%rdi` whose target moved, say; if alignment padding absorbs the deletion before
`g`, the values may still be equal, and then it does). The end-to-end claim across stops, and for
code pointers whose values differ, rests on preconditions 1 to 3: such a pointer is only used as
a branch or call target, and names a label, which in each layout starts the corresponding code.
That step is argued informally here, not proved.

The pass still cuts every code section entry into **regions** at the labels that define
symbols (`Peephole.sectionRegions`: a function, from its symbol's label to the next symbol's, or
the code before the entry's first symbol), but only for the status flags at returns (below).

In a program the pass optimises, every **chunk** is optimised on its own: a maximal run of Kraken
directives, `.loc`, `.cfi` and comment items, separated by `.align` items and the ends of regions. Each
chunk is a Kraken program of its own (`Peephole.chunkProgram`); a jump to a label outside it is
a stop (below), and its end is an exit where everything is observed. In a chunk every directive
has a kind (`Peephole.classify`): a label; a **recognised instruction** (`RInstr`: `mov`,
`add`, `sub`, `and`, `or`, `xor`, `cmp`, `test` between registers or with an immediate, `inc`,
`dec`, `lea` with a base register and 64-bit addressing, `shl $k`, `nop`, `endbr64`, at any
operand width, all with 64-bit address size and without `lock`); a `jcc` or direct `jmp` to a
label of the chunk; or a **stop**: everything else (`call`, `ret`, indirect jumps, jumps out of
the chunk, every memory access, every instruction that reads `%rip`, a label or `.`, and every
instruction the pass does not model, such as the ADX and BMI2 forms (`adcx` and `adox` read
CF and OF) and the vector ones (SSE, FMA3), and data). A recognised instruction is checked against
the instruction it stands for (`recognise_sound`).

**The status flags at calls and returns** (`Config.abiFlags`, the default and `--peephole`).
psABI 3.2.1 gives the status flags no role across calls and returns ("Other user flags have no
specified role in the standard calling sequence and are not preserved across calls"), but only
for calls that follow the ABI. The pass therefore treats the flags as dead only

* at a `call` of a global function (a global or weak symbol of type `function`) or of a symbol
  defined elsewhere (`Analysis.abiCallee`), directly or through its GOT slot. Whether a call is
  an ABI call depends on its target, not on its form: a `call *f@GOTPCREL(%rip)` is treated as
  a call of `f` (`callTarget?`), so the flags are dead at it only when `Analysis.abiCallee`
  holds for `f`. The emitter (`CodeModel.call`) chooses the GOT form for preemptible or nullable
  names only, but checked input may also write it for a local definition
  (`CodeModel.refError?` allows explicit GOT references to local definitions): a GOT call of a
  local helper keeps the flags live, as a direct one does; and
* at a `ret` of a region that is a global function only its entry is called by and that nothing
  else enters: no label in it is the target of a `call` other than its entry or of a jump from
  outside it, and nothing before it in its section can fall into it (the code before it ends with
  a `jmp`, `ret`, `ud2` or `hlt`, followed by nothing but labels nothing refers to and that are
  not global or weak symbols, alignment, `.loc`, `.cfi` and comments: `Region.clean`; an exported label
  just before it, of any type, is an entry another object may call; at the start of a section,
  nothing at all may fall into it if any code section of the program can fall through its end,
  since the linker may place one code section right after another, `.text.g` after `.text`),
  provided the program has no indirect `jmp` or `call` anywhere: an indirect branch may enter
  any region (a local helper ending in `jmp *%rdi`, with `%rdi` holding `g` from another
  object, enters `g` from a caller that called the helper, not `g`, and may read the flags after
  it), so with one every `ret` keeps the flags. A `jmp` through a name's GOT slot
  (`jmp *h@GOTPCREL(%rip)`) counts as indirect, whatever `h` is: the linker may bind a
  preemptible or undefined `h` to any function of the program (an alias `h = g`), and the
  analysis does not tell those apart from a GOT reference to a local definition. So does a
  direct jump to a name that does not bind locally (`Analysis.bindsLocally`): one that is not a
  code label of the program (`jmp h@PLT`, `jmp h`, with `h` undefined here), or whose definition
  here may be replaced or preempted, a weak symbol under every code model and a preemptible one
  (default visibility, under `pic`, `Symbol.preemptible`). The linker or loader may bind it to
  one of the program's functions the same way (a strong `h = g` elsewhere replacing a weak `h`),
  or to code elsewhere that does not return through this program's flags convention. A name binds
  locally if it is a code label of the program and either has no symbol (a `.L` label), is
  local, or is a global of hidden, internal or protected visibility or of default visibility
  outside `pic`; weak never does. It is the one test for whether a branch's target is known: a
  jump or call whose name does not bind locally is unresolved. A region with a plain
  `jmp`/`jcc` to such a name is also left as it is, so the planner, which resolves branches to
  labels of its chunk, never treats it as a branch to the local copy. A `call` of a name that
  does not bind locally counts as indirect too unless it is an ABI call (`Analysis.abiCallee`):
  a call of a weak `.notype` `h` defined here may be bound to `g`, and its caller may read the
  flags after the return (`call h; setb %al`). A `call` through a GOT slot, or of an undefined
  name or of a replaceable function, that `abiCallee` accepts does not count: it is an ABI call
  of whatever the name binds to, which returns to the caller after the call. A `ret` that may
  return to a pushed value (`Peephole.pushedRet`: reading a code section's items in order, a
  `ret` reached with more `push`es than `pop`s since the last `ret`, `jmp` or `leave`, as in
  `pushq %rdi; ret`) does count as indirect: when the analysis detects one, every `ret` keeps
  the flags. This is a defensive check, not an exception to the second precondition, which
  already excludes such returns; other ways of forging a return address (a store to the return
  slot) are not detected and rest on that precondition alone.

**Calls in the program** (`Peephole.refineAbiRet`): a region keeps `abiRet` only if, at every
`call` of its entry in the program (direct or through the GOT), the status flags are dead at the
return point, by the planner's own liveness (`liveness`) for the calling chunk under the current
`abiRet`. A `call g; ret` in a private helper, whose `ret` keeps the flags, forwards `g`'s flags,
so `g` loses `abiRet`; and since a region that loses `abiRet` makes the flags live after the
calls it makes, the analysis iterates to a fixed point (`.Lh: call g2; ret` with `g2: call g;
ret` clears `g2` and then `g`). A `call` with live flags after it whose name does not bind
locally may reach any region (an undefined `h` bound to `g`, `h = g`), so it clears `abiRet`
everywhere (and ends the round: nothing is left to clear).

**ABI calls whose flags are live after them** (the planner's `livenessPass`): an ABI callee may
return the flags it was called with (`h: ret`), so in `call g; call h; setb %al` the flags
`setb` reads may be `g`'s. So at every `call`, the liveness transfer makes the flags live after
it live before it as well (`stopLive ∪` the flags live after it): for an ABI callee, whose
`stopLive` is no flags, only those that something after the call observes. `Plan.ok` checks only
that a stop's live flags include `stopLive`, so it accepts this larger liveness, and the
theorems are unchanged. It is one transfer function in the backward fixed point, so a chain of
`n` such calls costs one liveness computation, not one per call (an earlier version dropped
forwarding callees one round at a time, cubic: 120 s for 800 calls in a chunk, against 50 ms
now). The narrower condition, that the callee does not bind locally or its region has no
`abiRet`, comes to the same thing: a locally bound callee with flags live after one of its
`call`s loses `abiRet` in `refineAbiRet`. Refinement and optimisation use the same liveness and
configuration (`Peephole.chunkConfig`); `Config.abiCallees` is a hash set.

**Monotone liveness.** The planner's liveness (`liveness`) is the least fixed point from no
live flags, with an all-live fallback when the fixed point is not reached within its passes.
That fallback would make the liveness non-monotone in `abiRet`, which costs precision: a chunk
that runs out of passes under one `abiRet` and converges under a smaller one may make a `call`
live, and so clear a region, that is dead at the fixed point. The pass makes the fallback
unreachable rather than documenting the loss: `Peephole.liveRounds n = 6 n + 2` passes always
reach the fixed point on `n` directives (each pass before it makes one of the six flags live
at one more directive), so the liveness is monotone, and `refineAbiRet`, started from the
analysis's `abiRet` and clearing bits only, reaches the greatest fixed point below it.

`entered` tracks the possible local targets: a region is entered if some `call` or `jump` names
one of its labels (looked up in the region map, `regionOf`, whether or not the name binds
locally, so a replaceable definition's region counts as a possible target too), except a jump
from within the region itself and a `call` of the region's entry label, which is the ABI call
the region's `ret` returns to (an entry label of a region that can have `abiRet` is a global or
weak function, which `abiCallee` accepts). For unresolved jumps this changes nothing, since they
make the program indirect anyway.

**The rule** these conditions instantiate: a region's `ret` may ignore the flags only if every
edge that can reach the region from outside the program's locally bound control flow is an ABI
call, made by a caller that does not observe the flags after the return, even when forwarded;
for the targets the pass knows, also a call of the region's entry. The entry label is a
condition on known targets, not a guarantee about every linked call. The pass checks it only
for edges it can resolve: a `call` whose name is a label of the program (`regionOf`) and is
not the region's entry marks the region `entered`. An unresolved ABI call (a name that does not
bind locally) may be bound, under another name, to an interior label of a region. The pass does
not see that edge. It assumes that such a call, being an ABI call, does not observe the returned
flags: from this program, `refineAbiRet` checks that (it clears `abiRet` everywhere if the
flags are live after one); from elsewhere, it is precondition 6. Each edge kind against the
rule:

| edge into a region | handled by |
|---|---|
| a `call` of its entry label, binding locally | an ABI call (the entry is a global or weak function); flags dead after it (`refineAbiRet`) |
| a `call` of another of its labels | `entered` |
| a `call` of a name that does not bind locally, an `abiCallee` | an ABI call of whatever it binds to, entry or interior label (assumed); flags dead after it, or `abiRet` cleared everywhere (`refineAbiRet`) |
| a `call` of a name that does not bind locally, not an `abiCallee` | `indirect` |
| a `call` through a GOT slot | as a direct `call` of its name (`callTarget?`) |
| an indirect `call`, `call *%rax` | `indirect` |
| a `jmp`/`jcc` from another region to a name that binds locally | `entered` |
| a `jmp` to a name that does not bind locally, direct or through the GOT | `indirect` |
| an indirect `jmp` | `indirect` |
| a `ret` to a pushed value | excluded (precondition 2); also detected, defensively, as `indirect` (`pushedRet`) |
| a `ret` to a forged return address | excluded (precondition 2) |
| falling into it in its section, or from another code section | `Region.clean` |
| another object's code | ABI edges only (precondition 5) |
| an ABI call whose callee reads the flags on entry, or whose caller elsewhere observes the returned flags | excluded (precondition 6) |

Every other `call` (of a local label or a local function) and every other `ret` (of a local
helper, or of code reached by a `call` of a local label) keeps every flag live. For each chunk the
pass turns this into `Config.abiCallees` and `Config.abiRet` (`Peephole.chunkConfig`); at the
level of a Kraken program they are what `stopLive` reads, and both are empty by default.

### What it rewrites

The rules rewrite **windows** of one or two recognised instructions or jumps, never a label, a
stop, or a `.loc`/`.cfi` between them (a comment between them does not stop the window; it is
put before the replacement). `out` is the set of flags live after the window, `next`
the directive after it:

| rule | window | becomes | side condition |
|------|--------|---------|----------------|
| `movZero` | `mov $0, %r` (32 or 64 bits) | `xorl %r32, %r32` | every flag dead |
| `cmpZero` | `cmp $0, %r` | `test %r, %r` | AF dead |
| `incDec` (`size` only) | `add $1`/`sub $1` | `inc`/`dec` | CF dead |
| `incDec` (`size` only) | `add $-1`/`sub $-1` | `dec`/`inc` | CF and AF dead |
| `leaAdd` | `mov %a, %d; add %b, %d` (64 bits, `d ≠ b`) | `lea (%a,%b), %d` (`(%b,%a)` if `b` is `%rsp`) | every flag dead |
| `leaImm` | `mov %a, %d; add $k, %d` (64 bits, `k` a 32-bit displacement) | `lea k(%a), %d` | every flag dead |
| `leaScaled` | `shl $k, %d; add %b, %d` (64 bits, `k ∈ 1..3`, `d ≠ b`, `d ≠ %rsp`) | `lea (%b,%d,2^k), %d` | every flag dead |
| `leaAdd32`, `leaImm32`, `leaScaled32` | the same three with `movl`, `addl`, `shll` | `leal` with the 64-bit registers as base and index | every flag dead |
| `movSelf` | `movq %r, %r` | nothing | none |
| `movZext` | a 32-bit write of `%r32`, then `movl %r32, %r32` | the write | none |
| `jmpNext` | `jmp l`, `next` is `l:` | nothing | none |
| `jccJmp` | `jcc l₁; jmp l₂`, `next` is `l₁:` | `j¬cc l₂` | none |

`add $-1`/`sub $-1` need AF dead as well as CF: `dec` sets AF on a borrow out of bit 4, `add $-1`
on a carry out of bit 3 (SDM Vol. 1, 3.4.3.1); on `0x10` `dec` sets AF and `add $-1` clears it.
(`PLAN.md` asks for CF dead only; the condition here is the exact one.) `cmp $0` clears AF and
`test` leaves it undefined, hence `cmpZero`'s condition. `lea` writes no flag, and the `add` (and
`shl`) it replaces write all six. `movl %r32, %r32` is not a no-op (it clears the upper half), so
it is deleted only after a 32-bit write of the same register, which has cleared it already.
The 32-bit `lea` forms compute the 64-bit address and keep its low 32 bits, which are the
32-bit sum (`setWidth32_add`, `setWidth32_shl`), and write the register as every 32-bit write
does (zero-extended).

**Flag liveness** is tracked for every flag separately, AF and PF included. The planner
(`Peephole.plan`, not trusted) computes it by a backward fixed point and chooses the windows
greedily; the checker `Plan.ok` then verifies, at every directive, the liveness constraint of
its kind (`KindLive`: a recognised instruction's live-in includes its live-out minus what it
writes; a `jcc`'s includes the flags its condition reads, the fall-through's and the target's;
a stop's includes the flags observed there), that every jump target's label is where the plan
says, that every window is the rule's output, and that no label is defined twice (the plan's
label indices name one definition each). Only a plan that passes is used
(`Peephole.optimise`); `Plan.ok_valid` turns the checker's verdict into the propositions the
proof uses.

### The observation relation

The theorems are about **runs to the next stop**: `Eventually (cstep S e) post init` is
Kraken's `Eventually (step1 e) post init`, except that each step must execute a directive of
positive size that is not a stop (`S`). Such a run executes no `call`, `ret`, memory access or
other stop; it ends at an **exit**: a stop of positive size, or the end of the chunk.

The **observation** at an exit compares states on everything (registers, vector registers,
DF, the segment bases, the status flags, and, in `refines`, memory), except the flags `stopLive`
leaves out: none, except all six status flags at a `call` of one of `Config.abiCallees` and at a
`ret` under `Config.abiRet` (above; DF, which must be clear there, is always compared).

The two theorems say different things about **memory**. `refines` starts both programs in the
same state, so its conclusion includes memory: at the exit the output's state agrees with one
the original reaches on memory too. `simulation` starts from states related by `AgreeD`, which
lets the memories differ, and concludes `AgreeD` again at exits: it does not prove that the two
memories agree, only that each run leaves its own memory unchanged on the way (`s'.dmem =
s.dmem` and `st.data.dmem = m` in `SimPost`), since a run to the next stop makes no memory
access. Dead flags
elsewhere, and dead registers, are not ignored at exits: inside the chunk a rewrite may change
flags that are dead, but at an exit the state is the one the original reaches, up to `stopLive`.

**Code addresses are abstract**: the original and the output have any layouts (Kraken's
`WellFormedLayout`: any positive instruction sizes), and the theorems relate them only at
corresponding blocks (`Peephole.oStart`/`nStart`: the plan's blocks are the kept directives and
the rewritten windows), in particular at every label.

**The simulation** (`Peephole.simulation`, `X86Asm/Peephole/Simulation.lean`) is the main
statement. It needs no assumption that the original's runs terminate, and it allows the two
runs' memories to differ:

```lean
theorem Peephole.simulation (hok : pl.ok cfg p = true) [WellFormedLayout p]
    [WellFormedLayout pl.output] {j : Nat} (hj : j ≤ pl.blocks.length) (s u : MachineData)
    (h : AgreeD (pl.L p.length (oStart pl.blocks j)) s u) :
    Eventually (cstep (isStop pl.output) pl.output.toExecutable)
      (SimPost cfg p pl j s u.dmem) ⟨u, pl.output.toExecutable.addrOf (nStart pl.blocks j)⟩

-- AgreeD L s t: s and t are equal except for memory and the status flags outside L.
-- SimPost cfg p pl j s m st: ∃ j' s' n, j' ≤ pl.blocks.length ∧
--   Reach (isStop p) p.toExecutable n ⟨s, addrOf (oStart j)⟩ ⟨s', addrOf (oStart j')⟩ ∧
--   st.pc = addrOf' (nStart j') ∧ s'.dmem = s.dmem ∧ st.data.dmem = m ∧
--   ((IsExit p pl.blocks j' ∧ AgreeD (exitLive cfg pl.blocks j') s' st.data) ∨
--    (0 < n ∧ AgreeD (pl.L p.length (oStart j')) s' st.data))
```

In words: put the original at the start of a block `j` in state `s` and the output at its block
`j` in a state `u` that agrees with `s` on every register and on the flags live there, with any
memory. Then every run of the output reaches (in finitely many steps: `Eventually`) the start of
a block `j'` where the original has a run (`Reach`: `n` Kraken steps, each to a state that has
every property all the successors of its step have) from block `j` to block `j'`, neither run has
changed its memory (and no step of the original's run faults: `PStep` requires a step all of
whose branches have successors), and either `j'` is an exit and the states agree there on everything observed
there (memory apart: each run has its own), or the original's run took at least one step and the
states are related again. Iterating it, every run of the output from related states is matched,
segment by segment, by a run of the original: one that reaches the same exit in a state that
agrees on what is observed there, or (if the output's run never reaches an exit) one that never
does either, since every segment takes the original at least one step. In particular the two
programs may be entered with different return addresses on the stack (each layout's own), as
they are when the code before them has moved.

`Peephole.refines` is the earlier, Eventually-to-Eventually form (from the same state, and only
for runs of the original that all reach an exit):

```lean
theorem Peephole.refines {cfg : Config} {p : Program} {pl : Plan} (hok : pl.ok cfg p = true)
    [WellFormedLayout p] [WellFormedLayout pl.output] (Q : Nat → MachineData → Prop)
    {j₀ : Nat} (hj₀ : j₀ ≤ pl.blocks.length) (s : MachineData)
    (h : Eventually (cstep (isStop p) p.toExecutable) (PostOld p pl.blocks Q)
      ⟨s, p.toExecutable.addrOf (oStart pl.blocks j₀)⟩) :
    Eventually (cstep (isStop pl.output) pl.output.toExecutable)
      (PostNew cfg p pl.output pl.blocks Q)
      ⟨s, pl.output.toExecutable.addrOf (nStart pl.blocks j₀)⟩
```

If every run of the original from block `j₀` in state `s` reaches an exit `j` in a state
satisfying `Q j`, then every run of the output from its block `j₀` in the same state reaches the
same exit `j` in a state that agrees with one satisfying `Q j` on everything observed there.
`refines_label` is the same from a label `l` of the program to `l` in the output;
`optimise_spec` says `Peephole.optimise` returns the program or the output of a plan the
checker accepted; `optimiseChunk_spec` says the same of a chunk's Kraken program. Every rule
is proved (`rewrite_sound`), and nothing is disabled; `simulation`, `refines` and
`rewrite_sound` depend on `propext`, `Classical.choice` and `Quot.sound` only.

What is **not** proved (PLAN's observation relation asks for more):

* **Executing the stops.** The statements are about the runs between stops; they relate the
  states at a stop, and the runs from the blocks after it, but not the step that executes the
  stop. Chaining the segments of a function across its `call`s, `ret`s and memory accesses into a
  whole-function statement would need, for every stop, that executing the same instruction at
  different addresses, from states that agree but for memory holding each layout's code
  addresses, gives states that agree in the same way; and, for `ret`, a memory relation that
  tracks which stack slots hold corresponding return addresses. Kraken has neither lemma (it has
  no statement that an instruction's semantics depends on its address only through `.`, labels
  and `%rip`; `docs/KRAKEN.md`, milestone 9), and proving it for every instruction is outside
  this milestone. So the composition of segments across stops is not proved.
* **Code addresses in registers.** The relation lets memory differ but requires the registers to
  be equal, so the theorem cannot relate states in which a register holds different values in
  the two runs, for instance a code pointer (passed in from another object, or loaded from
  memory) to code that the pass moved. The refusals above keep the program itself from forming
  code addresses, but they do not stop a caller from passing one in, and the theorem does not
  model the relocation of addresses in registers. The claim for such pointers (used only as a
  branch or call target, naming a label, each reaches the corresponding code) is argued
  informally, not proved (above).
* **The ABI's flags.** With `Config.abiFlags`, the status flags at the calls and returns above may
  differ: a callee that reads flags it did not set, or a caller that reads flags after such a
  call, is outside the ABI and may see a difference. A function contract that promises more than
  the ABI (the building blocks keep the status flags, for instance) is kept only with
  `abiFlags := false`.
* **The refusals** are a syntactic analysis, not a theorem: `simulation` is about one chunk's
  Kraken program, and the claim that no other code depends on the chunk's layout rests on the
  analysis above and on the six preconditions (no reads of code bytes and no addresses observed
  as numbers but same-section differences, every `ret` to its `call`, outside code addresses
  naming labels, declared data alignment, other objects entering only through ABI edges, ABI
  callees not reading the flags on entry;
  Kraken's data memory is apart from the program; above).

### Tests

`tests/PeepholeTests.lean` (`lake test`): every rule fires on a small function and is refused
when its condition fails (a live flag, `d = b`, a `.loc` in the window, an escaping address);
the refusals: the flags stay live at the `ret` of a local function, of a function another falls
into or jumps into, and at a `call` of a local label, and are dead at a `call` of an external
function and at the `ret` of a global one; each refusal is checked on a program that passes
`check` and has another function with a rewritable self-move, so the refusal is observable: a
jump table, `lea` of a code label, a data word or PC-relative word naming one, a read of code
bytes, two code labels' addresses compared, an addend on a code label, a PC-relative word not at
its table's offset, a `.long` difference of code labels within one function and opaque bytes
in code (a raw short jump) each leave the whole program unchanged, and without them the control
function's self-move is deleted. Codex's counterexamples, each refusing the program: a read
through an alias just before a function, an alias across zero-padding `.align`, an alias across
same-named `.text` fragments with another executable section between them, a `.long g - .` read
as a value (`movl .Ltab(%rip)`), and a two-byte read (`movzwl`) through a one-byte `nop` into the
next function; Codex's round 4: an absolute numeric load, a data word `.Lslot-256` pointing out
of `.rodata`, `. - 256` in data and `.Lslot-1(%rip)` refuse the program (and `.Lslot+8`,
`.Lslot+15(%rip)`, inside the fragment, do not), an indirect `jmp *%rdi` in a local helper or an
indirect `call` keeps the flags live at `g`'s `ret` (and a direct return does not), and a read of
the code bytes at a return address is, as documented, not detected (the precondition); Codex's
round 5: a `pushq %rdi; ret` trampoline keeps the flags live at `g`'s `ret` (and a balanced
`push`/`pop` does not), a distance from `.rodata` to `.data` refuses the program (and one within
`.rodata` does not), and return-address arithmetic is, as documented, not detected; Codex's
PR #20 review: a GOT `jmp` through an undefined name (`h = g` at link time) and a fall-through
from the end of `.text` into `.text.g` keep the flags live at `g`'s `ret` (and a section ending
in `ret` does not), as does a direct `jmp h@PLT` to an undefined name (and a `call h@PLT`
does not), a `%fs:40` load does not refuse the program and `%gs:.Lanchor-256` does;
Codex's PR #20 round 4: a direct jump to a weak `h` defined in the program, and to a
default-visibility `h` under `pic`, keep the flags live at `g`'s `ret` (and the global `h` in
an executable does not), a region with `jmp h` to a weak `h` is left as it is (and with a global
`h` its self-move is deleted), and `%gs:x@dtpoff` refuses the program;
Codex's PR #20 round 5: a `call` of a weak `.notype` `h` defined in the program (which the
linker may bind to `g`) keeps the flags live at `g`'s `ret` (and a weak function `h` does not);
Codex's PR #20 round 6: `g`'s flags forwarded to a caller that reads CF, through a private
helper (`.Lh: call g; ret`), through a global `g2` only such a helper calls (two rounds of
`refineAbiRet`), and through a helper's `call h@PLT` of an undefined name, keep the flags live
at `g`'s `ret` (and a caller that returns at once does not);
Codex's PR #20 round 7: `call g; call h; setb` with `h: ret` in the program, or `h` elsewhere,
keeps the flags live at `g`'s `ret` (and `call g; call h; ret` does not);
Codex's PR #20 round 8: with `h` elsewhere, a `movl $0, %ecx` before `call h@PLT; setb` is kept
(the flags propagate across the call), and a chunk with `call g; ret` beside a chain of 70
backward jumps to a flag read (past the old 64-pass limit) still lets `g`'s `ret` ignore the
flags;
Codex's round 6: two `lea`s of `.rodata` and `.data` addresses subtracted are, as documented, not
detected (outside precondition 1); Codex's round 7: a `movaps .Lvec(%rip)` from `.rodata` with no
`.align` is, as documented, not detected (outside precondition 4); and an exported label just before a function keeps the flags live at its `ret`. The positive controls
match a successful `check` before asserting that the rewrite occurred, the alias-across-`.align`
fixture uses an alignment that adds no padding, and the label difference within one function is
a word in `.rodata` whose distance spans a deletable instruction. The
**differential test** (PLAN, Testing item 5): 6000 random functions (forward jumps, labels, the
rules' patterns in 32 and 64 bits, other register instructions, stack loads and stores as
stops, a final `ret`), in four configurations (with and without `abiRet` and the size rules),
run under Kraken's semantics (`Executable.step`, at `Program.fakeLayout`, so the two programs
have different layouts) from random states, before and after the planner's plan: the stops
reached must be the same stop sites (the original's directive index, the output's mapped back
through the plan's blocks), in the same order, with states that agree on what is observed there,
and both runs must return; most functions must change. Every program harness also runs its
programs through the checked entry point `peephole`, as `--peephole` does (`LXA_PEEPHOLE=1`,
`peepholeChecked` and `peepholeItems` in `X86Asm.Interface`; `noabi` for the blocks harness,
which checks that the status flags survive a call of a global function, more than the ABI asks;
the data oracle's programs that do not pass the code-model check are left as they are, as
`--peephole` would not see them, and the link oracle's negative samples likewise; the frames
harness runs the whole program it prints, for a PIE, and its per-function hardening checks on
the items as emitted; its generated functions contain nothing the rules rewrite, so one
directed protected frame (dynamic, with an early return and `endbr64`) starts with a
`movq %rbx, %rbx` outside every hardening pattern, which the pass must delete while the
hardening checks still pass on what it emits; the atomics and TLS harnesses too, but not the atomics comparison with gcc, which checks
the generator's text rather than a program's behaviour; the TLS programs other than `gen_ld.s`
are unchanged (the general-dynamic padding prefixes are opaque bytes, and the static models
have nothing to rewrite), so `gen_ld.s`, the local-dynamic accessors each starting with a
self-move outside the TLS sequence, must lose every self-move, have its relocations and run,
dlopen'ed), as does
`tests/json/run.py` (every fixture and generated program again with `--peephole`, both as
source and with `--emit=obj`); CI step "Harnesses with --peephole". There the linking harnesses
run on the object path (`LXA_PEEPHOLE=1 tests/elf/run.sh quick`): every optimised program is
written as source and as a direct object (`ElfOut.writeProgram`), the direct objects are linked
and run, and `tests/elf/compare.py` compares each with `as`'s object for the optimised source,
so the pass's output passes the ELF comparator as well; the data oracle compares both objects of
each optimised program with its model. The jump harness checks each switch sample with its own target
(CET and its landing pads where it prints the CET note): `off` and `endbr` samples must pass and
go through `peephole`; `notrack` samples, whose tables reach labels without landing pads, must be
rejected (a negative test) and are printed unchanged. Since their tables refuse the programs,
the harness also checks one CET program with no table, an exported helper `jh_helper: endbr64;
movq %rbx, %rbx; movq %rdi, %rax; addq %rsi, %rax; ret`: it must pass `check`, and under
`LXA_PEEPHOLE` `peephole` must delete the self-move (it also folds the `mov; add` into a `lea`),
so a `peephole` that silently does nothing fails. The helper is printed, assembled (it must have
the IBT property and start with `endbr64`), linked under every code model with
`-fcf-protection=full` and run, called directly and through a pointer, on edge cases and 1000
pairs, `a` from a 64-bit LCG and `b` from splitmix64 (about half of the sums carry out of bit
63, and the run requires some to). Under `LXA_PEEPHOLE` the harness also requires the printed
helper to contain the folded `lea (%rdi,%rsi,1), %rax` and no `addq`, so the sums exercise the
fold, and under `LXA_PEEPHOLE=noabi` (where the `ret` observes the flags `addq` sets) to keep
`movq %rdi, %rax; addq %rsi, %rax` while still deleting the self-move. The encoding oracle has no programs
to optimise.
