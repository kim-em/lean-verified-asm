# The assembly program: a guide for backend authors

This document describes the types a compiler backend builds to target this library, and what
the library does with them, for every target architecture. It is meant to be read instead of
the Lean sources. It covers what all targets share: the program model (sections, items,
symbols, names, the printer and the structural checker), the code and link models, the JSON
format, the CLI and its exit codes, the frame and call descriptions both targets build on
(*Frames and calls in the core*), and the entry points both targets share (*Architecture
parity*). Each target's own part is a separate document:

| Target | Document | Lean library |
|---|---|---|
| x86-64 (`--target=x86_64`) | [`ASM-x86_64.md`](ASM-x86_64.md): instruction and data forms, code-model emitters and rules, the link model's x86-64 instance, frames, hardening, the building blocks, inline assembly, the instruction codec, the phase-safe API, direct ELF output and the peephole pass; with [`CALLS.md`](CALLS.md), [`FRAMES.md`](FRAMES.md) and [`ENCODING.md`](ENCODING.md) | `X86Asm` |
| AArch64 (`--target=aarch64`: integer instructions, assembly source) | [`ASM-aarch64.md`](ASM-aarch64.md): the accepted instruction forms and aliases, the refusals, branch relaxation, the code models' rules and emitters, the link model with its range and lowering theorems, the `pauth` feature, the phase-safe API, the encoder and decoder, the instruction codec, the CLI backend, the tests, frames, calls and varargs, the feasibility theorems, and what is not there yet; with the AAPCS64 sections of [`CALLS.md`](CALLS.md) | `AArch64Asm` |

The architecture-neutral core is the library `VerifiedAsm`; its modules are:

| Module | Contents |
|---|---|
| `VerifiedAsm.Program.Basic` | `Arch`, sections, items, symbols, programs, data constructors |
| `VerifiedAsm.Program.Names` | name validity, quoting, local labels |
| `VerifiedAsm.Program.Print` | `Program.print`: GNU `as` source |
| `VerifiedAsm.Program.Rules` | the rule tables of the structural specification (section flags, `@nobits` items, symbol types, names under modifiers) |
| `VerifiedAsm.Program.Check` | `Program.check`: structural errors |
| `VerifiedAsm.Program.WellFormed` | `Program.WellFormed`: the declarative specification of `Program.check`, and `Program.check_eq_nil_iff` |
| `VerifiedAsm.Program.CodeModel` | `CodeModel`, preemptibility and indirection of names, `SymInfo` (see *Code models*) |
| `VerifiedAsm.Program.LandingPads` | the landing-pad check, over an architecture's landing-pad instruction |
| `VerifiedAsm.Program.Cfi` | resolution of the relative CFI directives, namespace `VerifiedAsm.Cfi` (see *Items*, CFI) |
| `VerifiedAsm.Diagnostics` | the text of the structural errors (`Pos.describe`, `ErrorKind.describe`) |
| `VerifiedAsm.Json.Basic`, `Json.Program`, `Json.RoundTrip` | the JSON format over an architecture's instruction codec: `Program.encodeJson`, `Program.decodeJson` and their round trip (see *JSON*) |
| `VerifiedAsm.Elf.Bytes`, `Format`, `Dwarf`, `Object` | the ELF writer around an architecture's assembled sections (see *Object output*) |
| `VerifiedAsm.Encode` | machine-code fragments over an architecture's relocation kinds: `Fragment K`, `Fixup K`, `RelocInfo K`, `Fragment.resolve`, `Fragment.resolveWith`, `TargetClass`, `withLink`, `withGot` (see *Machine-code fragments*) |
| `VerifiedAsm.Layout`, `VerifiedAsm.Frame.Slots`, `VerifiedAsm.Frame.Config` | generic layout lemmas; frame slots and their placement; the shared frame description `FrameDesc` |
| `VerifiedAsm.Fragment`, `VerifiedAsm.Verified` | fragments, the `Machine` interface, verified fragments and their composition (see *Verified fragments*) |
| `VerifiedAsm.Guarded`, `VerifiedAsm.Linked` | guarded runs over a machine's calls (`GuardedMachine`) and linked fragments over its symbol resolvers (`ResolverMachine`, `ResolverFree`, `Linked`; see *Verified fragments*) |
| `VerifiedAsm.Call.Types` | C types with explicit layout, for the calling conventions, their x86-64 and AAPCS64 layouts (`LayoutRules`), and `Signature` |
| `VerifiedAsm.Cli`, `VerifiedAsm.Driver` | the CLI's option parser, the run loop and the exit codes, over a table of backends (see *The CLI*) |

The architecture-neutral modules are in the `VerifiedAsm` namespace (names in
`VerifiedAsm.Names`), the x86-64 ones in `X86Asm`, where `X86Asm.Program` abbreviates
`VerifiedAsm.Program x86_64` (and `Item`, `Section` likewise), and the AArch64 ones in
`AArch64Asm`, where `AArch64Asm.Program` abbreviates `VerifiedAsm.Program aarch64`.
Instructions, registers, operands and constant expressions are Kraken's (on x86-64 `Instr`,
`Operand`, `AddrExpr`, `ConstExpr`, …, in the root namespace; on AArch64 in
`Kraken.AArch64`); this library does not define its own instruction language. Examples below
are x86-64's.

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

The pipeline is: build a program for the target (on x86-64 an `X86Asm.Program`, in Lean, or
as JSON: see *JSON*), check it for the target's options (which runs every checker), then print
it and assemble the text with GNU `as`, or write the object directly (see *Object output*).
The `lean-verified-asm` CLI does the same from a JSON file (see *The CLI*); from Lean, each
target's phase-safe API (`X86Asm.check`, `print`, `emit`: [`ASM-x86_64.md`](ASM-x86_64.md), "The
phase-safe API"; `AArch64Asm.check`, `print`, `emit`: [`ASM-aarch64.md`](ASM-aarch64.md), "The
phase-safe API on AArch64") only prints programs that passed `check`. Direct object output is x86-64's
only, so far.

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
  featureAndNote : Option FeatureAndNote    -- the property note's type and printer (none: no note)
  cfiRaStateReg : Option Nat                -- the DWARF column of the return-address signing state
```

The printer and checker are generic over `Arch`: sections, symbols, raw data, zero fill,
alignment, line information and CFI are emitted and checked the same way for every
architecture, and the architecture supplies instruction and data-word rendering and checks
through these hooks. `x86_64` (module `X86Asm.Program.X86`) instantiates it with Kraken's
`Instr` and `ConstExpr`; see [`ASM-x86_64.md`](ASM-x86_64.md), "x86-64 instruction and data
forms". The encoder, CPU features, relocation kinds, the code models' access sequences and CFI
register numbering are the target's, outside `Arch`. `aarch64` (module
`AArch64Asm.Program.AArch64`, milestone 15) instantiates it with Kraken's `Kraken.AArch64.Instr`
and `ConstExpr`; see [`ASM-aarch64.md`](ASM-aarch64.md), "The `Arch` instance".
`tests/ToyArch.lean` instantiates it with string instructions to check that the core needs
nothing of x86-64.

`WordShape` is `constant v`, `abs sym a` (`sym + a`), `pcRel sym a` (`sym + a - .`), `diff a b`
(`a - b`, both in one section) or `modified m sym a` (`sym@m + a`).

`FormIssue` (what `instrIssues` returns) has the x86-64 instance's constructors
(`unanchoredBranch`, `misplacedModifier`, …; see [`ASM-x86_64.md`](ASM-x86_64.md), "x86-64
instruction and data forms"), the shared `wordShape`, and `arch (what : String)`, with which
another architecture reports its own issues without x86-named constructors. Likewise
`ErrorKind.arch (what : String)` (see *Checking*) is for an architecture's own checker rules;
the core's checker never gives it. `ErrorKind.describe`, the core's text of an error, prints
both as their constructor and string, like every other error (`form (FormIssue.arch "…")`,
`arch "…"`); the AArch64 checker prints them as the message alone
([`ASM-aarch64.md`](ASM-aarch64.md), "Forms the printer cannot render faithfully").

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
  | comm (sym : Kraken.Label)
```

| Item | Meaning | Printed as |
|---|---|---|
| `kraken (.instr i)` | an instruction | `Arch.printInstr` (x86-64: Kraken's AT&T printer), after a tab |
| `kraken (.label l)` | defines `l` at the current offset | `l:` (quoted if needed) |
| `kraken (.byteArray b)` | the bytes of `b`, exactly | `.ascii "…"` lines (64 bytes each) when at least half the bytes are printable ASCII, else `.byte 0x..` lines (16 each) |
| `kraken (.word n e)` | an `n`-byte data word with value `e` (1, 2, 4 or 8 bytes) | `Arch.printWord`: `.byte`/`.short`/`.long`/`.quad e` |
| `zero n` | `n` zero bytes | `.zero n` (nothing for `n = 0`) |
| `align k .explicit` | pad to a multiple of `2^k` | in code, `Arch.printCodeAlign k` (x86-64: `.p2align 1, 0x90`, `.p2alignw 2, 0x9066`, `.p2alignl k, 0x00401f0f`, as far as `k` needs: at most one `nop`, at most one `xchg %ax, %ax`, then 4-byte `nopl 0(%rax)`; never `as`'s own fill, which jumps over large paddings); `.p2align k` in `@nobits` sections; `.p2align k,0` elsewhere |
| `align k .assembler` | pad to a multiple of `2^k`, with the fill the assembler chooses | `.p2align k` in every section (`.p2align 0` included): in code GNU `as` pads with its own multi-byte no-ops, on x86-64 starting with a `jmp` over the rest for large paddings (see "Alignment with the assembler's fill" below); zeros elsewhere |
| `loc f l c` | the following instructions come from line `l`, column `c` of file `f` | `.loc f l c` |
| `cfi c` | a call-frame directive | `.cfi_*` |
| `comment t` | a free-form comment or annotation; no bytes, no meaning | a tab, `Arch.commentPrefix` (`#` on x86-64), a space and `t` (`\t#` for an empty `t`) |
| `comm l` | places the common symbol `l`'s `.comm` here; no bytes in this section | `.comm l, size, align` (with `declsAtUse`, `l`'s declarations just before it) |

**Alignment with the assembler's fill.** `AlignFill` says who chooses the padding's bytes;
the padding's size is the same either way (from the offset to the next multiple of `2^k`), so
the layout, its bounds and theorems, the checker (`alignTooLarge`, symbol alignment, mergeable
sections, branch spans), the landing-pad rule (only `align 0` is transparent) and the
peephole pass (alignment ends a chunk) treat both forms alike. Use `.assembler` to get the
padding a compiler driving `as` gets between functions. Which bytes the assembler writes is
the target's: for x86-64, and the object writer's reproduction of it, see
[`ASM-x86_64.md`](ASM-x86_64.md), "Items on x86-64". In data sections the padding is zeros,
and in `@nobits` sections nothing.

**String escaping.** Inside `.ascii` (and `.file`) strings, printable ASCII (0x20–0x7e) is
written as itself except `"` → `\"` and `\` → `\\`; every other byte is a three-digit octal
escape (`\000`–`\377`), so an escape followed by a digit is never ambiguous. Every byte value
round-trips (checked by the data oracle).

**CFI.** `CfiDirective` has `startproc`, `endproc`, `defCfa reg off`, `defCfaRegister reg`,
`defCfaOffset off`, `offset reg off`, `restore reg`, `rememberState`, `restoreState`,
`negateRaState` (AArch64's `.cfi_negate_ra_state`, `DW_CFA_AARCH64_negate_ra_state`, which
records whether the return address is signed, not with which key: key-B frames need a `zRB` CIE,
which is not supported, so the unwind tables describe key-A signing only), and the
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

**`.comm` items.** `comm l` prints the `.comm` directive of the common symbol `l` (a symbol of
the table defined by `common size align`) where the item is, instead of after the sections
with the others: a compiler emits each `.comm` where the variable is defined in the source,
and `as` creates the symbol (and, for a local one, allocates it) at that directive, so this is
how a program gets a compiler's symbol order for its common symbols. The directive does not
depend on the section it is in, and adds nothing to it: the item occupies no bytes
(`Item.zeroSize`, every size bound counts 0), the object writer adds nothing to the section,
and the structural checks let it appear anywhere, in `@nobits` and mergeable sections too, and
between an alignment and the label it aligns. Where a check reads adjacent items (the items
of a dynamic TLS sequence, the hardening checks' recent instructions, the peephole pass's
windows) it is not transparent as a comment is: it ends the run, so placing one inside a
function can only make those checks refuse more and the pass rewrite less; between functions,
where a compiler puts it, it changes nothing. With `declsAtUse` the item counts as
the symbol's definition: its declarations come just before it (as at a label), unless an
earlier item mentions it. The checker refuses a name that is not a common symbol of the table
(`commNotCommon`) and a second item for the same symbol (`duplicateComm`). The common symbols
no item places keep their `.comm` after the sections, so a program without `comm` items prints
as before. The order of the `.comm` directives is `Program.commOrder`: the placed ones in
program order, then the others in symbol-table order; GNU `as` (2.41 and 2.46, observed)
allocates the local common symbols at the end of `.bss` in that order, and so does the object
writer.

### Data constructors

| Constructor | Item |
|---|---|
| `Item.int n v h` | `v` as `n` little-endian bytes. `h : intOk n v = true` (width 1/2/4/8 and `-2^(8n-1) ≤ v < 2^(8n)`), discharged by `decide` for literals |
| `Item.int? n v` | `some (Item.int n v _)`, or `none` when `intOk n v` fails |
| `Item.float32Bits b`, `Item.float64Bits b` | an IEEE binary32/binary64 bit pattern, little-endian |
| `Item.bytes b` | the bytes of `b`, exactly |
| `Item.cstring s` | the UTF-8 bytes of `s` followed by a NUL |
| `Item.symAbs n sym off` (x86-64, `X86Asm.Item`) | absolute `sym + off` in `n` (4 or 8) bytes: `.long`/`.quad sym+off` |
| `Item.symPcRel32 sym off` (x86-64) | `sym + off - .` in 4 bytes, relative to the word itself |
| `Item.symModified n m sym off` (x86-64) | `sym@m + off`: for `@GOTPCREL`, `@gottpoff`, `@tlsgd`, `@tlsld` a 4-byte word relative to itself (`.long sym@GOTPCREL+off`); for `@tpoff`, `@dtpoff` an absolute `n`-byte (4 or 8) word. `@PLT` is not supported in data |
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
  labels, `.loc`, CFI, comments, `comm` items, empty zero fill and alignment items in between; the checker carries
  this alignment forward in one pass).
* **Common** (`common size align`): a tentative definition, `.comm name, size, align`; with
  local binding it is preceded by `.local name` and `as` allocates it in `.bss` (after the
  `.bss` contents, in the order of the `.comm` directives: `Program.commOrder`, which is
  symbol-table order unless `comm` items place some of them). `.lcomm` is not used: on x86-64 ELF it takes no
  alignment. Common symbols have type `object`, have no label, and are not weak.
* **Undefined** (`none`): the object refers to it; binding global or weak. `as` omits a weak
  undefined symbol that nothing refers to (observed with GNU `as` 2.41).

`Symbol.definedHere s` is `s.definition.isSome`.

**What is printed.** Before the sections, for each symbol in table order: `.globl` (global) or
`.weak` (weak), or `.local` for a local common symbol; `.hidden`/`.protected`/`.internal` for
non-default visibility; and `.type name, @function|@object|@tls_object` for symbols defined
here whose type is not `notype`, and for undefined `tlsObject` symbols (imports), which are
then `STT_TLS` in the object as the TLS relocations against them require. After the sections:
`.size` for every symbol defined at a label and `.comm` for every common symbol no `comm` item
places (a placed one's is printed at its item). Local labels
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
  also under a modifier (`Names.isDollarPlain`). Since issue #56 instructions may too
  (`movq "$1"(%rip), %rax`, `movq $"$1", %rax`, `call "$f"@PLT`), on x86-64, as other names
  needing quotes (next item).
* **Instruction operands.** Kraken's instruction printers write labels raw (Kraken gap 1). An
  architecture whose `printInstr` quotes names (`Arch.quotesInstrNames`; x86-64, whose
  `X86.printInstr` rewrites every label to `Names.quote` before Kraken prints it) lets
  instructions refer to any valid name GNU `as` reads quoted in its operands: on x86-64 every
  name not ending in `\` (`as` reads the closing `\"` of `"a\\"` as an escaped quote in an
  operand; `backslashNameInInstr`). Otherwise (the default, which the AArch64 instance keeps) instructions may
  refer to plain names only (`quotedNameInInstr`). Data words may refer to any valid name.
  Under a relocation modifier, in instructions and data words, `as` misparses quoted names with
  `,` or `;`; with a quoting printer every other valid name is accepted there, and otherwise
  only plain names and names plain but for a leading `$` (`Names.isDollarPlain`, printed
  `"$foo"`) are (`quotedNameUnderModifier`, `ModifierNameOk`).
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
  featureAnd : Option UInt32 := none  -- the feature-AND property note's mask (none: no note)
  declsAtUse : Bool := false   -- --decls-at-use: declarations where each symbol is first mentioned
  typedImports : Bool := false -- `.type f, @function` for undefined functions (x86-64: --assume-canonical-plt)

def VerifiedAsm.Program.print {A : Arch} (p : VerifiedAsm.Program A) (opts : PrintOptions := {}) : String
```

The output is, in order:

1. `.file n "name"` for each entry of `files`;
2. symbol declarations (see *Symbols*), in symbol-table order (but see `declsAtUse` below);
3. each section fragment: its `.section` directive, then its items;
4. `.size` and `.comm` directives (`.comm` only for the common symbols no `comm` item places);
5. `.section .note.GNU-stack,"",@progbits`, always, so the stack is never executable by
   default;
6. with `featureAnd := some m` and `Arch.featureAndNote = some n`, `n.print ⟨n.prType, m⟩`
   (`Print.noteLines`): a `.note.gnu.property` section (`"a",@note`, 8-byte aligned) holding
   one `NT_GNU_PROPERTY_TYPE_0` note owned by `GNU` with the property `n.prType` (4 bytes,
   padded to 8) whose value is `m`; nothing otherwise (`Print.noteLines_none`).

**The property note** (module `VerifiedAsm.Program.Property`). `Property` is a `prType` and a
`mask`; `Property.payload` is the note's 32 bytes (namesz 4, descsz 16, type 5, `GNU\0`, the
type, size 4, the mask, padding), which the object writer places as is (`Elf.propertyNote`)
and which each architecture's printer renders. For x86-64 and AArch64 the printed directives'
words are proved to be the payload's (`X86.propertyNote_bytes`, `AArch64.propertyNote_bytes`,
through `words32` of the payload, `payload_words`); that GNU `as` assembles those directives to
those words is not modelled, and is tested (the CET object comparisons, and the AArch64 notes
under `as` 2.42, 2.45.1 and 2.46). A custom architecture's `FeatureAndNote.print` carries no
proof obligation. x86-64's type is `GNU_PROPERTY_X86_FEATURE_1_AND`
(`0xc0000002`: IBT bit 0, SHSTK bit 1), AArch64's `GNU_PROPERTY_AARCH64_FEATURE_1_AND`
(`0xc0000000`: BTI bit 0, PAC bit 1).

**Declarations at first use** (`declsAtUse`, the CLI's `--decls-at-use`). Step 2 is spread
over the sections: each symbol's declarations (`.globl`/`.weak`/`.local`, the visibility and
`.type`) are printed at the first item that mentions it: immediately before it when it is the
symbol's label (its definition), immediately after it when it is an instruction or data word
referring to it (`Arch.instrRefs`, `Arch.wordShape`). The declarations of symbols no item
mentions (commons and imports nothing refers to, …) follow the sections, in symbol-table order,
before the `.size` and `.comm` directives, which stay where they are. GNU `as` creates symbols
in source order (a symbol where its name first appears, in a declaration, a label or an
operand), so with the declarations up front every symbol is created before any section symbol.
At first use the order is a compiler's: GCC declares a symbol at its definition, and an
undefined one after its first use or not at all (it writes no `.globl ext` for an undefined
`ext`, and `.weak`/`.hidden` at the end of the file), so each symbol is created where it is
first mentioned, and section symbols, untyped local symbols and `_GLOBAL_OFFSET_TABLE_` among
the program's symbols. Placing the declarations after a reference matters for the symbols `as`
creates itself: for `movq ext@GOTPCREL(%rip), %rax`, the first mention of `ext`, GNU `as` 2.46
creates `_GLOBAL_OFFSET_TABLE_` before `ext`, as for GCC's output, where a declaration before
the instruction would create `ext` first. The indices are still not guaranteed to be a
compiler's: it may place directives elsewhere (`.comm`, for instance, unless `comm` items place it). A
declaration after a use gives each symbol the same attributes (value, size, type, binding,
visibility, section) as one before it, and every non-debug section and relocation is the
same. Two orders can change: the symbol table's, and, with line information (`.loc`) and
sized functions declared in another order than they are first mentioned, the order of the
`DW_TAG_subprogram` records GNU `as` 2.46 adds to `.debug_info` (and with them `.debug_str`
and `.rela.debug_info`), which follow the order in which the functions' symbols are created.
`tests/json/run.py` checks this on every fixture and generated program: the object of the
source printed with `--decls-at-use` against the default one, through `tests/elf/compare.py`,
which counts the named symbols as a multiset and compares the line rows and the compilation
unit's attributes but not the subprogram records nor the debug sections' bytes. The data
oracle checks its `u-…` and `a…` programs against the same model, symbol by symbol. The direct object (`--emit=obj`) has the object writer's
own symbol order ([`ASM-x86_64.md`](ASM-x86_64.md), "Direct ELF output", **Symbols**: section symbols first, then local symbols,
then global ones), which is neither of these: for `tests/json/valid/debug_lines.json`, for
instance, `as` puts the local `twice` before the debug sections' section symbols, and
`encodeObject` puts the section symbols first. `compare.py` compares the symbols as a
multiset, so this order is not checked. The CLI refuses `--decls-at-use` with `--emit=obj`
(exit 1).

`Interface.print` sets `shstk` exactly when the shadow-stack check finds every function
compatible (`Hardening.shstkCompatible`, see [`ASM-x86_64.md`](ASM-x86_64.md), "Hardening"). Some `as` builds also add their own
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
* **Mergeable sections** (`mergeContents`): only bytes, zero fill, labels, comments, `.comm`
  items and alignments that divide the entry size; each fragment, counting the zero padding of its alignments, is a whole
  number of entries; labels are at entry boundaries; in string sections a non-empty fragment
  ends with an all-zero entry. (Otherwise `as` pads silently or the linker merges across
  entries.) The check tracks only the length of the trailing zero run, so it costs nothing per
  zero byte.
* **Items.** `@nobits` sections hold only zero fill, alignment, labels, comments and `.comm`
  items (`itemInNobits`).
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
  (`cfiRestoreWithoutRemember`). `.cfi_negate_ra_state` needs `Arch.cfiRaStateReg`
  (`cfiNegateRaState`), and no other directive names that column (`cfiRaStateRegister`: the
  signing state is changed only by toggling it). CFI register numbers are below `2^16`
  (`badCfiRegister`) and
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
* **Instructions.** `Arch.instrIssues` is empty (`form issue`, an architecture's own issues
  `form (.arch what)`; on x86-64 see
  [`ASM-x86_64.md`](ASM-x86_64.md), "x86-64 instruction and data forms"); in a label difference `a - b` in an operand (`Arch.instrDiffs`) both labels are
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
  (`quotedNameInInstr`) or, when the printer quotes names, do not end in `\`
  (`backslashNameInInstr`); a name under a relocation modifier is a symbol-table entry
  (`modifierNotSymbol`) whose name `as` reads there (`quotedNameUnderModifier`), of type `tlsObject`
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
  (`localLabelSymbol`), not section names, counting `.note.GNU-stack` and
  `.note.gnu.property`, which the printer emits, even when the program has no such section
  (`symbolIsSectionName`); local symbols are defined
  here (`localUndefined`) and have default visibility (`localVisibility`). A symbol defined at
  a label: the label exists (`missingLabel`); its type matches its section — `function` in a
  non-TLS code section, `tlsObject` exactly in TLS sections (`typeSectionMismatch`); its
  alignment is at most `2^16` and, if more than one byte, is established before the label: by
  an alignment item of at least that alignment in the same fragment with only labels, `.loc`,
  CFI, comments, `.comm` items, empty zero fill and other alignment items in between
  (`symbolMisaligned`); a
  `bytes n` size has `n < 2^64` (`sizeTooLarge`); an `untilLabel e` size names the symbol's own
  label (size 0) or a label defined after it, in program order, in a section of the same name
  and flags (`badSizeLabel`). A common symbol has no label (`commonHasLabel`), is
  not weak (`weakCommon`), has type `object` (`commonNotObject`), a size below `2^64`, or
  `2^63` if local (it is then allocated in `.bss`, whose size `as` reads as signed;
  `sizeTooLarge`), and an alignment that is a power of two of at most `2^16`
  (`badCommonAlign`).
* **Files.** File names are non-empty and do not end in `/` (an empty basename ends the DWARF
  file table, losing every later file) and contain no NUL (`as` rejects it in `.file`)
  (`badFileName`).

The checker is decidable and executable. `Program.WellFormed p`
(`VerifiedAsm.Program.WellFormed`) states the rules above declaratively, one field per pass,
and `Program.check_eq_nil_iff : p.check = [] ↔ p.WellFormed` proves the checker exact for
them. It does not check instruction encodability (the encoder's job) or the code-model rules
(below).

**Guarantee and known limits.** For a program `Program.check` accepts (on x86-64, the one
target so far), the printed text
assembles with GNU `as` `--fatal-warnings` (2.46, the CI runner's, and 2.41; see STATUS.md,
*Binutils*), and the object has exactly the sections,
flags, symbols, data bytes, padding and relocations the program describes, and the `.loc` rows
and CFA rules it asks for. That is tested, not proved: by the data oracle on fixed and random
programs, and by the black-box probes recorded here. The limits:

* instruction encodability (whether an operand value fits its field, and Kraken's encoding
  choices) is the encoder's check, and Kraken's AT&T printer is trusted for the forms
  `X86.instrIssues` allows;
* relocation choices that only matter at link time are the code-model checker's
  (`Program.checkCodeModel`, see *Code models*): `as` emits
  `R_X86_64_PLT32` for a direct `call`/`jmp` to a global or undefined symbol even without
  `@PLT`, the relaxable `R_X86_64_REX_GOTPCRELX`/`GOTPCRELX` for `@GOTPCREL` loads, and
  resolves same-section references to global symbols itself
  ([`ASM-x86_64.md`](ASM-x86_64.md), "Observed `as` behaviour worth knowing");
* other assemblers and other versions of GNU `as` may treat further section names specially
  or choose other relocations;
* names, flags and attributes are checked against the rules above, not against what a linker
  or loader will accept (that is the code-model checker's and the link model's; see *Code
  models* and *Link model*).

## Code models

`CodeModel` is `nonPic` (position-dependent executable), `pie` or `pic` (shared library),
always with the target's small address-size model. It is one option per program. The
small model's bounds are the target's: on x86-64, code and data within ±2 GiB, and under `nonPic`
in the low 2 GiB; on AArch64, SYSVABI64's, with text spanning at most 2 GiB and text, data and the
GOT together at most 4 GiB, and each relocation's own bound (PLAN.md, "Program structure", the
code-models item). AArch64's range theorem takes each relocation's own bound as a premise, with no
window imposed. Of the link as a whole it takes the model's well-formedness and agreement with the
symbol table (`M.Wf`, `M.Agrees`) and the small model, whose only content is the GOT slots'
alignment (`LinkModel.SmallModel`); for its page kinds, a 4 GiB window at a page boundary holding
both the place and the target, addend included, is a sufficient condition. AArch64's code-model
rules, with the GOT, copy relocations and canonical PLT entries, are in
[`ASM-aarch64.md`](ASM-aarch64.md), "Code models on AArch64". `VerifiedAsm/Program/CodeModel.lean`
has what every target shares, below (with `Symbol.preemptible` in
`VerifiedAsm/Program/Basic.lean`); the access sequences, emitters and checker rules are the
target's (*Per target*, below).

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

**Per target.** The access sequences each code model uses, the emitters that produce them, the
checker rules on references and relocations (`Program.checkCodeModel`, `Program.checkLink`),
copy relocations, thread-local storage and the PIC and interposition harness are the target's.
For x86-64 they are in [`ASM-x86_64.md`](ASM-x86_64.md), "Code models on x86-64"
(`X86Asm/Program/CodeModel.lean`, `X86Asm/Link/`); for AArch64 in
[`ASM-aarch64.md`](ASM-aarch64.md), "Code models on AArch64"
(`AArch64Asm/Program/CodeModel.lean`, `AArch64Asm/Link/`). Each has its own PIC and
interposition harness: x86-64's `tests/pic-harness.sh`, and AArch64's
`tests/aarch64/pic-harness.sh` (milestone 19, step 19.9; [`ASM-aarch64.md`](ASM-aarch64.md),
"Testing on AArch64"), which has no TLS yet (milestone 20).

## Link model

The link model states what linking and loading decide, so that the code-model lowerings and
the relocation ranges can be proved against it rather than against a linker. Its shape is the
same on every target (PLAN.md, "Link model"):

* **Indirection** agrees with the symbol table (`CodeModel.indirectName`, above). The
  emitters' ordinary lowering reaches a name the object sees as preemptible or nullable
  through the GOT (or a PLT for calls), but that is not a rule for every reference the checker
  accepts: on x86-64 it also accepts a direct absolute `.quad` to preemptible data in an
  allocated, writable, non-TLS section (a dynamic relocation), and, under `nonPic` with
  `--assume-copy-relocs`, direct references to copyable data that rely on copy relocations
  ([`ASM-x86_64.md`](ASM-x86_64.md), "Copy relocations"), and with `--assume-canonical-plt`,
  direct references to the addresses of extern functions that rely on canonical PLT entries
  ("Canonical PLT entries" there).
* **The unit's own definitions** (the executable's or shared library's), and **the selected
  definition** of each name: what every reference binds to at run time (0 for an absent weak
  name), with, for thread-local names, its module and offsets. Interposition of a preemptible
  name selects another definition, and the TLS module and offsets follow the binding.
* **The GOT and PLT slots**, the thread pointer and the TLS blocks, and the names a non-PIC
  executable resolves locally although the object sees them as preemptible (static resolution,
  common symbols, copy relocations), with the assumptions about other modules that copy
  relocations need.
* **Loader assumptions**, as hypotheses: the image is mapped as laid out, the GOT is filled
  before code runs, and the thread pointer is set up.
* **Relocations**: the relocation arithmetic (`S + A`, `S + A − P`), with each modifier's value
  for `S` and each field's range, and a small-model assumption under which every relocation the
  checker allows is representable, given the whole-link conditions the checker cannot
  discharge (on x86-64 with `--assume-copy-relocs`, that each copyable name a direct reference
  names is defined in the final executable: `hunit`, and with `--assume-canonical-plt` the same
  of each such function, its canonical PLT entry: `hplt`; [`ASM-x86_64.md`](ASM-x86_64.md),
  "The x86-64 link model").

**The core model** (`VerifiedAsm.Link.LinkCore D addr`, in `VerifiedAsm/Link/Core.lean`) is
the part every target shares, over the target's type `D` of definitions, which it sees only
through their addresses: `addr : D → Int64` is a parameter of the structure, fixed by each
target's model, so `bind` and `defAddr` are always that function:

* fields `pre` (indirect, tied to the symbol table by `LinkCore.Agrees cm syms`: `pre l =
  CodeModel.indirectName cm syms l`), `localDef` (the unit's own definition of each name, at
  `defAddr`), `sel` (the selected one, at `bind`), `got` and `plt` (each name's GOT slot and
  PLT entry; what each call's relocation targets, the entry or on AArch64 a veneer near the
  call, and its range, are the target's), `inUnit` (resolved into a non-PIC executable
  although the object sees it as preemptible) and `localBound` (bound locally by some other
  module); `remote l` is `pre l && !inUnit l`;
* `LinkCore.Wf`: `sel_local` (a direct name selects the unit's definition), and two
  assumptions about `inUnit` names, `sel_inUnit` (the loader resolves every lookup to the
  unit's definition or copy) and `lookup` (no module binds a preemptible `inUnit` name
  locally). From them `Wf.bind_local`, `Wf.bind_inUnit` and `Wf.bind_of_not_remote`: a name
  that is not remote binds to the unit's own definition, `bind l = defAddr l`;
* interposition, `LinkCore.interpose l d`: `l` selects `d`, and whatever `d` carries follows
  the binding. It keeps the model well formed for a preemptible name that is not `inUnit`
  (`interpose_wf`), the interposed definition wins (`interpose_bind`), and in a well-formed
  model a direct name's binding is its definition whatever else changes (`bind_eq_of_not_pre`).

Each target's model extends `LinkCore` with what is its own: the slots of its relocation kinds,
the resolver its proofs run code under, the relocation arithmetic, and the loader assumptions
as separation-logic predicates. On x86-64, `X86Asm.Link.LinkModel` extends `LinkCore Def Def.addr`,
whose definitions carry the thread-local module and offsets, with the thread pointer, the TLS
GOT slots and blocks (TLS on AArch64 is milestone 20); its well-formedness `LinkModel.Wf`
extends `LinkCore.Wf` with the agreement of the two views of static TLS, and restates the
core's theorems for it. For the x86-64 model, its assumptions and its theorems (lowering and
range), see [`ASM-x86_64.md`](ASM-x86_64.md), "The x86-64 link model". On AArch64,
`AArch64Asm.Link.LinkModel` is `LinkCore Def Def.addr` itself, its definitions an address each
until milestone 20 adds TLS, and the core's well-formedness `LinkCore.Wf` unchanged. Its
relocation arithmetic, small model, call-resolution assumption and theorems are in
[`ASM-aarch64.md`](ASM-aarch64.md), "The AArch64 link model", "The range theorem" and "The
lowering theorems".

## Frames and calls in the core

The two architectures' frames and calling conventions share their descriptions, which are
architecture-neutral; each architecture's layout, code and classifier read them
([`FRAMES.md`](FRAMES.md) and [`CALLS.md`](CALLS.md) for x86-64, [`ASM-aarch64.md`](ASM-aarch64.md),
"Frames on AArch64" and "Calls and varargs on AArch64").

* **Slots** (`VerifiedAsm.Frame.Slots`). A `SlotSpec` is a size, an alignment `2 ^ log2Align`
  and a purpose (`SlotPurpose`: `local`, `spill`, `outgoingArgs`, `regSaveArea`); `place` and
  `placeEnd` lay slots out in a given order from a start offset, each at the next multiple of
  its alignment. Where each purpose goes is the architecture's choice.
* **The frame description** (`VerifiedAsm.Frame.Config`). `FrameDesc Saved` holds what a
  function's frame needs, over the architecture's type of callee-saved registers: `slots`,
  `saved` (any order, duplicates ignored), `leaf`, `framePointer`, `dynamic`, `alloca` and
  `stackProtector`, with the derived `maxLog2Align`, `overAligned` (a slot aligned above 16
  bytes) and `savedDedup`. x86-64's `FrameConfig` extends `FrameDesc CalleeSaved` with
  `redZone`, and AArch64's with `start`, the named parameters of a variadic function. Each
  architecture's `FrameConfig.check` says which combinations it supports.
* **C types and signatures** (`VerifiedAsm.Call.Types`). `CType` carries its layout explicitly
  (sizes, alignments, member offsets and bit positions), so a front end states it and the
  classifiers never recompute it. An aggregate, `CType.agg kind size align members natural`,
  also carries its **natural alignment**: the largest effective alignment of its members after
  packing and member modifiers, before any `aligned` attribute on the aggregate as a whole.
  Only AAPCS64 reads it (an argument's marshalled alignment, rule B.6), and `CType.naturalAlign`
  reads it for every type. `Signature` (`ret`, `params`, `variadic`) is the function type both
  classifiers take.
* **Layout rules.** `Layout.struct rules decls` and `Layout.union rules decls` lay out member
  declarations (`Decl.field` and `Decl.flexible`, with an optional `_Alignas` (`alignAs`) and
  typedef alignment (`typeAlign`), and `Decl.bitfield`, with an optional typedef alignment
  only; a flexible member is modelled in a structure only, and `Layout.union` leaves it out)
  under `LayoutRules.amd64` (the System V psABI) or `LayoutRules.aapcs64`
  (AAPCS64), with no default. The two agree on ordinary members and differ in what a bit-field
  adds to the aggregate's alignment: under `.aapcs64` every unpacked bit-field does, unnamed and
  zero-width ones included. Both follow GCC, and the AAPCS64 rules are fixed by GCC's probe
  tables ([`CALLS.md`](CALLS.md), "AAPCS64 layout").

## Verified fragments

Building blocks are verified fragments, over a **machine** (`VerifiedAsm.Machine`, in
`VerifiedAsm/Verified.lean`): an architecture (`A : Arch`), its Kraken state (`Data`, everything
but the program counter) and step relation (`step`), the labels each directive uses that the
program's layout resolves (`usedLabels`; not the symbols a linker resolves, so a label-closed
fragment may still depend on the symbol resolver), and a type of **clobber sets** (`Clob`) with
its `Union` instance (a field of the machine, `instUnion`, which must be the clobber type's
registered instance, `inferInstance`, as both machines set it: fragment append and
`Verified.seq` then use the same `∪`, so `Verified.seq_toFragment`: sequencing is appending), `Agree c s s'` (`s'` is `s` except in memory, the program counter and what `c`
names), `Sub`, a decidable `disjoint` and `ReadsOnly d F` (`F` reads only what `d` names and
state `Agree` keeps for every clobber set, such as the x86-64 segment bases), and their laws: `Agree` is reflexive, composes
into the union (`agree_trans`) and is monotone in `Sub` (`agree_mono`), and a fact reading only
state disjoint from a fragment's clobbers survives it (`frame`). Two **lift laws**,
`lift_left` and `lift_right`, run a label-closed part of `p₁ ++ p₂` at the layout the whole
induces on it as a run of the whole (Kraken's `Eventually.append_left`/`append_right` on each
target). `Machine.run_left`/`run_right` add the addresses of the induced layouts.

* `VerifiedAsm.Fragment A C` (`VerifiedAsm/Fragment.lean`): Kraken directives, CFI directives
  attached to directive indices, and clobbers; `++`, `cfiAt`, `cfiBuckets` and `items` (the
  assembler items, CFI interleaved). Omitted clobbers are `{}`, a convenience for record
  clobber types whose fields default to nothing (both current ones); the `Machine` interface
  has no empty clobber set of its own.
* `VerifiedAsm.Verified M G`: a fragment over `M.A` and `M.Clob` with a precondition and a
  two-state postcondition (both over the layout and a ghost `g : G`), a proof that its used
  labels are its own (`closed`), and a Kraken `FragmentSpec` under `M.step` at every
  well-formed layout, whose postcondition includes `M.Agree clobbers`. The type says nothing
  about memory: by convention a block that reads memory (a constant pool, a jump table) states
  that memory image as a separation-logic conjunct of its precondition, with the rest of memory
  a ghost frame, but the framework neither supplies nor checks such assumptions. `Verified.seq` (with
  `Chains`), `seqFrame`, `weaken` and `comap` compose and adapt them. The contract is about the
  *unlinked* program: Kraken's `FragmentSpec` runs `p.toExecutable`, whose symbol resolver
  resolves nothing, and neither instance's `step` installs another, so a `.sym` operand (a
  symbol the linker resolves, `@GOTPCREL`) gets no guarantee about the value a real linker
  supplies. `Linked M G` (below) is the resolver-aware contract.
* `VerifiedAsm.FragmentSpec.seq`, `seq_exit`, `nil`, `weaken` and `of_eq`: Kraken's
  `FragmentSpec` over any machine, the lemmas the above are built on.
* `VerifiedAsm.Linked M G` (`VerifiedAsm/Linked.lean`), over a machine with
  `[ResolverMachine M]`: a fragment that may refer to labels outside itself, with out-of-line
  data blocks (`DataBlock M.A`), externs and landing pads, whose contract holds at every
  position `i` of every link unit `W` it is part of (`Sub`), linked against every symbol
  resolver that meets its requirement `req` (`LRuns M R W i`; `req` is `True` unless the
  fragment says otherwise). `ResolverMachine M` gives the machine's resolvers
  (`Resolver`, `resolver`, `withResolver`), a lookup interface (`Key`, on both instances Kraken's
  `(SymModifier, Label)`; `lookup`; and `refs`, the keys a directive refers to), the
  directives' semantics under one (`interp`), and
  Kraken's lemmas as laws (`step_withResolver_resolver`, `step_at_withResolver`,
  `mono_withResolver`, with `append_left_withResolver`/`append_right_withResolver` derived),
  including the **resolver-independence law** `step_withResolver_of_free`: a program that is
  `ResolverFree M` (every directive's `interp` is the same under every two resolvers) steps the
  same linked against every resolver. `Verified.toLinked` turns a closed, resolver-free
  `Verified` fragment into a linked one, with no requirement; `Linked.seqWith`/`seq` (which
  conjoin the requirements), `thenVerified` and `Verified.thenLinked` (which keep the linked
  part's), `weaken`, `comap` and `strengthenReq` compose them; `spec_mid`, `spec_start` and
  `spec_default` restate the contract in a unit `pfx ++ (prog ++ rest)`, at its start, and
  under the unit's own resolver (given that it meets the requirement). A fragment whose values
  come from the link model, such as a static thread-local access, requires agreement with the
  model's resolver on its own references, `AgreesOn R R₀ (progRefs prog)`: for every key, `R₀`
  has a value and `R` gives the same one. Two resolvers that both lack a value do not agree, so
  equal resolvers alone do not give it; `AgreesOn.of_eq` does, once every lookup is shown
  present.
* `VerifiedAsm.gstep M A e` and `GSpec`/`GRun`/`gstepUntil` (`VerifiedAsm/Guarded.lean`), over a
  machine with `[GuardedMachine M]` (which directives are calls, `isCall`, and the step case of
  Kraken's `Eventually.mono_of_zeroSizePrefix` as two laws): runs that check a condition `A` at
  every executed call, sound for executables whose sizes advance the address (`SizesAdvance`,
  true at every `WellFormedLayout`). `GEventually.append_left`/`append_right`/`lift_left`/
  `lift_right`/`of_sub`, `GSpec.seq`/`seq_exit`/`of_noCalls`, and `Sub` (a program inside a
  larger one, with `Sub.left`/`right`/`trans`/`middle`) are proved once for every machine.
  `Always I T post init` (every state of every run satisfies `I`, the last included) is there too.
* **Raw runs and `Progressing` fragments** (`VerifiedAsm/Effect.lean`, `Budget.lean`,
  `Progressing.lean`), over a machine with `[EffectMachine M]`: the step as `Effects.All` of an
  effect tree `eff e st`, with four layout laws (L1 `eff_mono`, L2 `eff_inert`, L3
  `eff_at_withResolver`, L4 `eff_withResolver_of_free`). The rest is generic:
  - `ResolvesTo t ls o` is one resolution of a tree, with the store-exclusive labels `ls` it
    passes and rejections kept. `Reach` is a finite raw prefix cut at the first stop, `Run` an
    infinite one, and `Run.FinFail` says that it passes finitely many `false` labels.
  - `Guarantee = Safe ∧ Live`. `Safe` means no rejection, the invariant at every state and the
    postcondition at the first stop; `Live` means every `FinFail` run stops. Confinement is a
    consequence (`confined_of_live`).
  - `Guarantee.seq` and `Guarantee.always_then` compose, with the continuation chosen from the
    exit state. `Guarantee.lift` lifts along `Embeds` (equal effects at the part's addresses,
    from L1 for a label-closed part).
  - `AllB` and `Guarantee.ofBudget` count failures against a budget. `Always.budget_at` steps
    a guarded budgeted run at one directive (from L3), and `Always.budget_anti` lowers its
    budget, for a final predicate closed under that (`DownClosed`).
  - `ProgressingAt M R W i` is a unit's guarantee from directive `i`, and `Progressing M G` a
    fragment whose contract is it, for every resolver meeting `req`. It has `ofBudget`, `at`,
    `atConfined`, `seq`, `phase_default`, `seqEmpty`, `weaken` and `comap`.
  - `Verified.toProgressing` and `Linked.toProgressing` (with `Linked.firstStop_of_closed`) are
    the adapters.
  - Segments (`VerifiedAsm/Segments.lean`): `Reach.split_always_src` splits a prefix where an
    `Always` derivation from its start ends (at its first final state, after `Always.cutFin`),
    `Reach.splitFirst` at a first stop, `Reach.chain` and `Guarantee.chain_then` a chain of
    determined steps by count, `Guarantee.always_then_reach` continues from the final state an
    `Always` derivation actually reaches, `Reach.restop` changes a prefix's stop, `Guarantee.narrowStop`, `stopOr` and `strengthen`
    change a guarantee's stop or invariant, `Run.failsOn` counts a run's failures in a set of
    steps before its first stop, and `Live.of_cover` and `Guarantee.total` give liveness from
    segments' bounds or with no failure at all. The AArch64 trace-level frame contracts are built
    on them.

The instances: `X86Asm.machine` (`X86Asm/Verified.lean`; `X86Asm.Clobbers` names
general-purpose and vector registers, the status flags and DF, and `Agree` also keeps the
segment bases), with `X86Asm.Verified G := VerifiedAsm.Verified machine G`; and
`AArch64Asm.machine` (`AArch64Asm/Clobbers.lean`; `AArch64Asm.Clobbers` names `x0`–`x30`, `sp`,
which is not one of Kraken's `XReg`s, and NZCV, and `Agree` also keeps the pointer-authentication
state and `TPIDR_EL0`), with `AArch64Asm.Verified G` likewise. Each machine has a `GuardedMachine` and a `ResolverMachine` instance:
`X86Asm.guardedMachine` (calls are `call`) and `X86Asm.resolverMachine`
(`X86Asm/Guarded.lean`, `X86Asm/Linked.lean`), and `AArch64Asm.guardedMachine` (calls are `BL`,
`BLR` and `BLR_tlsdesc`) and `AArch64Asm.resolverMachine` (`AArch64Asm/Guarded.lean`,
`AArch64Asm/Linked.lean`). Each proves its resolver-independence law
(`step1_withResolver_of_free`, by induction over the sized directives a step runs, through
Kraken's `withResolver` simp lemmas); AArch64 also has a decidable syntactic check,
`resolverFreeB` (no relocation modifier in any operand), with `resolverFree_of_resolverFreeB`. Each machine also has an `EffectMachine` instance, `effectMachine` (`X86Asm/Effect.lean`,
`AArch64Asm/Effect.lean`), with Kraken's `Executable.step e st .done` as its tree. AArch64's
frame contracts are stated over a second machine, `AArch64Asm.alignedMachine`
(`AArch64Asm/Frame/Spec.lean`): Kraken's step restricted to states with `sp` 16-byte aligned,
with `AArch64Asm.machine`'s clobbers and its own lift laws and `GuardedMachine` instance
([`ASM-aarch64.md`](ASM-aarch64.md), "The contracts").

Two more pieces of vocabulary are each architecture's, with the same shape, for the
register-result and trapping blocks:

* **`Result dst v s s'`**: the block's result `v` is in `dst`, and memory is unchanged.
  x86-64's `X86Asm.Builtin.Result w dst v` holds `v` as a `w`-bit write leaves it
  (`mergeLow`: bits 63:16 kept at 16 bits, zero-extended at 32); AArch64's top-level
  `AArch64Asm.Result dst v`, for any `n`-bit `v` with `n ≤ 64`, holds it zero-extended, as
  every W write leaves a register, and also keeps `sp`. The builtins, `Select` and AArch64's
  `Const.movImm` state their postconditions with it.
* **`Terminal G`**: a fragment that does not fall through but ends at a trap, x86-64's
  `X86Asm.Builtin.Terminal` at a `ud2` (`Builtin.AtUd2`) and AArch64's `AArch64Asm.Terminal` at a
  `brk` (`AtBrk`), where Kraken's semantics has no next state. `Verified.seqTerminal` puts one
  after a `Verified` fragment, and `Terminal.run_in` runs one inside a larger program (the
  failing arm of a bounds check); AArch64's also says which `brk` of the fragment is reached,
  and `Terminal.run_in_withResolver` runs it in a program linked against any resolver, under
  the premises in its statement, among them that the terminal fragment itself is
  resolver-free (`ResolverFree machine t.prog`): the rest of the program may hold
  resolver-dependent references, the terminal arm may not.
  `Builtin.trapTerminal` is each architecture's trap as one.

The blocks built on them are in [`ASM-x86_64.md`](ASM-x86_64.md), "Building blocks", and
[`ASM-aarch64.md`](ASM-aarch64.md), "Building blocks on AArch64".

## Architecture parity

The two architectures expose the same frame, calling-convention, varargs and composition entry
points, with the same signature shapes, so that a consumer is written once against either
namespace:

* frames: `Frame.FrameConfig`, `FrameConfig.check`/`checked`, `Frame.layout`,
  `Frame.enter`/`leave`/`epilogue`, and `Frame.function cfg name parts` over a list of
  `Frame.FnPart` (`code f` or `earlyReturn`, where the function puts an early epilogue), and the
  frame invariants `Frame.FrameInv`/`FrameInvS`;
* calls: `Call.classify` of a core `VerifiedAsm.Call.Signature`, giving a `Call.CallLayout`;
* varargs: `Varargs.Start.ofSignature : Signature → Except String Start`, `Varargs.Addr` (a base
  register and an `Int` displacement), `Varargs.StartOps.check va save cfa scratch`,
  `Varargs.start s o`, a Kraken directive list (`_root_.Program` on x86-64,
  `Kraken.AArch64.Program` on AArch64; not the sectioned `X86Asm.Program`/`AArch64Asm.Program`),
  and `StartOps.clobbers o`;
* fragments: each architecture's `Clobbers`, `machine`, `Fragment`, `Verified` and `Linked`, its
  `guardedMachine` and `resolverMachine`, and the core's `Verified.seq`, `Linked.seq` and `GRun`
  over them;
* building blocks (milestone 19): `Block.copy`/`set` over `Block.CopyArgs`/`SetArgs`, with
  `copyVerified`/`setVerified` and the contracts `CopyArgs.spec`/`SetArgs.spec`; `Jump.table`,
  `Jump.tableChecked` and `Jump.table_jumps`; the builtins `Builtin.bswap`, `clz`, `ctz` and
  `trap`, with `Result`, `Terminal`, `trapTerminal`, `Verified.seqTerminal` and
  `Terminal.run_in`; and `Select.gpr`;
* thread-local access (milestone 20): `Tls.model`, `Tls.access`, `Tls.address` and its
  `Tls.Access`, with `address_ok`, `access_code`, `clobbersOf` and `model_exec`; the static
  models as resolver-indexed linked fragments, `Link.localExec`, `Link.initialExec` and
  `Link.staticAccess`, with their postcondition `Link.StaticPost` and the lemmas
  `localExec_fallsThrough`, `initialExec_fallsThrough`, `localExec_req` and `initialExec_req`;
  and the dynamic models' `Link.address_generalDynamic` and `generalDynamic_runs`. Most are
  `differs:` rows: the registers, AArch64's local-exec addend and its scratch `tmp` for
  initial-exec, and the dynamic call (x86-64's `__tls_get_addr`, AArch64's descriptor);
* atomics (milestone 20): the core vocabulary `VerifiedAsm.Atomic.Order` and `RmwOp`, which each
  instance re-exports; the cells and ghosts `Atomic.Cell`, `CellG`, `CasG` and `CasResult`; the
  contracts `Atomic.loadV`, `storeV`, `exchangeV`, `fetchOpV`, `casV`, `fenceV`, `load16V` and
  `store16V`; and the libatomic calls, `Atomic.libCall` over `LibSpec`, `LibOp`, `LibCall`,
  `Arg` and `setupV`, with the call-boundary theorems `Link.libCall_through`, `load_through`,
  `store_through`, `exchange_through` and `cas_through` and their callee contracts.

The checked-in **parity table** `tests/parity.txt` lists them. Each row names an entry point
relative to the architecture namespace (`Frame.function` is `X86Asm.Frame.function` and
`AArch64Asm.Frame.function`), or a core one by its full name, with the module that declares it
on each architecture and its printed signature, with every implicit and instance argument
(`pp.explicit`): its binders and result type, its constructors
if it is an inductive type or a structure, and its definition if it is a type abbreviation,
normalised: Kraken's names are written `Kraken.NAME` on both architectures (AArch64's
`Kraken.AArch64.NAME`, and x86-64's, which are in the root namespace), the architecture
libraries' `X86Asm.NAME` and `AArch64Asm.NAME` are written `NAME`, and the architectures
`x86_64` and `aarch64` are written `ARCH`. The two families stay apart: `Varargs.start`'s
`Kraken.Program` (a directive list) is not `Program` (the sectioned `X86Asm.Program`). A row that exists on one architecture only
is marked `only ARCH: REASON` (AArch64's `Frame.vaOps` and `Frame.slotAddr`, whose general-purpose
save area is part of the frame, its frame and call contracts `Frame.EnterContract` …
`CallCorrectAligned`, each row naming the theorem that proves it, `Select.csel` and
`Const.movImm`; x86-64's `Varargs.spill`, `Frame.functionWith` and the `rep` forms
`Block.repCopyProg` and `repSetProg`). Among milestone 20's: AArch64's `Atomic.Path` (the
baseline, `rcpc` and `lse` code for one request), its one checked constructor `inlineBlock` over
an `InlineSpec` with `InlineBlock.contract`, its named postconditions (`LoadPost` …
`Cas16Post`), `CasResultWeak` and `casWeakV` (x86-64's `cmpxchg` never fails spuriously), and
its exclusive retry loops as `Progressing` values with the rely `FinFail` (`exchangeP`,
`fetchOpP`, `compareExchangeP` and the 16-byte baseline rows `load16P` …
`compareExchange16P`), which have no x86-64 counterpart; x86-64's per-operation checked
constructors (`Atomic.load` … `fence`), its separate 16-byte family (`Cell16`, `Cas16G`,
`CasResult16`, `cas16V`, `fetch16V`), and its opt-in inline 16-byte constructors (`load16` …
`fetchOp16`, `inline16 := false` by default) with the 16-byte libatomic calls
(`load16_through` …), its default 16-byte access; AArch64's 16-byte blocks are always inline.
Step 20.22's raw-effect rows are all AArch64's. The core's `VerifiedAsm.Writes` (`Writes.Path`,
`required`, `performed`, `ReachW`) is generic, but only AArch64's umbrella imports it, so its
rows are `core` rows marked `only aarch64`. The others are the blocks' write claims
`Atomic.Effects.block_prefix` and `block_exits` over the write matrices (`Mapping.matrix`,
`matrix16`, `AExit`), with the context and precondition they name (`Effects.Ctx`, `ctxOf`,
`RowPre`); the corollaries saying which choice leads to which exit (`lseCas_outcome`,
`weakCas_spurious`, `load16Lse_nil_iff` …) and the per-instruction existence of each branch
(`RawStep.casW_paths` …); and the calls' quiet steps (`Link.tlsAddrSeq_step`, `libCall_step`,
`libCallLinked_step`), `tlsDesc_frame`, `VeneerW` and `LibBack.eq_frame`. x86-64 has no
raw-effect write analysis: its atomic contracts are `Verified` values whose posts give the final
memory by separation, and its calls push the return address.
A row
whose two signatures differ says why (`differs: REASON`) and gives each: `Frame.CalleeSaved`'s
constructors are each ABI's registers, `Frame.enterVerified` and `Frame.leaveVerified` are
x86-64's for static frames over its machine and AArch64's for every configuration over the
aligned machine, `Varargs.StartOps.check`'s `Scratch` is x86-64's one
`Reg64` and AArch64's pair of `XReg`s (`Varargs.Scratch`), and AArch64's `Call.classify` returns
`Except Unsupported CallLayout`, refusing floating-point and HFA types until milestone 18.
Among the blocks: `Builtin.Result` zero-extends on AArch64 and merges into the low bits on
x86-64 (`mergeLow`); `Terminal` ends at `brk` against `ud2`; `CopyArgs`/`SetArgs` have
x86-64's `rep` threshold against AArch64's loop threshold, loop label and scratch registers
(a copy's `data` pair and optional `addr` pair, a set's one `data` and optional `addr`);
`Jump.table` has x86-64's `Form` and `Cet` against AArch64's `Bti`; `clz`/`ctz` take x86-64's
`lzcnt`/`bmi1` feature and a scratch register, and can fail there; the select's condition is
each architecture's Kraken `CondCode`; and `Block.copy`/`set` return the `Verified` fragment on
x86-64 but a plain `Fragment` on AArch64 (tied to `copyVerified`/`setVerified` by
`copy_eq_ok`/`set_eq_ok`). Among milestone 20's: `Atomic.casV`'s success flag is the low
byte of x86-64's result register (`setcc`) and the whole of AArch64's, 0 or 1; a load, exchange
or fetch-op merges the old value into x86-64's register (`mergeLow`) and zero-extends it on
AArch64; x86-64's shared 16-byte store/exchange block `store16V` returns the old pair, while
AArch64's store promises only the update and its exchange both; `LibSpec.sizeOk` refuses
`n = 0` and the inline sizes on AArch64 only; `SetupOk` refuses any argument reading an argument
register on x86-64, and on AArch64 only one written before its code (or its own destination,
unless a single `add`); `Tls.access` takes AArch64's scratch `tmp`; x86-64's dynamic access
returns in `%rax` whatever `dst` (`Access.result`); and x86-64's initial-exec access clobbers the
flags, AArch64's does not (`clobbersOf`). A row whose signatures agree but whose values differ
carries a comment saying how: `LibSpec.shapeOk` (x86-64's 32-bit displacements, AArch64's
refusal of a buffer below `sp`), `LibCall.call` (`call sym@PLT`, `bl sym`), `Link.GenericPre`
and `Tls.Access.clobbers`.
`Tls.model` has one signature but not one value: under `pic`, without `iePic`, for a name that
is neither undefined weak nor preemptible, x86-64 chooses local-dynamic and AArch64, whose backend
emits no local-dynamic sequence, the descriptor (`Tls.model_pic`, an AArch64 row). An
entry point declared in another namespace on one architecture is named there by a `name@ARCH NAME`
line of a `differs:` row: x86-64's `Builtin.Terminal` and `Builtin.Result` are AArch64's top-level
`Terminal` and `Result`.

`scripts/check-parity.py` (CI step "Architecture parity", in both jobs) prints every name with
`scripts/Parity.lean` (`lake env lean --run`, from the built libraries), on one line (the
line breaks the formatter forces in a statement's `have` and `let` bindings become spaces, and
the rest is rendered at a width it always fits; a declaration is refused if a name it would
print has a component with a line break, checked on the names and on the text, or if an
auto-parameter's tactic does not print on one line by itself, its layout being part of its
meaning). So two declarations that `#check` prints differently (but for whitespace between
tokens) never share a row's lines; the
lines do not determine a declaration, though, since the printer hides universe levels, proofs
past its threshold (`⋯`), bodies, attributes and docstrings (`scripts/Parity.lean`'s header).
This happens in the environment a
downstream `module` gets from `public import X86Asm` or `public import AArch64Asm` (imported at
the exported level, one umbrella at a time). It fails if an architecture's umbrella does not
export a name its row does not mark specific to the other (a core name must be exported by
both, unless its row marks it specific to one), if the name is declared in another module
than the row's, if a mark is stale (the other umbrella exports the name), if a printed signature
differs from the table's,
or if the two differ without a `differs:` reason (or agree despite one). `--self-test` also
injects such faults into the table and checks that each is caught, and that `Parity.lean`
refuses names with line breaks. A change to an entry point's shape therefore changes the table,
in the same commit. Later milestones add their rows. Milestone 20's cover every public name of
the atomic and thread-local modules of either umbrella, and of step 20.22's raw-effect write
modules (`VerifiedAsm.Writes`, `Link.Effects`), but for the categories the table's header
excludes (proof steps, code builders, equations, symbol and label facts, bit-vector lemmas,
structure fields, refusal corollaries, samples).

Two tests complement it. The examples of `tests/ModuleUse.lean` use each entry point from a
downstream `module` on both architectures, by `decide`, `rfl` or applying a contract, so they
fail to elaborate if an entry point is missing or its body hidden. They include AArch64's
frame-facing varargs (`FrameConfig.ofSignature`, `Frame.geometry`, `Frame.slotAddr`,
`Frame.vaOps`, `Frame.vaStart`) and `FnPart.ok`, both architectures' `enterVerified` and
`leaveVerified`, x86-64's `functionWith` and `Varargs.spill`, and the invariants and contracts: x86-64's `FrameInv`, and
AArch64's `FrameInv`, `FrameInvS` and contracts (`EnterContract`, `LeaveContract`,
`FunctionContract`, `CallRule`, `StartContract`, `FrameStartContract`), each applied to every
argument with its conclusion's shape (`Kraken.FragmentSpec`, `Always`, `Eventually`, after the
expected number of premises) as the expected type, so that an added argument or premise fails
too, and each proved contract is also given by its theorem (`FunctionContract` by
`Frame.function_correct`). They also use the building blocks of
milestone 19 on both architectures: `Block.copy`/`set` by `decide`, their verified fragments and
contracts, the rep forms, `Jump.table`/`tableChecked` and `table_jumps`, the builtins with
`trapTerminal`, `seqTerminal` and `Terminal.run_in`, `Result`, `Select.gpr`, and AArch64's
`Select.csel` and `Const.movImm`. For milestone 20 they check, on each architecture, the
differences the atomic and thread-local rows record: x86-64's 16-byte constructors refused
without `inline16` and AArch64's 16-byte load accepted on both paths; `LibSpec.sizeOk` on
`n = 0` and an inline size; `loadV`'s `mergeLow` against `setWidth 64`; `casV`'s and the 16-byte
compare-exchange's flag, the low byte against the whole register; x86-64's `store16V` returning
the old pair, and AArch64's `Store16Post` and `Exchange16Post` with the values' postconditions
equal to them; `CasResultWeak`'s spurious failure; `Path.ofFeatures` choosing `ldapr`;
`exchangeP`'s liveness under `FinFail`; `Tls.model` under `pic` (local-dynamic against the
descriptor, with `Tls.model_pic`); and `Tls.address`'s local-exec and initial-exec accesses,
AArch64's clobbering `tmp` and refusing `tmp = dst`, x86-64's clobbering the flags; the
`pic` accesses (x86-64's local-dynamic call, which declares `__tls_get_addr` and returns in
`%rax` whatever `dst`; AArch64's descriptor call, into `dst`); x86-64's default 16-byte
libatomic load; and the shape and alias checks on their reproducers (a buffer below `sp`, a
displacement of `2^31`, an object in its own argument register). The **shape test**,
`tests/ParityShape.lean` (library `ParityShape`, in `lake test` and the audit), is one consumer,
the local macro `parity_consumer ns`, whose body is the same source text for both architectures,
instantiated as `parity_consumer X86Asm` and `parity_consumer AArch64Asm` in a module that imports
those two umbrellas and nothing else: it checks a `FrameConfig` with one slot and a saved register, builds `Frame.function cfg
"f" [.code f₁, .earlyReturn, .code f₂]`, classifies a variadic `Signature`, and emits
`Varargs.start s o` for `Start.ofSignature` and `StartOps.check` of three `Addr`s, reading
`StartOps.clobbers o` and checking that the operands it gets back are the three distinct
inputs in their positions (`va`, `save`, `cfa` all have type `Addr`, so a swap would otherwise
elaborate); and it builds a `Block.copy` of 24 bytes between two of its base registers, a
`Select.gpr` and a two-case `Jump.table` whose cases are landing pads; and, for milestone 20,
it checks `Atomic.Order.casOk` through each instance's re-export, builds a three-buffer
`Atomic.LibSpec.compareExchange` (its entry point, its buffers in order, its checks) and the
call from it, whose specification is the input and whose emitted call (passed in, `call
sym@PLT` and `bl sym`) follows the setup, splits `Atomic.pair`, and takes `Tls.model` and
a local-exec `Tls.address` access in a PIE. Only the fragments, the base registers, the
scratch, and the select's and table's condition, width, registers and mode, the libatomic
constructor, its expected call and the TLS address function (whose types differ) are passed
in, so a difference in an entry point's name, argument types or constructor names, or in the
order of arguments of different types, fails to elaborate in one instance. A swap of two
arguments of the same type elaborates: the shape test catches it only where it checks a value,
as for `StartOps.check` above, and not for `Select.gpr`'s registers, whose result it checks only for
its length.

## Object output

With `--emit=obj` the library writes the ELF relocatable object itself instead of the `as`
source. The architecture-neutral half is the core's `VerifiedAsm.Elf`: `Format` (the ELF64
layout, section, symbol, `RELA` and string tables), `Dwarf` (`.eh_frame` over a
`CfiConvention`, the line program and the compilation unit) and `Object`'s `writeObject`, which
builds the section table, symbol table, string tables and the line and CFI sections around the
sections an architecture's assembler has laid out (`Assembly`), and checks what the
architecture supplies before using it (`Assembly.issue`, `ElfArch.issue`,
`CfiConvention.issue`). Of the debug and CFI relocation types, `ElfArch.issue` checks that
each fits `r_info`'s 32 bits and that the machine gives it the expected width; `writeObject`
checks that the addends of the relocations it generates for them fit `r_addend`'s signed 64
bits. The machine is a parameter,
`ElfArch`: `e_machine`, the relocation types of the debug sections, the relocation widths and
the CFI convention (code and data alignment factors, the return-address column, the CIE's
initial instructions). The assembler (layout, encoding, branch relaxation, relocation kinds and
targets) and the machine's notes are the target's. For x86-64 see
[`ASM-x86_64.md`](ASM-x86_64.md), "Direct ELF output"; `tests/ToyArch.lean` and
`tests/elf/toy.sh` write and read an AArch64 object through `writeObject` alone.

### Machine-code fragments

`VerifiedAsm.Encode` (milestone 15) is what an encoder produces, over the architecture's
relocation kinds `K`:

```lean
structure Fixup (K : Type) where
  offset : Nat            -- of the field, in the fragment
  kind : K
  symbol : Kraken.Label
  addend : Int

structure Fragment (K : Type) where
  bytes : List UInt8      -- zero placeholders where the fixups apply
  fixups : List (Fixup K) := []

class RelocInfo (K : Type) where
  elfName : K → String    -- as `readelf -r` prints it
  elfType : K → Nat       -- `r_info`'s type
  pcrel : K → Bool        -- `S + A - P` rather than `S + A`
  bytes : K → Nat         -- the width of the patched field
  value (k : K) (target place : Int) : Int := if pcrel k then target - place else target
  targetClass : K → TargetClass := fun _ => .plain   -- what `S` is: the symbol, or a table entry
  addendZero : K → Bool := fun _ => false   -- the addend must be 0
  apply : K → Int → List UInt8 → Except String (List UInt8)
```

`value` is what the relocation computes from `S + A` and the field's address `P` (a page-relative
kind overrides the default: AArch64's `ADR_PREL_PG_HI21` is `Page(S + A) - Page(P)`); `apply`
patches the field's `bytes k` bytes (the instruction word around an immediate field, say) with
it, checking its range, scaling and alignment as the static linker does, or says why it can't
(`packField` packs a value into a bit field of a little-endian word under those checks, refusing
a field of width 0 or one that does not lie inside the word).
`Fragment.resolve L pc f` places `f` at `pc` and applies every fixup with its symbol's address
under `L`, as a static linker would, failing on an undefined symbol, a field past the
fragment's end or a value `apply` refuses. With final addresses it is exact; with section
offsets (before the linker places the section) only for kinds whose value is independent of the
placement, such as `S + A - P` to a label of the same section: not for `S + A`, nor for a
page-relative kind like `ADR_PREL_PG_HI21`, whose page delta depends on the section's address
modulo the page size, so its relocation is kept. `Fragment.relocs base f` gives the ELF
relocations (`Elf.Reloc`) of a fragment at offset `base` of its section, in offset order, for
the object writer, after the same check (`Fragment.check`: every fixup's field lies inside the
fragment, and a fixup of a kind with `addendZero`, AArch64's GOT, GOT-indirect TLS and TLS
descriptor kinds, whose relocations AAELF64 defines only with `A = 0`, has addend 0; `tests/ToyArch.lean` checks by `rfl` that a
kind without it is checked as before).
A kind's `targetClass` says what its `S` is: the symbol's address (`plain`), the address of its
GOT slot (`got`, `G(GDAT(S))`: AArch64's `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC`, milestone 16),
its offset from the thread pointer (`tprel`, `TPREL(S)`: the local-exec `TLSLE_ADD_TPREL_HI12`
and `_LO12_NC`), the address of the GOT slot holding that offset (`gottprel`, `G(GTPREL(S))`:
the initial-exec `TLSIE_ADR_GOTTPREL_PAGE21` and `_LD64_GOTTPREL_LO12_NC`), or the address of
its TLS descriptor (`tlsdesc`, `G(GTLSDESC(S))`: `TLSDESC_ADR_PAGE21`, `_LD64_LO12`, `_ADD_LO12`
and the call marker `TLSDESC_CALL`, which needs the descriptor and leaves the bytes as they
are), milestone 20. `Fragment.resolveWith S pc f` (and `Fixup.valueWith`) take a symbol map per
kind, `S k l` the address or value a fixup of kind `k` against `l` uses, and
`withLink L G T I D` is the map of a link with every table: the symbols at `L`, their GOT slots
at `G`, their thread-pointer offsets at `T`, those offsets' GOT slots at `I` and their
descriptors at `D`, each for its class's kinds (an entry missing from its table is "no GOT slot
for l", "no thread-pointer offset for l" and so on, not an undefined symbol). `withGot L G`,
the map of a link with a GOT and no TLS, is `withLink` with empty TLS tables
(`withGot_eq_withLink`). The symbol-only entry points refuse what one address per symbol can't
say, where a table entry is: `Fixup.value L` a fixup of any class but `plain`, its error
naming the class and pointing to `valueWith (withLink L G T I D)` and the table that holds it,
and `Fragment.resolve L` a fragment with one (`Fragment.hasTable`), pointing to
`resolveWith (withLink L G T I D)`. On anything else they are `valueWith` and `resolveWith`
with `fun _ => L` (`Fixup.value_eq_valueWith`, `Fragment.resolve_eq_resolveWith`, under the
hypothesis that the class is `plain`, or that there is no table kind), and so the same as under
any `withLink L G T I D` (`Fragment.resolveWith_withLink`). `tests/ToyArch.lean` checks that both equal the bodies they had before on such fixups and
fragments (every toy one). The AArch64
instance uses these types; the x86-64 encoder keeps its own (`X86Asm.Encode.Fragment`, over
`X86Asm.Encode.RelocKind`, with its GOT, PLT and TLS kinds and the inverse proofs over them).
`tests/ToyArch.lean` encodes the toy's instructions as fragments over a few AArch64 kinds of its
own, lays its object's code and relocations out from them, and tests `resolve` on each kind.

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
| `AArch64Asm.Json.AArch64`, `Json.RoundTripAArch64`, `Json.Program` | AArch64's codec and its round trip ([`ASM-aarch64.md`](ASM-aarch64.md), "JSON on AArch64") |
| `schema/program.schema.json` | the JSON Schema (draft 2020-12), with a branch per target: the x86-64 instance (`"target": "x86_64"`) and the AArch64 one (`"aarch64"`) |
| `tests/json/` | fixtures (`valid/`, `invalid/`), their expectations (`cases.json`) and the test script `run.py` |

This section describes the format every target shares, with the x86-64 instance as the
example: the format as the x86-64 functions (`X86Asm.Program.toJson`, `fromJson`, …), the CLI
and the schema read and write it, with `"target": "x86_64"`. Kraken's x86-64 instructions, the
payloads, are x86-64's codec ([`ASM-x86_64.md`](ASM-x86_64.md), "JSON on x86-64"). Over another architecture
`A`, the generic decoder (`Program.decodeJson A`) requires `"target"` to be that architecture's
`Codec.target A`, and the instruction and constant payloads are its codec's; the rest of the
format is the same. The decoders take their target this way: `Program.decodeJson A` (and
`decodeJsonString A`) is for the target `A`, the x86-64 functions for `x86_64`, and each refuses
a program for another target (`target: expected "x86_64", got "aarch64"`).

### Versioning

The top-level object is

```json
{ "format": "lean-verified-asm", "version": 1, "target": "x86_64",
  "files": [ … ], "symbols": [ … ], "sections": [ … ] }
```

`format`, `version` and `target` are required; `files`, `symbols` and `sections` default to
empty. The decoder checks `format` and then `version` before anything else, and refuses every
version other than 1 (`unsupported format version 3: this decoder reads version 1 only`), so a
file of another version is never half-read; the schema has `"version": {"const": 1}`. Any change
that a version-1 decoder would misread gets a new version number. `target` must be `"x86_64"`
(over another architecture, its codec's `Codec.target A`); the CLI also requires it to be its
`--target=` (see "The CLI").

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

* **Instruction payloads**: constant expressions, registers, addresses, operands and the
  instructions themselves are the target's codec's. For x86-64 see
  [`ASM-x86_64.md`](ASM-x86_64.md), "JSON on x86-64"; for AArch64,
  [`ASM-aarch64.md`](ASM-aarch64.md), "JSON on AArch64".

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
| `{"cfi": {"op": "startproc" \| "endproc" \| "defCfa" \| "defCfaRegister" \| "defCfaOffset" \| "offset" \| "restore" \| "rememberState" \| "restoreState" \| "negateRaState" \| "adjustCfaOffset" \| "relOffset", "reg": n, "offset": i}}` | `cfi c` (with the fields the directive has; `adjustCfaOffset`'s `offset` is its `delta`) |
| `{"comment": "text"}` | `comment t` (any string; the checker refuses one that is not a printable line) |
| `{"comm": "l"}` | `comm l` (the checker refuses a name that is not a common symbol, and a second item for one) |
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
included, for both targets: `"target"` selects the sections' item schema, x86-64's (`section`,
`item`, `instr`, `const`) or AArch64's (`a64Section`, `a64Item`, `a64Instr`, `a64Const`). It has
the same local constraints as the decoder where JSON Schema can say them (an `int` item's size
is 1, 2, 4 or 8, with the value range of that size; a register's width against the
instruction's width fields: [`ASM-x86_64.md`](ASM-x86_64.md), "The schema's `x86_64` branch",
and [`ASM-aarch64.md`](ASM-aarch64.md), "The schema's `aarch64` branch"). It does not check symbol
resolution or operand legality; those are the decoder's and the checker's. CI validates (with
Python's `jsonschema`, 4.17.3 or later) every fixture and every generated program against it, and
runs the Lean decoder and checker on every fixture (`tests/json/run.py`): the valid fixtures
must pass both, and each invalid one must fail with its expected error, whether the schema
catches it or only the decoder or checker can. The AArch64 fixtures (`tests/json/aarch64/`) are
validated the same way and decoded by `lake test`; there `valid/` means decodable, not
accepted, and the CLI is checked against each fixture's expected verdict in
`tests/json/aarch64/cases.json`: written; exit 3, with the decoder's error, for one that does
not decode (each of `invalid/`, such as `invalid/bad_cond.json`); or exit 4 with its diagnostics
(`valid/operators.json` and `valid/pauth.json` are refused with the default options).

**The generator.** The whole schema is generated by `scripts/gen-schema.py`, from one table of
operations per target (one entry per constructor of Kraken's x86-64 `Operation` and
`AvxOperation`, and of its AArch64 `Operation`, with each one's fields and register classes)
and the definitions both targets share (`name`, `nat`, `cfi`, `flags`, `sectionName`,
`definition`, `symbol`); edit the script and rerun it rather than the schema.
`tests/json/run.py` runs it with `--check`, in every mode, so a hand edit fails the test (exit
1 if the committed schema differs). Both targets are built by the same helpers, with one cost
contract (below):

* the operations with the same fields share one schema, and the instruction's schema finds an
  instruction's by a binary search on `op` (`if` it is one of the first half's, `then` those,
  `else` the rest), so an instruction meets one guard per level of the search, not one per
  operation (with a flat `allOf` of one `if` per operation, 10,000 x86-64 `nop`s took 18.7 s
  to validate; they take 1.9 s);
* a field whose register class has the instruction's width is checked against the width field
  that gives it (`size`, and on x86-64 `srcSize`, `dstSize` and `vsize`): `if` the width is the
  first value, `then` that width's class, `else` the next;
* a constant expression's schema (`const`, `a64Const`) has no `oneOf`: one schema per JSON
  type, and for an array three steps, each in the `else` of the one before. `If` the array is
  well formed (a known operator, then exactly its arity: two items for a unary operator, three
  for a binary one; the condition fails only for a unary operator), `then` the operands are
  validated, once each; otherwise, `if` the operator is known, `then` the length is refused;
  otherwise the operator is;
* no keyword that could format an array or object is applied to one. `jsonschema` formats the
  instance into the message of almost every failing keyword (`const`'s formats the constant,
  and the object keywords' a key), and collects every error of a `oneOf`'s alternatives. Every
  `enum`, `const` and scalar `type` comes after a guard that refuses a non-empty array or
  object with one `const` error (`guard`, applied to every subschema), an object's `type` after
  one that refuses an array, and every `oneOf` (a register or memory operand, an immediate, a
  branch target, a shifted or extended register, an address form, an item kind, a section
  name, a symbol's definition, an `int`'s size) is conditions that apply one alternative
  (`by_flat`, `by_key`, `no_oneof`); the generator checks that no `oneOf` or `anyOf` is left.
  In a constant, the operator is checked first in each condition (which stops at its first
  error), and an array or object in the operator's place is refused by `propertyNames` and
  `const` alone (as a condition, which stops at the first key; the refusal itself is one
  `const`, so an operator object of many keys makes one error, not one per key). The root's
  `type` is guarded too (an array document is refused by one `const`), and so are a constant
  object's `label`, `sym` and `modifier`.

**The cost contract.** For any input (the whole document, whatever its JSON type), the schema
promises, for both targets:

* its verdict is the decoder's (the register probes and fixtures), wherever `jsonschema`
  returns one. `jsonschema` recurses in Python at every level of the instance it descends into,
  so with CPython's default recursion limit (1000) it raises `RecursionError` on any schema for
  a valid expression a few hundred levels deep (an `add` chain of 500 levels, here and with a
  minimal recursive schema). The exception below can also raise `RecursionError` where the
  decoder returns its rejection. It formats an array's operand, so an operand nested beyond
  what `repr` reaches (about 1000 levels on CPython 3.11, tens of thousands on 3.12 and 3.14)
  raises, although validation would not have descended into it;
* first-error validation (`jsonschema`'s `is_valid`, or the first error of `iter_errors`)
  applies a constant number of keywords per level of nesting, at most a small multiple of a
  minimal recursive schema's. This is a count of keyword applications, not a promise of time:
  a failing condition (one per level of a unary operator) costs `jsonschema` time proportional
  to the nesting to unwind. It formats no non-empty array or object into an error message, with
  one exception: an array constant whose operator is known and that has too few operands is
  formatted once, by `minItems`. JSON Schema sees that an item is missing only by `minItems` or
  `contains`, which format the array, or by a condition that fails at every level of a valid
  expression (an exact-length variant of `a64Const` that did so took 4.2 times as long on an
  `add` chain 4000 deep under CPython 3.14). The one formatting is of the refused array alone,
  not repeated per level. Too many operands are refused without formatting;
* nothing about the full error tree of a refused input (all of `iter_errors`, `ErrorTree`, or
  `validate`, which picks the best of every error): `jsonschema` renders the instance into most
  messages by design, and collecting every error of every alternative is a reporting
  convenience whose size and rendering the schema does not bound. A caller that reports on
  untrusted input should take the first error, or bound its own effort.

`register_probes` and `document_probes` (in `tests/json/run.py`) and the fixtures check the
first promise against the decoder, on probes from `json-gen` (`tests/JsonProbes.lean`, with each
target's register names and tables in `tests/A64JsonTests.lean` and `tests/JsonTests.lean`).
This differential test is sampled, not exhaustive. Its instruction probes
(`a64-register-probes.json`, `x86-register-probes.json`) are every instruction constructor,
operand form and combination of widths, with and without the decoder's defaults (those of one
object, and all of them at once), itself and under each of a fixed set of mutation operators,
one per probe:

* each register position changed to each class of name, and each width field changed;
* each key removed;
* each key added (one the level has somewhere, with each of its enumeration values, and one no
  object has);
* each scalar set to each value of its domain (the enumeration values, Booleans and `null` the
  key has, and the integers from -1 to 65 the decoder accepts there, with one past each end);
* each array or object replaced by an empty one of the other kind, and by a number.

Once each, in one context, they also try every value of every enumeration the decoder reads
(its tables), every register name it accepts, and the least integer it refuses between two it
accepts at a key (a scale of 3). The document probes (`a64-document-probes.json`,
`x86-document-probes.json`) take a small document of each target, with every item kind,
including those only the decoder reads (`int` of each size, `float32`, `float64`, `string`).
Outside its instructions they replace each position by a value of each other JSON kind, each
integer by the bounds of the signed and unsigned 8- to 64-bit ranges, their neighbours and the
small numbers, and each enumeration value by each value of the decoder's table. They also remove
each key, add an unknown one, and give each array an item more and an item fewer. The probes
do not cover combinations of these operators. In particular, they do not cover combinations
of omitted defaults across object levels (a base-only address with the instruction's `addrSize`
and `lock` left out): only one object's omissions, or all of them at once. An operand's form, by
which the seeds are checked complete and the probes chosen, is its full shape: its JSON kinds,
keys, register positions and enumeration values (a writeback mode, a shift count's `"cl"`), with
constants and numbers as one value. `register_probes` splits the probes across up to 8
processes. CI runs these checks, and `deep_nesting`, `container_fields` and `dispatch_guards`,
once: `--no-schema-probes` leaves them out of the other runs of `run.py`, and only the run that
checks them asks `json-gen` for the probes (`--probes`). `deep_nesting` and
`container_fields` check the second with `is_valid`, counting work rather than timing it
(Python's `jsonschema` is itself super-linear in the nesting depth: it nests a generator per
keyword and level, and CPython runs a generator in time proportional to how many it is nested
in). Per level, the keywords applied and the depth of their nesting must be constant and
within a small factor of a minimal recursive schema's, a valid expression may fail at most one
condition per level (none for a binary operator: a failing condition raises exceptions, which
CPython 3.14 too handles in time proportional to the nesting), and no error message may format
it, for AArch64's operators and for x86-64's `add` in a jump's `rel` and in a data word. Every
way the decoder refuses an array (no operator; an operator that is not a string, or an unknown
one; a known one with any other number of operands; a refused operand), with a deep expression
at each position in turn and inside each operand position of a well-formed array, must be
refused with as many keyword applications as with a one-level expression, formatting nothing
before the operator is recognised (and staying within a recursion limit too low to format it),
and after it at most once for too few operands, never for too many. Wide forms (an operator,
operands or a constant object of 1000 items or keys, in a program of each target) must be
refused with as many keyword applications as narrow ones, formatting none. `container_fields`
replaces every scalar of the register probes (each scalar position at each width), of every
item, section and header of each target's programs and fixtures (`all-instrs.json` and
`a64-all-instrs.json` have every operation), of constants validated directly against `const`
and `a64Const`, and the whole document, by an array and by an object nested 600 levels deep,
and every array or object there (a section, an item, an operand) by one of the other kind:
`is_valid` must refuse each without formatting it (its levels count their `repr`), with as many
keyword applications as when it nests two levels, and under a recursion limit too low to
format it. `dispatch_guards` counts, with `is_valid`, the guards every instruction of
`all-instrs.json` and `a64-all-instrs.json` meets on its `op`: at most `log2` of the number of
operations rounded up, plus two (8 for each, against budgets of 10 for x86-64's 174 operations
and AArch64's 136), so a flat dispatch cannot come back unnoticed.

## The CLI

```
lean-verified-asm input.json -o out.s --target=x86_64|aarch64 [--pic|--pie] [--features=f1,f2,...]
            [--cet] [--stack-protector] [--assume-copy-relocs] [--assume-canonical-plt]
            [--peephole] [--emit=asm|obj] [--decls-at-use]
lean-verified-asm inline-asm --target=x86_64 [--clobbers cc,memory,...] [--output REG]...
            [--implicit-cc] [--features=...] TEMPLATE
```

`--target=` is required, in both forms (exit 1 without it). The CLI has two targets, `x86_64`
and `aarch64`; any other name is a usage error (exit 1). `--cet` is x86-64's own option: with
another target it is refused (exit 1, `--cet applies only to --target=x86_64, not
--target=aarch64`), as are features the target does not know; the other options are common to
every target. The program's own `"target"` (see "JSON") must be `--target`'s: an unknown
target, a missing one or another backend's (an x86-64 program with `--target=aarch64`) is an
invalid program (exit 3). The tool is the core driver (`VerifiedAsm.Driver`, which owns the
options, the input, the format, version and target checks, the output and the exit codes) over
a table of backends (`VerifiedAsm.Driver.Backend`; `X86Asm.backend` for x86-64,
`AArch64Asm.backend` for AArch64), which decode, check and write a program for their target. A
backend refuses an option or form it does not support yet with `Driver.Refusal.unsupported
what` (exit 2, `not yet supported: what`): for `--target=aarch64`, `--emit=obj`, `--peephole`
and `--stack-protector` ([`ASM-aarch64.md`](ASM-aarch64.md), "The AArch64 backend of the CLI").
`--assume-copy-relocs` and `--assume-canonical-plt` are supported for both targets. `inline-asm` with a target that has no such subcommand (`aarch64`) exits 2 too. The
driver can also reserve a target name (refused with exit 2); none is reserved now.

The first form reads a JSON program, checks it for the target the options describe (`check`),
and writes the GNU `as` source (`print`), or with `--emit=obj` an ELF relocatable object
(`encodeObject`, recording the working directory as `DW_AT_comp_dir`, as `as` does; see
*Object output*, and for x86-64 [`ASM-x86_64.md`](ASM-x86_64.md), "Direct ELF output").
x86-64's features are `popcnt`, `lzcnt` (alias `abm`), `bmi1` (alias `bmi`), `cx16`, `adx`
(`adcx`, `adox`), `bmi2` (`mulx`, `rorx`, `shlx`, `sarx`, `shrx`), `fma` (the FMA3 scalar
forms, `vfmadd231sd` and the like; see [`ASM-x86_64.md`](ASM-x86_64.md), "Fused multiply-add
(FMA3)") and `rdtscp` (`rdtscp` in inline-asm templates). `--peephole` runs the peephole pass ([`ASM-x86_64.md`](ASM-x86_64.md), "The
peephole pass") on the checked program, before either output; `--emit=asm` is the default.
`--decls-at-use` prints each symbol's declarations where it is first mentioned
(`PrintOptions.declsAtUse`, see "Printing"); it is a printing option, and is refused with
`--emit=obj` (exit 1). Under `--stack-protector` a `ret` without the canary check is a checker
error (exit 4). The CLI's target has no `landingPads`; under `--cet` the address-taken code
labels must be landing pads (see [`ASM-x86_64.md`](ASM-x86_64.md), "CET landing pads").

| Exit code | Meaning |
|---|---|
| 0 | success: the output is written |
| 1 | bad command line (including no `--target=`, an unknown target, or `--cet` without `--target=x86_64`), or the input cannot be read |
| 2 | not yet supported: an option or form the target's backend does not support yet (for `--target=aarch64`: `--emit=obj`, `--peephole`, `--stack-protector`), or `inline-asm` for a target without it |
| 3 | not UTF-8, not valid JSON, or not a valid program (including an unsupported format version, and a missing or unknown `"target"` or one other than `--target`'s) |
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

`inline-asm` (x86-64's backend subcommand) runs `parseTemplate` on TEMPLATE (after operand
substitution; `--clobbers` takes a comma-separated list and may repeat; `--output` names a
general-purpose or vector register output and may repeat) and, when any `--clobbers`,
`--output` or `--implicit-cc` is given, `checkClobbers` (with `--implicit-cc`, counting the
flags as clobbered whether or not `cc` is declared, as GCC does on x86; see
[`ASM-x86_64.md`](ASM-x86_64.md), "Inline assembly"). It prints one JSON object on standard output:
`{"ok":true,"items":[…],"printed":[…]}` (the items in the JSON program format's item encoding,
and their printing), exit 0; a refusal
`{"ok":false,"kind":…,"message":…,"line":…,"column":…,"statement":…}` (`kind` as in the
refusal table in [`ASM-x86_64.md`](ASM-x86_64.md), "Inline assembly"; no position for a
clobber name), exit 4; or a failed clobber check
`{"ok":false,"kind":"clobbers","message":…,"issues":[{"index":…,"issue":…}]}`, exit 4. A bad
command line is exit 1 (also without `--target=`, which may come anywhere among the
arguments), and `--target=aarch64` exit 2. `tests/cli-smoke.sh` checks all three. With `-o`
among the arguments, `inline-asm` is the first form's input file instead (`lean-verified-asm
inline-asm -o out.s --target=x86_64` reads the JSON file `inline-asm`, as before the
subcommand).

## Targets

| `--target=` | JSON `"target"` | State |
|---|---|---|
| `x86_64` | `"x86_64"` | the backend `X86Asm.backend`; [`ASM-x86_64.md`](ASM-x86_64.md) |
| `aarch64` | `"aarch64"` | the backend `AArch64Asm.backend`: integer instructions, assembly source; `--emit=obj`, `--peephole`, `--stack-protector` and `inline-asm` are not yet supported (exit 2); `--assume-copy-relocs` and `--assume-canonical-plt` are supported; [`ASM-aarch64.md`](ASM-aarch64.md) |

What is x86-64-only today, and which AArch64 milestone covers it, is listed in STATUS.md,
"Gaps: what is x86-64-only".
