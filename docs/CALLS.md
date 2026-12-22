# Calls and varargs

The calling conventions as used by this library and by the compiler core: System V x86-64
(`X86Asm.Call`), and AAPCS64 (`AArch64Asm.Call`, from "AAPCS64 calls" on; overview in
[`ASM-aarch64.md`](ASM-aarch64.md), "Calls and varargs on AArch64"). `X86Asm.Call.classify` is **the**
x86-64 argument classifier of the project: the compiler core (`lean-verified-c-compiler`)
imports it rather than having its own. `AArch64Asm.Call.classify` is this library's AAPCS64
classifier, which the compiler core does not import yet. Both take the
core's `CType` and `Signature` (`VerifiedAsm.Call.Types`, [`ASM.md`](ASM.md), "Frames and calls
in the core"), whose layout functions take the ABI's rules (`LayoutRules.amd64` or `.aapcs64`).
The varargs entry points have the same shapes on both ([`ASM.md`](ASM.md), "Architecture
parity").

| Module | Contents | Depends on |
|---|---|---|
| `VerifiedAsm.Call.Types` | `CType`, `Scalar`, `BitUnit`, `Member`, `Decl`, `LayoutRules`, `Layout.struct`/`Layout.union`, `Signature` | Lean core only |
| `X86Asm.Call.Classify` | `ArgClass`, `classifyType`, `classify`, `CallLayout` | `Types` |
| `X86Asm.Call.Properties` | proofs about `classify` | `Classify` |
| `X86Asm.Call.Varargs` | save area, `va_list`, `Varargs.spill`, `Varargs.start` | `Properties`, Kraken syntax |
| `AArch64Asm.Call.Classify` | AAPCS64: `marshal`, `isHomogeneous`, `classify`, `CallLayout`, `A64GccRule` | `Types` |
| `AArch64Asm.Call.Properties` | proofs about AAPCS64's `classify` | `Classify` |
| `AArch64Asm.Call.Start` | AAPCS64: `Varargs.Start`, the named parameters' NGRN and stack size | Lean core only |
| `AArch64Asm.Call.Varargs` | AAPCS64: `Start.ofSignature`, `va_list`, `Varargs.start`, the frame-facing `Frame.vaOps` and `Frame.vaStart` | `Properties`, `AArch64Asm.Frame.Code` |

Sources for x86-64: the System V psABI (section 3.2.3 for classification and passing, 3.5.7
for variable argument lists); for AAPCS64, see "AAPCS64 calls". Where the psABI is silent (bit-fields, zero-length arrays, GNU
extensions), the behaviour is GCC's, observed as a black box with the harness below; each
such rule is marked *(GCC)*, and listed with its `GccRule` tag under "GCC-compatibility
rules" below. The target is GCC 12 and later (CI uses GCC 13; GCC 15 was also
checked). GCC 11 differs in one rule, noted below.

## C types (`Call.Types`)

`CType` carries layout explicitly, so a front end states sizes, alignments and offsets and the
classifier never recomputes them:

- `scalar s` with `s : Scalar`: `bool`, `int size signed` (1, 2, 4, 8 bytes; signedness
  doesn't affect classification), `int128 signed` (16 bytes, 16-aligned), `ptr`, `float`,
  `double`, `longDouble` (x87 extended, 16 bytes), `float128` (`_Float128`/`__float128`),
  `complexFloat`, `complexDouble`, `complexLongDouble`.
- `array elem count elemAlign`: stride `elem.size`; count `0` is a GNU zero-length array.
  `elemAlign` is the alignment of an `aligned` typedef of a scalar element type, and `0`
  otherwise: `i128_a8 a[2]` is `.array .int128 2 8`, 32/8 (a scalar cannot carry the typedef's
  alignment, while an aggregate element carries its own). The classifier still judges each
  scalar element by the scalar's own alignment, as GCC does: `struct { int i; la4 a[1]; }` is
  MEMORY.
- `agg kind size align members natural`, with `kind` `struct` or `union` and each member
  `field offset ty`, `bitfield unit signed bitOffset width named align` (`unit : BitUnit`, the
  declared type's size, 1 to 16 bytes; `align`, the declared type's alignment, that of an
  `aligned` typedef included, which only AAPCS64's `A64GccRule.packedBitfield` reads), or
  `flexible offset elem` (a flexible array member).
  `natural` is the natural alignment, which only AAPCS64 reads (below); the x86-64
  classifier ignores it. Members may overlap
  (unions) and need not be aligned (packed structures). Bit `8k + j` of the aggregate is bit
  `j` of byte `k`.
- Flexible array members are ignored when classifying, so they only matter through `size`
  and `align` *(GCC)*; they are kept as members so that `gccRules` can report them. GNU empty
  structures have size 0.
- `CType.wf` checks the structural conditions (power-of-two alignments and natural
  alignments, members' declared alignments included, sizes multiples of both, members inside their aggregate; the alignment and the
  natural alignment need not divide each other, since an `aligned` typedef can lower the
  alignment below the natural one). The classifier is total, but only meaningful
  on well-formed types.

`Layout.struct .amd64 decls (packed := false) (minAlign := 1)` and `Layout.union .amd64` lay
out member declarations (`Decl.field ty alignAs typeAlign`, `Decl.bitfield unit signed width
named typeAlign`, `Decl.flexible elem alignAs typeAlign`, the optional arguments 0 by default) by
the psABI rules: members at the next multiple of their alignment; a bit-field at the next bit if
it then stays inside a container of its unit's size starting at a multiple of its alignment,
otherwise at the next multiple of the alignment; a zero-width bit-field moves to the next
multiple of its alignment, even in a packed structure *(GCC)*; unnamed
bit-fields don't affect the alignment; `packed` gives every member alignment 1 and packs
bit-fields bitwise; `minAlign` is an `aligned` attribute. The modifiers, which this library's
x86-64 callers leave at 0, are of three kinds:

- a field's or flexible member's `alignAs` (`_Alignas`, or an `aligned` attribute on the
  member) raises its alignment, also under `packed`;
- a member's `typeAlign` is the alignment an `aligned` typedef gives its declared type (a
  flexible member's: its element type), in place of the type's own, lower or higher
  (`typedef __int128 i128_a8 __attribute__((aligned(8)))` is 16/8, so `{char c; i128_a8 v}` has
  `v` at 8); `packed` drops it (GCC, x86-64 and AArch64 alike). A field keeps it after layout
  (`Member.field`'s `align`, not reduced by packing; the member's own `_Alignas` is kept apart,
  in `alignAs`), and `GccRule.misalignedAggregate` judges
  the field's offset by it: `struct { float f; A4 a; }`, with `struct A { float x; }
  __attribute__((aligned(8)))` and `typedef struct A A4 __attribute__((aligned(4)))`, has `a` at
  4, aligned, and GCC passes it in `%xmm0`. (A scalar field at an offset its typedef allows but
  its type's alignment does not is still misaligned for classification: GCC passes
  `struct { int i; la4 v; }` in memory.)
- a bit-field's `typeAlign` is its declared type's alignment, which its unit's size need not
  be: `i128_a8 v : 65` is a 16-byte container with 8-byte alignment, so `{long a; char c;
  i128_a8 v : 100}` keeps `v` at bit 72 and is 24/8, and with `typedef long la4
  __attribute__((aligned(4)))`, `{int i; la4 v : 40}` is 12/4. An unpacked bit-field of an
  over-aligned type starts at a multiple of its alignment, and a named one adds the alignment
  to the aggregate's; under `packed` it is dropped, except that a zero-width bit-field still
  moves to a multiple of it.

The harness checks every generated layout against GCC (`sizeof`, `_Alignof`, `offsetof`, the
bytes of each named bit-field).

Aggregates with no named member are undefined in C (C11 6.7.2.1p8), and GCC passes them
inconsistently (one takes a register but no stack slot), so their classification is
unspecified. GNU empty structures are fine.

### AAPCS64 layout

`Layout.struct .aapcs64` and `Layout.union .aapcs64` follow AAPCS64 ("Data types and
alignment", "Bit-fields") as GCC 15.2 implements it. The rules are fixed by GCC's probe
results, committed under `tests/aarch64/abi/` with their generator; where this text and a row
disagree, the row wins. Ordinary members are laid out as on x86-64. Bit-fields differ:

- in an unpacked aggregate every bit-field, named, unnamed or zero-width, adds its declared
  type's alignment (its typedef's, lower or higher, else the unit's) to the aggregate's: `{char; unsigned long : 1; char}`
  is 8/8 (3/1 on x86-64), `{char; int : 0; char}` 8/4, `union {char; long : 5}` 8/8;
- an unpacked bit-field of an over-aligned typedef starts at a multiple of its alignment:
  with `typedef long long_a16 __attribute__((aligned(16)))`, `{char a; long_a16 b : 3; char c}`
  has `b` at byte 16 and `c` at 17, for 32/16 (the placement holds on x86-64 too), unless
  its width is an integer mode's (8, 16, 32, 64 or 128 bits) and it starts at a multiple of
  that width, when GCC lays it out as an ordinary field of the mode, there and with at least
  the mode's alignment (`{char a[2]; long_a16 b : 16}` has `b` at byte 2, and
  `{i128_a8 a : 128}` is 16/16 with natural alignment 16, on x86-64 too; found by the calls
  harness's layout checks). This exception is GCC's, not AAPCS64's or the System V psABI's
  (neither covers bit-fields of an `aligned` typedef, a GNU extension). Bit-fields of a type
  aligned above 16 bytes are not modelled;
- under `packed`, a bit-field of nonzero width adds nothing, an over-aligned typedef
  included, and is placed at the next bit (`packed {char; long_a16 b : 3; char}` is 3/1),
  while a zero-width bit-field still aligns to its declared type's alignment
  (`packed {char; unsigned long : 0; char}` is 16/8, `packed {char; la4 : 0; char}` 8/4);
- `__int128` bit-fields have `BitUnit.b16`: `{__int128 a : 3}` is 16/16.

**Natural alignment.** AAPCS64 marshals a composite by its natural alignment (rule B.6),
which an `aligned` attribute on the aggregate as a whole does not change: `{__int128 a}` and
its `packed, aligned(16)` form have the same size, alignment and offsets, but after a `long`
GCC passes the first in `x2`–`x3` and the second in `x1`–`x2`. So `CType.agg` stores it, and
`Layout` computes it as the largest member alignment after packing and member modifiers:
flexible and zero-length array members, empty members with an alignment and (on AAPCS64)
every bit-field count; `minAlign` does not. `CType.naturalAlign` reads it. An array's is its
element type's alignment, modifiers included (`elemAlign` for a scalar typedef), since its elements are its members (an array of
`struct { long x; } __attribute__((aligned(16)))` has natural alignment 16); a scalar's is its
alignment. A scalar has no alignment override: an argument whose
type is an `aligned` typedef of a fundamental type is passed as that type, so a consumer passes
the base scalar.

**The probe tables.** `tests/aarch64/abi/<dir>/results.tsv` (GCC 13.3.0, 15.2.0 and 15.2.1) are test
assertions. They are made by the black-box probe in `tests/aarch64/abi/`: `gen.py` writes the C
sources of every case, and `run.sh` compiles them with `lib.c`, `lib.h`, `probe.S` and
`narrowcall.c`, runs them and writes the TSV. `layoutTable` in `tests/A64AbiTsvTests.lean` is
generated from `gen.py`'s declarations by `c2lean.py`, and `lake test` checks every `layout`
row (`sizeof`, `alignof`, every named member's offset or bit-field mask) against
`Layout … .aapcs64`; the passing rows are asserted with the AAPCS64 classifier, and the `va`
rows with `va_start`'s model ("AAPCS64 calls", "The probe tables as assertions"). The `callee` and `retcaller` rows replay the located argument or result
into the compiled callee or caller, with every other bit poisoned, once with each of the two
values the probe passed (which differ in every bit the C value holds; padding is not compared),
and say `ok` when it read both. The bits a value holds are its leaves: `gen.py` refuses a type
with a nested struct or union member unless the type lists its leaves (a whole member would
include its padding), and a type larger than the probe's 64-byte buffers fails to compile
(`_Static_assert`). Only the bits the value holds are written: a partial bit-field
byte keeps its other bits poisoned, and only a `_Bool` scalar (marked as such, not inferred from
its mask) is written whole. An FP register gets only the bytes its row reports (`fp(q0:4)`: the
low 4), the rest staying poisoned, and the row lists a register that changed between the dumps
only if the replay fails without it (`fpdrop`, a diagnostic, records one left out, keyed by the
argument's item and the register, `0:h_f2:q2`, or the result's type and the register; GCC 15.2
leaves none, GCC 13.3 leaves 288, all among `q1` to `q5`, registers its caller changed that the callee
does not read). The argument dumps copy the stack from a 2 KiB area the
probe reserves and fills first, and the result dumps copy none. A replayed result leaves every register it does not report poisoned, `x8` included after an indirect result's copy, so a caller that relies on `x8` surviving fails. A stack run in a row covers
whole 8-byte slots; a run in the result buffer at `x8` ends at the result's last byte
(`mem(x8)+0..16` for 17 bytes), which is all the caller reserves. The `va` rows are the `va_list` facts after `va_start`:
`__stack` relative to the entry `sp`, `__gr_offs`, `__vr_offs`, and that `__gr_top` and
`__vr_top` are 16-byte aligned. Where the callee put its save areas (`vaaddr`, `__gr_top` and
`__vr_top` relative to the entry `sp`) is a diagnostic only: that is the callee's own choice.
GCC 15.2 puts the GP save area just below the entry `sp` and the FP/SIMD one below that;
`va_start`'s choice, `__gr_top` at the entry `sp` and `__vr_top` at `E − alignUp(G, 16)` for a GP
area of `G` bytes ("AAPCS64 variadic functions"), is the same, but it is one valid layout, not
one the ABI or GCC requires. Nor does AAPCS64 say what `x0` holds after a result returned through
`x8` (`retx0`, another diagnostic). The `psabi` rows are the notes GCC printed, each with its
count. A type the compiler rejects (`run.sh` compiles each type's declaration alone first) is
one `unsupported` row; `run.sh` reruns `gen.py --exclude` to leave it out of that compiler's
sources, with every type whose declaration needs it at any depth (`--exclude long_a4` also
leaves out `bt_i_la4_40`, `s_c_la4_arr3` and the other `t_long_a4` types) and every case using
any of them. A type's declaration TU has the typedefs of every type it needs, at any depth.

`scripts/check-abi-tsv.py` fails if a TSV lacks a row the generator expects or has one it does
not (every `layout` row, every argument's `arg` row, each case's `callee` row and `va` facts,
each result's `ret` and `retcaller` rows, one `asm` row per function of `narrowcall.c`; for a compiler with `unsupported` rows, those of
`gen.py --exclude`), if the generator's member rows are not those of the declarations as
`c2lean.py` reads them, if a `callee` or `retcaller` row is not `ok` and is
not listed, with its reason, in `tests/aarch64/abi/unresolved.tsv`, if the generated table is
not `c2lean.py`'s output, if a TSV's compiler ID does not match its directory and
`compiler.txt` or two TSVs share one, if a directory has a `compiler.txt` but no
`results.tsv`, if a baseline table (`arm-15.2.1`, `ubuntu-15.2.0`, `ubuntu-13.3.0`) is missing,
if a TSV repeats a row's key, or if the compilers' results differ on a row not listed, with its reason, in
`tests/aarch64/abi/differences.tsv` (the `argcopy`, `argext`, `fpdrop`, `retext`, `retx0` and
`vaaddr` rows, which are not ABI facts, are not compared; an `asm` row is compared as its exact
instruction text, and GCC 13.3's `c_stack` and `e_stack`, the same loads, stores and extensions
as GCC 15.2's in another order and with other registers for the intermediate values, are listed).
Each row is compared across every compiler that generated its case, so a compiler that rejected
a type does not hide a disagreement between the others, and a table may have no row, other than
its `unsupported` one, for a case its compiler did not generate. An
`unsupported` row is accepted only when `differences.tsv` lists it: GCC 13.3 rejects `z_bf0_flex`
and `z_bf0_flex16`, a flexible array member after only an unnamed zero-width bit-field. A listed
difference records every compiler's value, one line per compiler: the value itself, `(absent)`
when the compiler has no such row, or `sha256:` and 16 hex digits of the value's SHA-256 when it
is longer than 64 characters. It waives only that disagreement: the check fails if any
compiler's value is not the recorded one (another stack offset in `c_stack`, a GCC 15.2 that
starts rejecting `z_bf0_flex`) or if a compiler has no recorded value (a new table).

To add a compiler (natively on AArch64, or with `LXA_EXEC` set to an emulator prefix such as
`qemu-aarch64 -L SYSROOT`): `tests/aarch64/abi/run.sh CC OUT`, which needs bash and python3, then
copy `OUT/results.tsv` and `OUT/compiler.txt` into `tests/aarch64/abi/<name>-<version>/` and run
`scripts/check-abi-tsv.py`. After a change to `gen.py`, rerun every compiler and run
`scripts/check-abi-tsv.py --write`, which regenerates the table. The tables here were made with
the Arm GNU Toolchain 15.2.Rel1 GCC under QEMU (`aarch64-cross`, `scripts/setup-aarch64-cross.sh`)
and Ubuntu's `aarch64-linux-gnu-gcc-15` (15.2.0-16ubuntu1), each with `JOBS=16`, and with Ubuntu
24.04's native `gcc-13` (13.3.0-6ubuntu2~24.04.2) on a hosted AArch64 runner, with `JOBS=4`.

## Classification (`classifyType`)

`classifyType t : List ArgClass` gives one class per eightbyte: `noClass`, `integer`, `sse`,
`sseUp`, `x87`, `x87Up`, `complexX87`, `memory`. MEMORY is reported as every eightbyte
MEMORY.

- Scalars: INTEGER for integers, `_Bool` and pointers (two for `__int128`); SSE for `float`,
  `double` and complex `float`/`double` (one per part, a `_Complex float` being one
  eightbyte); SSE, SSEUP for `_Float128`; X87, X87UP for `long double`; COMPLEX_X87 for
  `_Complex long double`.
- Aggregates: each member contributes its classes to the eightbytes it overlaps, merged with
  the psABI rules (equal; NO_CLASS yields; MEMORY wins; then INTEGER; then any x87 class gives
  MEMORY; else SSE), in member order. Then the post-merger cleanup: MEMORY if more than eight
  eightbytes, any MEMORY, an X87UP not after X87, or more than two eightbytes that aren't SSE
  followed by SSEUPs; an SSEUP not after SSE/SSEUP becomes SSE. An aggregate with a scalar
  at an absolute offset that is not a multiple of its alignment is MEMORY.
- A nested aggregate is classified on its own, cleanup included, on the eightbyte grid of the
  whole argument, so a member that is MEMORY makes its parent MEMORY. Merging isn't
  associative, so this differs from merging the scalars directly: `union { struct { long a;
  int b; }; struct { double c; float d; }; union { int x; long double ld; }; }` is MEMORY
  *(GCC)*.
- An array's elements are classified as its first element is *(GCC)*. This includes its
  alignment: a later element that is misaligned doesn't make the aggregate MEMORY, which
  *contradicts* the psABI (see `arrayElementAlignment` below).
- Bit-fields are INTEGER on the bytes their bits touch. In a structure they are never
  misaligned. In a union *(GCC)* a bit-field of `n` bytes at absolute byte `o mod 8` is
  misaligned unless it stays inside the eightbyte and starts at a multiple of `n` rounded up
  to a power of two, or ends at the eightbyte boundary; one of more than 8 bytes (an
  `__int128` bit-field) is aligned when it starts an eightbyte, so
  `union { unsigned __int128 a : 65; }` is INTEGER, INTEGER.
- Zero-size things *(GCC)*: a zero-length array counts in the eightbyte it falls *strictly
  inside*, and not at all on an eightbyte boundary. Its element type is classified at the
  array's offset (on the argument's grid, with cleanup); what counts is MEMORY if that is
  MEMORY, and otherwise the class of the element's first eightbyte, the one the array is in.
  So `struct { float a; struct { float f[2]; int i; } z[0]; float b; }` is SSE (the element's
  INTEGER second eightbyte doesn't count), while `struct { float a; float z[0][4]; float b; }`
  is MEMORY (a `float[4]` at byte 4 spans three eightbytes). Elements of size 0 all count:
`struct { float a; int z[3][0]; float b; }` is INTEGER. A zero-width
  bit-field of a structure is ignored (GCC 11 counted it as INTEGER like a zero-length array;
  GCC 12 changed this). In a union, a zero-width bit-field makes the first eightbyte INTEGER. A
  zero-length array whose element would span more than two eightbytes from its offset makes
  its structure MEMORY.
- Size-0 aggregates have no eightbytes: they take no register and no stack.
- An aggregate of more than eight eightbytes is MEMORY before its members are looked at, so
  classifying a large buffer structure costs nothing. An array of size-0 elements contributes
  its first element's classes once, however long it is.

### GCC-compatibility rules (`GccRule`)

The layout of some signatures depends on more than the psABI: on rules taken from GCC where
the psABI doesn't determine the result (or, once, contradicts it), or on constructs that
Clang passes differently from GCC. `CallLayout.gccRules` lists the rules a signature's return
type and arguments may hit (it over-approximates: a rule is listed when its construct is
present), and `CallLayout.gccOnly` says whether there is any. A consumer that must
interoperate with code from other compilers can warn about or reject those signatures.

| Tag | Rule | Versus the psABI and Clang |
|---|---|---|
| `arrayElementAlignment` | array elements are classified as the first; listed for arrays of at least two elements whose size isn't a multiple of their scalars' or aggregates' alignment | contradicts the psABI: `struct W { struct __attribute__((packed)) { int x; char c; } p[2]; }` has its second `x` at byte 5, so the psABI (and Clang) say MEMORY; GCC passes it in `%rdi`, `%rsi` |
| `misalignedAggregate` | a nested aggregate at an offset that isn't a multiple of its alignment (in a packed structure) is classified by its members | Clang: MEMORY. A packed `struct { char c; struct __attribute__((aligned(8))) { char b[8]; } a; }` is INTEGER, INTEGER for GCC |
| `unnamedBitfield` | unnamed bit-fields of nonzero width count as INTEGER | Clang ignores them: `struct { float f; int : 1; }` is INTEGER for GCC, SSE for Clang |
| `zeroLengthArray` | zero-length arrays, as above | GNU extension |
| `zeroWidthBitfield` | zero-width bit-fields: ignored in structures, INTEGER first eightbyte in unions | silent; GCC 11 differs for structures |
| `unionBitfield` | the misalignment rule for bit-fields of unions | silent |
| `emptyAggregate` | size-0 aggregates take no register and no stack | GNU extension |
| `flexibleArrayMember` | flexible array members are ignored | Clang passes some such structures differently: `struct { int i; double d[]; }` |
| `unionOverAlignedMember` | a union with a member (at any depth) whose alignment comes from an `aligned` attribute, or an `aligned` typedef or its own `_Alignas` raising its alignment above its scalars' (`Member.field`'s and `Member.flexible`'s `align` and `alignAs`, checked at every depth) | Clang passes only that member's bytes: `union { struct __attribute__((aligned(16))) { float f; } a; float p[3]; }` comes back from Clang with only `p[0]` in `%xmm0` |
| `unionPaddingOverlap` | a union (at any depth, of at most 16 bytes) with a member that has padding, a byte inside the member holding none of its data, where another member has data; the data of a member is the value bytes of its scalars (not the 6 padding bytes of a `long double`) and its named bit-fields | Clang passes, in an SSE eightbyte, only the data of one member, losing the bytes of the others that lie in its padding: `union { struct { float f; double d; } a; float p[4]; }` comes back from Clang 15 with only `p[0]` in `%xmm0`, not `p[1]` (in `a`'s padding), and likewise for `p[3]` with `struct { double d; float f; }`. Listed only when such a byte is in an SSE eightbyte of an argument or return value passed in registers: Clang passes INTEGER eightbytes whole, and both compilers copy a union passed in memory |
| `int128OnStack` | an `__int128` argument on the stack while one INTEGER register is left (counting a hidden return pointer), or in a slot padded to be 16-aligned | Clang doesn't give later INTEGER arguments that register (the psABI does): `f(5 × long, __int128, long)` passes the last `long` in `%r9` for GCC, on the stack for Clang 18 (Clang 15 passes the low half of the `__int128` in `%r9`). Clang 15 aligns the slot to 8: `f(6 × long, int, __int128)` has the `__int128` at 16 for GCC, at 8 for Clang 15. Otherwise, as in `f(6 × long, __int128, long)`, they agree |
| `float128InAggregate` | an aggregate containing a `_Float128` | Clang merges its SSEUP with other members' classes differently: a packed `union { __float128 q; struct { float f; double d; } s[1]; }` takes two SSE registers with GCC, one with Clang 18; Clang 15 also differs on `struct { __float128 q; }` |
| `float128VarArg` | an unnamed `_Float128` argument passed in an SSE register | Clang 15's `va_arg(ap, __float128)` reads the overflow area rather than the register save area, so a Clang-compiled variadic callee reads the wrong bytes; GCC follows the psABI (SSE, SSEUP). Found by `tests/calls-harness.sh clang` once `unionPaddingOverlap` stopped hiding the signature |
| `float128SseCount` | a `_Float128` argument in an SSE register before an argument needing two or more registers whose register-fit decision would change if that register weren't counted | Clang 15 doesn't count it when deciding whether a later aggregate fits: for `f(__float128, 6 × double, struct { double a, b; }, double)` GCC passes the struct on the stack and the last `double` in `%xmm7`, Clang 15 doesn't (confirmed by a mixed-compiler probe; Codex's example used the `unionPaddingOverlap` union). The same probe differs for `struct { long; double }`, `struct { float × 4 }` and `_Complex double`, and agrees for single-register arguments (`double`, `struct { double }`, `__float128`) |

The Clang rows were found with `tests/calls-harness.sh clang` and Clang 18 (below). Clang 15
also differs on `__int128` and `__float128` through `va_arg`; those are not tagged.

## Calls (`classify`)

`Signature` is the core's (`VerifiedAsm.Call.Types`), shared with AAPCS64:

```lean
structure Signature where
  ret : Option CType            -- none: void
  params : List CType           -- after the caller's argument promotions
  variadic : Bool := false

def classify (sig : Signature) (varArgs : List CType := []) : CallLayout
```

`varArgs` are the unnamed arguments of a call to a variadic function. For the callee side of
a variadic function (for `va_start`), pass none.

`CallLayout`:

- `retClasses`, and `ret : RetLoc`: `void`, `memory`, or `regs pieces`.
  - `memory`: the caller passes the address of the result in `%rdi` as a hidden first
    argument (so the arguments start at `%rsi`), and the callee returns it in `%rax`.
  - Otherwise INTEGER eightbytes return in `%rax` then `%rdx`, SSE in `%xmm0` then `%xmm1`
    (an SSEUP in the same register as the SSE before it), X87 with X87UP in `%st0`, and
    `_Complex long double` in `%st0` (real) and `%st1` (imaginary).
- `args : List ArgInfo`, named then unnamed, each with its `ty`, `classes` and
  `loc : ArgLoc`, which is `regs pieces` or `stack offset`.
- A `Piece` is `{ loc, offset, size }`: bytes `[offset, offset + size)` of the value are in
  the low bytes of register `loc` (`gpr r`, `xmm i`, or `st i`, an x87 register holding the
  10-byte value). A size-0 argument is `regs []`.
- `stack offset` is `offset(%rsp)` when the `call` executes, i.e. `CFA + offset` in the callee.
  Each slot is aligned to `slotAlign ty` (8, or the type's alignment if larger) and is the
  type's size rounded up to 8.
- `gpUsed`, `sseUsed`: INTEGER registers (including a hidden return pointer) and SSE registers
  taken. `stackSize`: bytes of stack arguments (a multiple of 8). `stackAlign`: the alignment
  `%rsp` needs at the `call`: 16, or more with over-aligned stack arguments (GCC aligns them to
  their full alignment).
- `al`: for a variadic signature, the value to put in `%al` (the number of vector registers
  used, which the psABI requires to be an upper bound, at most 8); `none` otherwise.
- `gccRules`, `gccOnly`: the GCC-compatibility rules the signature may hit (above).

Assignment is left to right. An argument goes in registers only if all of its eightbytes are
INTEGER, SSE, SSEUP or NO_CLASS and enough registers remain for all of them; otherwise it goes
on the stack *whole*, and the registers stay available for later arguments (so `f(5 × long,
__int128, long)` passes the `__int128` on the stack and the last `long` in `%r9`). MEMORY, X87,
X87UP and COMPLEX_X87 arguments always go on the stack.

### Proved properties (`Call.Properties`)

For every signature and every list of unnamed arguments:

- `classify_gpRegs`: the INTEGER argument registers used (`CallLayout.gpRegs`, the hidden
  return pointer's `%rdi` first) are exactly the first `gpUsed` of `%rdi, %rsi, %rdx, %rcx,
  %r8, %r9`, and `gpUsed ≤ 6`; hence `gpRegs_nodup`, no register assigned twice.
- `classify_xmmRegs`, `xmmRegs_nodup`: the SSE registers are exactly `%xmm0`–`%xmm(sseUsed-1)`,
  `sseUsed ≤ 8`, none twice.
- `stack_aligned`: every stack slot is a multiple of its argument's `slotAlign` and of 8.
- `stackSlots_disjoint`, `stackSlots_bounded`: stack slots are in argument order, don't overlap
  and lie in `[0, stackSize)`.
- `al_eq`, `al_none`: a variadic call's `%al` is the number of SSE registers used (≤ 8); a
  non-variadic call has none.
- `sret_rdi`: with a hidden return pointer, `%rdi` carries it.

## Variadic functions (`Call.Varargs`)

The register save area is 176 bytes: `%rdi, %rsi, %rdx, %rcx, %r8, %r9` at offsets
`gpSlot i = 8i`, then `%xmm0`–`%xmm7` at `xmmSlot i = 48 + 16i`. A `va_list` is 24 bytes,
8-aligned: `gp_offset` (u32) at 0, `fp_offset` (u32) at 4, `overflow_arg_area` at 8,
`reg_save_area` at 16.

`Start.ofSignature sig : Except String Start` computes the initial state from the
classification of the named parameters (it never fails on x86-64, `Start.ofSignature_ok`; the
`Except` is the shape AArch64's shares): `gpOffset = 8 × gpUsed` (a hidden return pointer
counts), `fpOffset = 48 + 16 × sseUsed`, and `overflowOffset = stackSize`, the first unnamed
stack argument being at `CFA + overflowOffset` (`va_arg` aligns it further for 16-byte types).
Seven and eight named `long`s both give `gpOffset = 48`, but `overflowOffset` 8 and 16.

- `Varargs.spill s save skip : Program` (Kraken's directive list `_root_.Program`, not the
  sectioned `X86Asm.Program`) is the prologue: `movq` of each INTEGER argument
  register not taken by named parameters to its slot, then, unless `%al` is zero
  (`testb %al, %al; je skip`), `movaps` of each SSE argument register not taken by named
  parameters. Named registers aren't stored, since `va_arg` never reads their slots. It must
  run before anything changes the argument registers or `%al`; `save` must be 16-byte aligned;
  `skip` must be a fresh label. Writes only the save area; clobbers the flags.
- `Varargs.start s ops : Program` (also `_root_.Program`) is `va_start`: two `movl` of the offsets and two
  `lea`/`movq` pairs for the pointers. `ops : StartOps` holds the `va_list` address `va`, the
  save area `save`, the CFA `cfa` (the address just above the return address, `16(%rbp)` with
  a frame pointer) and a `scratch` register, with proofs that `scratch` is neither the base of
  `va` nor of `save` (it is written before they are last used) nor `%rsp`; it may be the base
  of `cfa`. `StartOps.check va save cfa scratch : Except String StartOps` is the checked
  constructor; with literal registers, `by decide` gives the proofs. Writes only the 24 bytes
  at `va`; clobbers `scratch` (`StartOps.clobbers`, as on AArch64). Each use initialises its
  own `va_list`, so repeated `va_start`s are independent.

Their contracts are proved in milestone 8.

**Unwind information.** The variadic functions of the x86-64 harness build their own frame
without CFI, so the unwind part of the milestone-5 acceptance test (checking the intermediate
unwind rows) is not covered on x86-64. AArch64's calls harness builds every generated function
with `Frame.function` and checks its unwind rows ("The AAPCS64 calls and varargs harness").

## Harness (`tests/calls-harness.sh`)

`[CC=gcc-13] tests/calls-harness.sh [quick|long] [SEED]` generates boundary cases and random
signatures with `lake exe calls-harness` (deterministic for a seed), compiles them with
`$CC -O2` (default `gcc`, which must be GCC 12 or later) and runs them. Quick mode (CI):
358 signatures and 163 variadic functions; long mode (nightly, several seeds): about 4000 and
2000. Random types nest structures, unions, arrays (including
zero-length and two-dimensional ones, zero-length in either dimension), bit-fields (named, unnamed, zero-width), flexible array members, `packed` and
`aligned(16|32)`, and every scalar type. Every type's layout is asserted against GCC.

- **A, GCC calls the prediction.** A C caller calls a recording stub (`tests/calls/stubs.S`)
  through a pointer of the signature's type. Each argument eightbyte must be in the predicted
  register or stack slot, `%al` must equal the prediction, `%rsp` must have `stackAlign`, and
  the return value, which the stub builds from the predicted locations, must arrive intact.
  The reported `stackAlign` must also equal 16 or the largest `_Alignof` (from GCC) of the
  stack arguments, and, for the over-aligned boundary cases, a value written in the test.
- **B, the prediction calls GCC.** A trampoline loads the predicted registers, `%al` and stack
  slots, sets `%rsp` to exactly the predicted `stackAlign` (a multiple of it, not of twice
  it), and calls a GCC-compiled function of the signature, which checks each parameter (and
  reads the unnamed ones with `va_arg`). The result must be in the predicted locations, or,
  for MEMORY, in the buffer passed in `%rdi` with `%rax` returning its address.
- **C, varargs.** A variadic function written in assembly (printed by `Kraken.X64.toATT`
  from Kraken instructions) runs `Varargs.spill` and two `Varargs.start`, then passes both
  `va_list`s to GCC-compiled code that reads every unnamed argument with `va_arg` from the
  first, from the second and from a `va_copy` of it. Some of these functions return a MEMORY
  structure, so the hidden pointer is among the named registers: the function passes the
  pointer it received in `%rdi` to the checking code, which writes a known value through it,
  and returns it in `%rax`. The GCC-compiled caller calls it through `vcall`
  (`tests/calls/stubs.S`), which records `%rdi` at the call and `%rax` at the return, and
  checks both that `%rax` is the pointer passed and that the value arrived.
- Fixed cases combine a register-passed mixed INTEGER/SSE aggregate, a hidden return pointer
  and an argument spilled to the stack, in all three directions (with and without varargs).
- Only meaningful bits are compared: padding, unnamed bit-fields and the padding of
  `long double` are masked out.
- Quick mode first runs a mutated prediction (`--mutate`: `%r8`/`%r9` and the SSE registers
  permuted, stack slots moved, `%al` off by one) and fails unless all three directions detect
  it.

`tests/calls-harness.sh clang [SEED]` (with `CC` naming a Clang, default `clang`) is a
discovery tool for GCC/Clang differences, not part of CI: it keeps only the signatures with
`gccOnly` false and runs the same checks with Clang compiling the C side. Any failure is an
unflagged difference. With Clang 18 over seeds 1 to 4 (about 28000 checks each), after the
tags above, it passes. With Clang 15 the only failures left are the untagged `va_arg` of
`__int128` and `__float128` (above).

`CALLS_HARNESS_DIR=dir` (a new or empty directory; the harness refuses any other) keeps the
generated files (each test has its prediction as a comment)
and `CALLS_TRACE=1 dir/harness` prints each test's name before it runs.

**Results.** With GCC 13 and GCC 15, quick mode (about 6200 checks) and long mode (about
70000 checks per seed) pass with no mismatch over many seeds, and the mutated prediction is
caught in all three directions. The rules marked
*(GCC)* above were each found as a harness mismatch, then confirmed and pinned down with small
GCC experiments, and are now unit tests in `tests/CallTests.lean`.

**A GCC bug.** GCC 11 and 13 at `-O2` (not GCC 15) fault in `va_arg` of a 16-byte-aligned aggregate passed in
INTEGER registers: it copies it from the register save area with a `movdqa` at an address that
is 8 modulo 16. This happens even with a GCC-compiled caller:

```c
#include <stdarg.h>
union U { float f; float a[3]; __int128 i; };
struct S { union U u; };
__attribute__((noipa)) long f(int n, ...) {
  va_list ap; va_start(ap, n); struct S s = va_arg(ap, struct S); va_end(ap);
  return (long)s.u.i;
}
int main(void) { struct S s = { 0 }; return f(1, s); }   /* SIGSEGV with gcc -O2 */
```

So the generator doesn't pass such aggregates as unnamed arguments. `__int128` is unaffected.
GCC 11 also crashes (an internal compiler error) passing some structures of size 0 with a
flexible array member, so the generator avoids those.

## AAPCS64 calls

`AArch64Asm.Call.classify sig varArgs : Except Unsupported CallLayout` applies AAPCS64's
parameter-passing rules (stages B and C of "Parameter passing rules", and "Result return") as
GCC implements them on Linux, for integer, pointer and non-HFA composite arguments and results
(milestone 17). It follows the ABI's order: stage B classifies each type after layout
(`marshal`), and stage C assigns registers and stack (`placeArg`). It imports only
`VerifiedAsm.Call.Types`. The rules are fixed by GCC's probe tables (above, "AAPCS64 layout",
"The probe tables"): where a rule stated here and a row disagree, the row wins.

**Refusals** (`Unsupported`). Milestone 17 has no floating point. `classify` refuses a
signature with a floating-point argument or result (`float`, `double`, `long double`, which is
`.float128` on AArch64, and the complex types) or a homogeneous floating-point aggregate, with
`.error .fp`, until milestone 18; and one with an x87 type (`.longDouble`,
`.complexLongDouble`, which AAPCS64 does not have) with `.error .x87`.

**Homogeneous aggregates** (`isHomogeneous`). An HFA is a composite of one to four uniquely
addressable members of one floating-point base type (`float`, `double` or `long double`; a
complex member counts as two of its base type) whose size is the member count times the base
type's size. GCC's classification decides the zero-size cases:
- a zero-width bit-field and an empty member are skipped: `{float a; int : 0; float b;}` and
  `{float a; struct {} e; float b;}` are HFAs *(GCC 12.1 for the first,
  `A64GccRule.hfaZeroWidth`)*; but in a union a zero-width bit-field breaks one, as every
  bit-field does: `union {int : 0; double d;}` is passed in `x0`, while `union {struct {} e;
  float f;}` is an HFA (found by the calls harness's GCC oracle);
- a zero-length array and a flexible array member break one: `{float f; float z[0];}` and
  `{float f; float z[];}` are passed in `x0`, although `{float f;}` is an HFA;
- an `aligned` attribute on the aggregate as a whole keeps it an HFA only if it adds no padding:
  `struct __attribute__((aligned(8))) {float a, b;}` is one (8 bytes), `{float a, b;}
  aligned(16)`, `{double a;} aligned(16)` and `{float a; long : 0; float b;}` (16 bytes) are
  not, and are passed in `x` registers;
- in a union, alternatives that occupy the same bytes count once (`union {float a; float b[2];}`
  has two members, a union of two `float[3]` three), and each alternative must itself have no
  padding: a union of `double[2]` and `{double a; _Alignas(16) double b; double c;}` is not an
  HFA. `union {double; float[2]}` and `union {float; int}` are not.

`CType` has no short vector types, so no homogeneous short-vector aggregate arises. The detection
is bounded: a type over 64 bytes is not a candidate, a candidate with more than four distinct
member offsets is given up as soon as it has them (an array of more than four elements with
members is not one), and an array whose element has no members (GNU empty structs) is not
expanded, so `struct { float s[100000]; }` is classified (by reference) without enumerating
its elements.

**Stage B** (`marshal`), in this order:
1. A type containing an x87 type anywhere, a zero-length or flexible array's element type
   included, is refused (`.x87`): a zero-length array of `.longDouble` is refused, not
   passed nowhere.
2. A type of size 0 (a GNU empty struct, also `aligned(16)`, a zero-length array, a struct of only
   zero-width bit-fields and a flexible member) is passed nowhere (`.none`): no register, no
   stack slot, and neither NGRN nor NSAA moves or is rounded. Size-0 types are GNU
   extensions in C, and this is GCC's rule for them *(GCC, `A64GccRule.emptyNoSlot`)*. A composite of size 16 with a
   zero-length 16-aligned tail, such as `{long; __int128 z[0]}`, is not size 0.
3. A floating-point scalar or an HFA is refused.
4. A composite over 16 bytes is passed by reference (B.4): the caller makes a copy, listed in
   `CallLayout.byRefCopies`, and passes its address as an 8-byte integer argument.
5. Any other composite takes its size rounded up to 8 bytes, in doublewords (B.5), at alignment
   16 if its natural alignment (`CType.naturalAlign`) is above 8, else 8 (B.6). The alignment of
   the composite as a whole does not count: `{long a, b} aligned(16)` can start at an odd
   register, `{_Alignas(16) long a; long b}` cannot.
6. A scalar takes one doubleword, or two for `__int128`, marshalled at alignment 16 for
   `__int128` and 8 for every other supported scalar (`Marshalled.stackAlign`), so a `char` on
   the stack has an 8-aligned slot. A scalar has no alignment override, so an argument of an `aligned` typedef of a
   fundamental type (`long aligned(16)`, `__int128 aligned(8)`) passes as the type itself; the
   consumer passes the base scalar.

**Stage C** (`placeArg`), left to right, from NGRN = NSAA = 0; unnamed arguments follow the same
rules (`unnamed_eq`):
- an argument at alignment 16 first rounds NGRN up to even (C.10);
- an argument of `n` doublewords takes `x[NGRN]`…`x[NGRN+n-1]` if they all exist (C.9, C.11,
  C.12: `ArgLoc.regs`);
- otherwise it goes whole on the stack (`ArgLoc.stack`, an offset from `sp` at the call, that is
  from the callee's CFA) and NGRN becomes 8, so no later argument uses a register (C.13); its
  slot is at NSAA rounded up to its alignment, 8 or 16 (C.14), and takes `8n` bytes (C.15–C.17);
- a by-reference argument's pointer takes the next register or an 8-byte slot (`ArgLoc.ref`).

**Results** (`CallLayout.ret`). A result that would be passed in registers as a first argument
comes back in the same registers, `x0` or `x0`–`x1`; a composite over 16 bytes comes back in a
buffer the caller provides, whose address it passes in `x8` (`RetLoc.indirect`); `x8` is not an
argument register, so it takes no NGRN, and the probes show that GCC's callers do not rely on
`x0` afterwards. A size-0 result is returned nowhere.

**Narrow values.** The bits of a register or a stack slot above a narrow integer's value bits
(`valueBits`) are unspecified. Callers do not extend arguments, and callees extend them; callees
do not extend results, and callers extend them. `_Bool` has 8 value bits, not 1: GCC's callee
does `and x0, x0, 255`, so a caller must pass 0 or 1 in the whole low byte.

**`CallLayout`** has `args` (each `ArgInfo` with its type, `Marshalled` form and `ArgLoc`), `ret`,
`ngrn` and `stackSize` (NGRN and NSAA after the last argument, which `Varargs.start` needs for a
variadic function: classify its named parameters only), `nsrn` (0 in milestone 17),
`byRefCopies` and `gccRules`. `gpRegs` and `stackSlots` list the registers and slots used.

### GCC-compatibility rules (`A64GccRule`)

`CallLayout.gccRules` lists the rules (`gccRulesOf` of the result and argument types) where GCC
decides what AAPCS64 does not, or where GCC printed a `-Wpsabi` note that passing changed in a
GCC release. All of those releases predate GCC 13, the oldest supported, and GCC 13.3 and 15.2
pass every probed type alike; code compiled by an older GCC, or by another compiler, may
disagree there. The rules over-approximate (`CType` does not record packing), being reported
when their construct is present.

| Rule | Construct | GCC |
|---|---|---|
| `emptyNoSlot` | an argument or result of size 0, passed nowhere | GNU C |
| `bitfieldAlign` | a composite of at most 16 bytes with a bit-field and natural alignment 16 (`{__int128 a : 3}`, `{char a; __int128 : 1}`, `{long_a16 a : 3}`): an even register, a 16-aligned slot | 9.1 |
| `packedBitfield` | a composite of at most 16 bytes, natural alignment at most 8, with a nonzero-width bit-field of an 8- or 16-byte type whose declared alignment (an `aligned` typedef's included) it lacks, as only a packed one can (`packed {char a; __int128 b : 3; char c;}`, `packed {_Alignas(8) long a; long_a16 b : 3;}`): an 8-aligned slot | 13.1 |
| `hfaZeroWidth` | an HFA with a zero-width bit-field (refused until milestone 18) | 12.1 |

### Proved properties (`AArch64Asm.Call.Properties`)

For every signature and unnamed arguments that `classify` accepts:
- the general-purpose registers used are among `x0`–`x<ngrn - 1>`, in increasing order, with
  `ngrn ≤ 8`, so none is assigned twice (`classify_gpRegs`, `gpRegs_nodup`);
- an argument at alignment 16 passed in registers starts at an even register (`even_of_align16`);
- an argument is never split: in registers it has all its doublewords, consecutive, and on the
  stack one slot of all of them (`whole`);
- once an argument is on the stack no later one is in a register, and NGRN is 8 (`exhausted`);
- a size-0 argument is passed nowhere and leaves NGRN and NSAA unchanged (`zeroSize_nowhere`);
- stack slots are aligned to their argument's alignment and to 8, in increasing order, disjoint,
  within `[0, stackSize)`, and `stackSize` is a multiple of 8 (`stack_aligned`,
  `stackSlots_disjoint`, `stackSlots_bounded`, `stackSize_mod8`);
- an argument is passed by reference, and the result returned through `x8`, exactly when it is a
  composite of more than 16 bytes (`byRef_iff`, `ret_indirect_iff`);
- unnamed arguments are classified as named ones (`unnamed_eq`).

### The probe tables as assertions

`tests/A64AbiTsvTests.lean` (`lake test`, `passingFailures`) checks every passing row of every
committed probe table against `classify`; `tests/A64CallTests.lean` has the fixed cases, with
GCC's locations hard-coded.
- An `arg` row's item, `INDEX:TYPE` or `INDEX:TYPE:unnamed` (exactly the generator's, as
  `scripts/check-abi-tsv.py` checks), gives the case's signature, the types from `layoutTable`.
  Its value must be the location `classify` gives, in the probe's notation: registers, with
  `pad` for a doubleword none of whose bytes the probe's values set, `sp+N` or a run `sp+N..M`,
  `ref(xN)` or `ref(sp+N)`, `none` for size 0 (where `classify` must give `regs []`) and
  `nosig` for a type of nonzero size whose values set no byte. The bytes set are those of the
  generator's mask fields for the type (its named members, or the leaves or union alternatives
  it lists), which `c2lean.py` carries into `layoutTable` as member and element index paths
  (`dataMask`). A case `classify` refuses is checked argument by
  argument: an argument refused as FP must have a row entirely in FP registers (`fp(qN:K,…)` or
  `qN,…`, not a mixed one such as `q0,x1`), and the others must be where `classify` puts them without the FP
  arguments (AAPCS64 places those with NSRN, apart from NGRN and NSAA, and every probed FP
  argument is in a register).
- A `ret` row is the location of `T f(void)`'s result (`x0`, `x0,x1`, a run in the `x8` buffer
  such as `mem(x8)+0..16`, `none`), or an FP-register row for a refused type.
- A `callee` or `retcaller` row must be `ok` (or listed in `unresolved.tsv`): GCC's compiled
  callee read every argument, and its caller the result, from the locations of the rows, which
  are `classify`'s.
- A `psabi` row is a note GCC printed for a case, which must be `note: parameter passing for
  argument of type ‘T’ changed in GCC V` (`noteRule`): its release `V` names an `A64GccRule`
  that `gccRulesOf` must report for the type `t_NAME` it names, or, only when `T` is
  `struct <anonymous>` or `union <anonymous>`, for a type of the case. Any other note fails.
- An `asm` row is a function of `narrowcall.c` (`narrowTable`, which the script checks against
  the file). The value of a register is traced to the instruction that produced it
  (`producerRev`), through register copies: one that computes or loads it without extending
  it, or one that extends it (an extension instruction, an extending load such as `ldrsb` or
  `ldrb`, or a `w` copy of a value produced at `x` width). Any other producer, a call's
  clobber or a base writeback among them, fails the row. For a call, each narrow argument's
  register is not extended before the call, and each stack argument's slot is last stored
  before the call with exactly its size at its `classify` offset (no later store overlaps it).
  The stores counted are those after the last write to `sp`, pre- and post-indexed writebacks
  included, and any store among them not at `[sp, N]` fails the row, since it could be into a
  slot. For a callee, the first instruction to touch each narrow register argument reads it
  and extends it from exactly its value bits (`_Bool`'s 8) to 64 bits (a signed extension
  writes an `x` register), and a callee that returns the argument as a `long` returns that
  extension; each stack argument is loaded with exactly its size. A narrow result is neither
  extended nor produced by an unrecognised instruction.

- A `va` row is a fact about the `va_list` after GCC's callee's `va_start` (`vaFailures`), for a
  case whose named parameters are those of its `arg` rows. `__stack-E`, `__gr_offs`,
  `__gr_top%16` and `__vr_top%16` must be the model's ("AAPCS64 variadic functions"):
  `FrameConfig.ofSignature` of the named parameters over a `noRecord`, a `onePush`, a `twoStep`
  and a `realigned` frame (`vaFrames`), `Geometry.vaOps` for a `va_list` in a slot, and the fields
  evaluated in the body for two entry `sp`s. `__vr_offs` must be the model's 0 for the callees
  built with `-mgeneral-regs-only` (`va.gro.…`), and −128 (the eight `q` registers' save area,
  milestone 18) for the others.

All 19034 `arg`, 598 `ret`, 3006 `callee`, 598 `retcaller`, 324 `psabi`, 60 `asm` and 3025 `va`
rows of the three tables pass.

### AAPCS64 variadic functions

`AArch64Asm/Call/Varargs.lean` has `va_start` for AAPCS64 ("Variable argument lists"), with the
entry points of x86-64's `Call.Varargs` (above) and a pair of scratch registers. A `va_list` is
32 bytes, 8-aligned: `__stack` at 0, `__gr_top` at 8, `__vr_top` at 16, `__gr_offs` (an `int`)
at 24 and `__vr_offs` at 28 (`VaList`).

- `Varargs.Start.ofSignature sig : Except String Start` classifies the named parameters once
  (`classify`, without the result: an indirect result's `x8` takes no NGRN), giving NGRN and
  the named stack size (`Start`, `AArch64Asm/Call/Start.lean`). It refuses an FP or HFA named
  parameter (milestone 18) and an x87 one. `Frame.FrameConfig.ofSignature sig cfg` stores it as
  `cfg.start` for a variadic signature (`none` otherwise), which sizes the prologue's
  general-purpose save area, `x_NGRN`–`x7` in the `G = 8 × (8 − NGRN)` bytes below the CFA;
  `Geometry.vaOps` takes the `Start` from there.
- `Varargs.Addr` is a base (`sp` or an `x` register) and an `Int` displacement.
  `Varargs.StartOps.check va save cfa scratch` makes `Varargs.start`'s operands: the `va_list`'s address,
  the save area's start, the CFA and a `Scratch`, a value register `S` and an address register
  `T`, distinct, in `x9`–`x17`, and neither the base of `va`, `save` or `cfa`. `Geometry.vaOps g va
  scratch : Except String (VaStart g)` gives a variadic frame's `Start` (`g.start`) and the
  operands from its `Geometry`, with proofs that the `Start`, the save area and the CFA are
  `g`'s, so `va_start` cannot be given a `Start` other than the one the prologue's save area is
  sized by (`VaStart.start_unique`). The CFA is `x29 + fpToCfa`
  with a frame pointer and `sp + N` without one (there is no realignment then), and the save
  area starts `G` below it, both valid in the body. `Geometry.slotAddr g i` is slot `i`,
  read from the geometry's tables: `sp`-relative, except a dynamic frame's slot that is not an
  outgoing-argument slot (by its purpose), which is `x29`-relative, since its body moves `sp`
  (AArch64, milestone 21); for a `va_list` it must be a local slot
  of at least 32 bytes and alignment 8, which `areas_disjoint` keeps apart from the rest of the
  frame. Compute `geometry cfg` once and resolve every slot and `va_list` from it;
  `Frame.vaOps c` and `Frame.slotAddr c` are the one-lookup wrappers for a checked frame.
- `Frame.vaStart v : Code` is `va_start` for a frame's `VaStart`: `Varargs.start v.start v.ops`.
  `Varargs.start s o : Kraken.AArch64.Program` (x86-64's shape: Kraken's directive list, the
  same type as `Code`, not the sectioned `AArch64Asm.Program`) is the raw form, for operands not
  from a frame: nothing checks `s` against `o.save`. It stores `__stack = cfa + stackOffset`, `__gr_top = save + G` (the
  CFA), `__vr_top = __gr_top − alignUp(G, 16)`, `__gr_offs = −G` (`movn`, or `movz` for 0) and
  `__vr_offs = 0` (`str wzr`). Milestone 17 saves no FP/SIMD registers, as GCC with
  `-mgeneral-regs-only`, so `va_arg` never reads `__vr_top`; its value is GCC's, not one the ABI
  requires. Each value is computed in `S` in the classes of `Frame.Adjust` (one `add`/`sub`
  immediate, a shifted one and a second, or `movz`/`movk S` and `add`/`sub S, base, S, uxtx`).
  The stores use `va`'s base and displacement when it is a multiple of 8 in `[0, 16352]`
  (`Addr.direct`: the 32-bit stores need multiples of 4 up to 16380); otherwise `T` is set to
  the `va_list`'s address first. `StartOps.clobbers o` is `S`, and `T` when used; the flags are
  not written.

Proved (`AArch64Asm.Varargs`): `grOffs_eq` and `stackOffset_eq` (the `Start` is the
classification's NGRN, at most 8, and NSAA, a multiple of 8), `ofSignature_start`
(`FrameConfig.ofSignature` stores it and passes `FrameConfig.check`'s NGRN and named-stack
conditions), `gpArea_end_aligned`, `vaList_offs`, and for a frame's `VaStart` in every shape:
`VaStart.cursor_eq_save` (`G = 8 × (8 − NGRN)` for the `VaStart`'s own NGRN, and the cursor
`__gr_top + __gr_offs` is the save area's start), and, evaluated in the body of a frame entered with `sp = E`: `grTop_eq_cfa` (the CFA operand
and `__gr_top` are `E`, `__stack` is `E + stackOffset`) and `vrTop_eq` (`__vr_top = E −
alignUp(G, 16)`). `direct_offsets` and `direct_iff` give the stores' offsets. That the code
stores these values is `StartContract`, proved in milestone 19 (`start_correct`, and in a frame
`frameStart_correct`; `docs/ASM-aarch64.md`, "Frame and call proofs"); `tests/A64VarargsTests.lean` pins the code and the
values for the plan's cases, and the probe tables' `va` rows are checked against the model.

### The AAPCS64 calls and varargs harness

`tests/aarch64/calls-harness.sh [quick|long] [SEED...]` (CI step "AArch64: calls and varargs
harness": quick mode, seeds 1 and 2, on the arm job; five seeds of 2000 nightly with Ubuntu's
AArch64 cross toolchain under QEMU) is the milestone-17 acceptance test. `lake exe
a64-calls-harness DIR SEED COUNT` (`tests/A64CallsHarness.lean`) generates random signatures
(150 in quick mode, 2000 in long mode), the boundary ones and the acceptance ones, the C side
is compiled with the `gcc` on PATH (GCC 13 or later), and the result runs
under `${LXA_EXEC:-}` with `tests/aarch64/calls/{stubs.S,harness.c,harness.h}`. Every generated
function is a `Frame.function`, and `check_cfi.py` ("Frames on AArch64", `docs/ASM-aarch64.md`)
checks every unwind row of every one, with each call's writable ranges (`gen.cfi`).

- **The types** are random `.aapcs64` layouts of integers, pointers, `_Bool`, `__int128`,
  bit-fields (of every unit, `__int128` and an over-aligned `long` typedef included; named,
  unnamed and zero-width), zero-length and flexible arrays, empty structures, `packed`,
  whole-aggregate and member alignment, and `float` and `double` members. Every layout is
  asserted against GCC (`sizeof`, `_Alignof`, `offsetof`, the bits of each named bit-field).
- **The oracle.** The classifier must refuse exactly the composites a GCC callee takes in FP
  lanes, and the candidates are found from the type (a floating-point member at any depth),
  not by the HFA detector under test. For each, `a64_oracle` (`harness.c`) replays the value
  into a GCC callee `void f(T, long)` from every location it can consume the value from as
  its first argument (none, FP lanes, general registers from `x0`, and by reference through a
  pointer in `x0`), with every other bit poisoned and the callee's
  entry `sp` checked, and the sentinel `long` must be recovered where the cursors put it;
  exactly one location must succeed. Size-0 candidates (`struct { float z[0]; }`) are replayed
  too, from the location none, which the sentinel confirms. For a candidate with no value byte
  (`struct { float z[0]; unsigned : 1; }`) the sentinel alone decides: exactly one advance of
  the general-purpose cursor must succeed, and it must be the classifier's (none means GCC
  uses no general-purpose register, which must be a refusal). This is a check of the cursor,
  not of the location: a by-reference pointer in `x0` and a one-register value both advance
  it by one. Each refusal is reported with
  GCC's location. The accepted candidates go into random signatures, and each fixed candidate
  the classifier accepts also runs in a fixed signature of its own, as a named and as an
  unnamed argument (`cand<j>` and `cand<j>v`).
- **A**, GCC calls a generated callee: `gen_a<k>`, from `FrameConfig.ofSignature`, stores each
  argument from its predicted location (a register, a stack slot through the CFA, or a
  by-reference pointer's copy) to a buffer the C side checks, and builds the result (through
  `x8`, kept in `x19` across the helper call of a non-leaf). **R**, the prediction-only variant:
  GCC calls the recording stub `a64_rec`, which returns an indirect result through the
  predicted register.
- **B**, a generated caller calls GCC: `gen_b<k>`, with an outgoing area, a slot for each
  by-reference copy and one for the `x8` buffer, calls a GCC function through `a64_bstub`, which
  records the registers and the stack area before any C runs. The GCC function checks every
  parameter, named ones directly and unnamed ones with `va_arg(ap, T)`, and, for each
  by-reference one, that the incoming pointer is its copy slot in `gen_b<k>`'s frame holding the
  value, not the original's address; the original is checked unchanged afterwards.
- **C**, GCC calls a generated variadic callee through a capturing stub: `gen_c<k>`, from
  `FrameConfig.ofSignature`, runs `Frame.vaStart` twice. Before any `va_arg`, both lists are
  checked against the captured entry registers and `sp` (`x_NGRN`–`x7` in the general-purpose
  save area, `__stack`, `__gr_offs` and `__vr_offs`); then GCC code reads every unnamed
  argument from each, and from a `va_copy` of the second. The last named parameter always has a
  type that default promotion leaves unchanged, as `va_start` requires.
- **The acceptance signatures** `acc`, `accV1` and `accV2` have a mixed integer and float
  composite in `x0`, an `__int128` at the odd NGRN 1 (rounded up to `x2`–`x3`), a 32-byte
  composite (three `long`s and a `char`) passed by reference in `x4` and a 24-byte result
  through `x8`; `acc` also has three `long`s in `x5`–`x7` and a named stack argument. `accV1`
  is variadic with a nonempty general-purpose save area (`x5`–`x7`) and unnamed arguments that
  overflow onto the stack; in `accV2` the named parameters take NGRN to 8 (`x1` skipped) and
  put one argument on the stack (`stackOffset = 8`), followed by unnamed stack arguments.
  The generator checks with `classify` the properties the acceptance test needs: an `x8`
  result, a by-reference argument, a composite with a float member in general registers, a
  16-aligned argument at an odd NGRN rounded up to the next pair, and the stack conditions of
  each (a named stack argument; an unnamed overflow with a nonempty save area; NGRN 8 with
  a named stack argument and an unnamed overflow). HFAs
  wait for milestone 18.
- **The predictions** are the public `classify`'s result on the real signature, variadic with
  its unnamed suffix; the harness builds a layout of its own only for the mutations that
  change it.
- **Common checks:** A, R and B run for every signature, C for the variadic ones. Narrow
  values have exactly their unspecified bits poisoned (for `_Bool`, bits 8–63) in B and in the
  oracle; `sp`'s alignment is checked at every stub and GCC-side entry (QEMU never faults on a
  misaligned `sp`, so nothing is skipped under QEMU); in a non-leaf A case, the generated
  callee calls the helper `a64_helper`, from which `_Unwind_Backtrace` must pass through the
  generated function.
- **Mutations.** Quick mode first runs every mutation of `a64-calls-harness --mutate`, and each
  must be caught in every direction it affects: `swap67` (`x6`/`x7` swapped), `stackMove`,
  `noPair` (no even-pair rounding), `grOffs` (`__gr_offs` off by 8), `x8ToX0`, `naturalAlign`
  (the alignment for the natural alignment), `emptySlot`, `hfaDropZero`, `hfaCountZero`,
  `hfaUnpadded` (three wrong HFA detectors), `noCopy` (a by-reference argument passed as the
  original's address, named and unnamed), `spSkew` (`sp` 8 bytes low on the paths it instruments:
  the generated functions' calls, through the skew stubs `a64_skew_<target>`, to `a64_helper`
  and `a64_bstub`; the entry of the generated variadic callee in C; and the oracle's replay.
  GCC's calls into `gen_a<k>`, `gen_b<k>` and the recording stub are not skewed), `resX7` (only the indirect
  result's pointer moved, to `x7`), `saveX7` (`x7`'s word of the general-purpose save area
  overwritten after the prologue), `refusePadding` (float composites with no value byte
  refused) and `zwUnionSkew` (a union with a zero-width bit-field predicted one doubleword too
  large).

`check_cfi.py`'s options for calls: `--callee [FUNC:]SYM=BYTES[,OFF:LEN@LOC]...` gives a
callee's stack arguments and the ranges, relative to `sp` at the call, it may write (an `x8`
result buffer, a by-reference copy), for every function or only for FUNC. Each range is bound
to the argument location that points to it, `LOC`: `x0`–`x8`, or `s<k>` for the stack-argument
word at `sp + k`; `LEN` is what the callee may write through it. At such a call, each range's
location must hold its start, and every frame address passed in `x0`–`x8` or in a
stack-argument word must be the start of a range bound to that location, so a pointer
redirected to another range is caught. That reverse check sees only the values the
interpreter knows as CFA-relative and possibly below the CFA: an unknown value in `x0`–`x8`
or a stack-argument word is not taken for a frame address, so passing `check_cfi.py` does not
prove that every frame pointer passed has a declared range. Across the call, the tracked words a callee may write are
forgotten: those below `sp` plus its stack-argument bytes, those overlapping a range, and
those at or above the CFA; a call to a callee with no spec forgets every tracked word. The
checker has built-in specs for `frames_helper<n>` (`8n` bytes of stack arguments, no range)
and `__stack_chk_fail`, which the frames harness relies on, and takes the others from
`--callee`. In a realigned frame, where `sp` is known only as an
interval, the outgoing words, spills and reloads are tracked by their exact offset from `sp`,
so the same checks apply there. A pre-indexed access through the result pointer
(`str x1, [x8, #-8]!`) moves the tracked `x8`. `--result FUNC=BYTES` says that FUNC's `x8`
points at a result buffer outside its frame, and a store through it at a constant offset
inside the buffer forgets only the words above the CFA. `--names FILE` gives the exact set of
functions, and `--args-file FILE` reads options from a file.
`CALLS_HARNESS_DIR=dir` (empty or new) keeps the generated files.

## Not covered

- Vector types (`__m128`, `__m256`, …) are not `CType`s; this library has no packed SIMD
  code generation.
- The rest of this library doesn't operate on x87 values; `long double` is classified so that
  calls involving it are laid out correctly.
- C++ rules (non-trivial copy constructors, empty classes) don't apply to C.
- AAPCS64: floating-point arguments and results and HFAs (refused until milestone 18), the
  FP/SIMD save area and a nonzero `__vr_offs`, and an FP calls harness (milestone 18).
