/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.AArch64
public import AArch64Asm.Encode.Basic
public import VerifiedAsm.Program.CodeModel
public import VerifiedAsm.Fragment

/-!
# Code models on AArch64

The references of an AArch64 program to symbols (`Ref`: an instruction operand or a data word,
its symbol, whether it goes through the GOT, its field), and the code-model rules on each one
(`Check.refError?`), under the core's three code models (`CodeModel`: `nonPic`, `pie`, `pic`,
each with the small address-size model; tiny and large are out of scope). The
architecture-neutral parts (`SymInfo`, `Symbol.preemptible`, `Symbol.nullable`,
`Symbol.copyable`, `Symbol.canonicalPlt`) are in `VerifiedAsm.Program.CodeModel`; the
program-wide checker that applies these rules, with the layout facts, is
`AArch64Asm.Interface.checkCodeModel`, and the check of the emitted relocations is
`AArch64Asm.Link.Relocs`. The x86-64 counterpart is `X86Asm.Program.CodeModel`.

**Direct and indirect names.** A name is *indirect* (`SymInfo.pre`) when it is preemptible
under the code model (an undefined or common symbol of default visibility; under `pic` also a
defined global or weak one of default visibility) or nullable (an undefined weak symbol, of any
visibility, which may resolve to 0). A reference to an indirect name goes through its GOT slot
(`adrp Xd, :got:s` and `ldr Xt, [Xn, :got_lo12:s]`), is a `b`/`bl` (through the PLT; not to a
nullable name), or is an 8-byte absolute data word in an allocated, writable section, `.tdata`
included (a symbolic dynamic relocation; to a nullable name with no addend; under `nonPic`, to a name that may be a function, see
`functionWord`). On AArch64 every direct sequence (`adrp` and `:lo12:`) is
PC-relative, under every code model. A hidden undefined name that is not weak is direct: another
object of the link defines it. That it is not an `STT_GNU_IFUNC` symbol there, when the program
reaches it by a `PREL32`, `PREL64` or `ABS32` word or by `adrp` under `pie`, is a link
requirement (black box: `ld` refuses those forms against an `STT_GNU_IFUNC` symbol, and links
the others to the resolved function).

**The emitters** (`CodeModel.access`, `callAccess`, `Emit`, `CodeModel.dataAddr`, `dataLoad`,
`call`, `funcAddr`; into any `XReg`) produce the sequences the rules accept, under every code model
(the TLS emitters, `CodeModel.tlsModel` and `tlsAddr`, under the code models their model allows;
"Thread-local access" below and `AArch64Asm.Tls`):

| reference | indirect | direct |
|---|---|---|
| data or function address | `adrp Xd, :got:s; ldr Xd, [Xd, :got_lo12:s]` | `adrp Xd, s; add Xd, Xd, :lo12:s` |
| 64-bit data load (`s` present) | the GOT address, then `ldr Xd, [Xd]` | `adrp Xd, s; ldr Xd, [Xd, :lo12:s]`, or for an `s` not known 8-aligned the address, then `ldr Xd, [Xd]` |
| call | `bl s` (PLT); to a nullable name `adrp x16, :got:s; ldr x16, [x16, :got_lo12:s]; cbz x16, skip; blr x16; skip:` | `bl s` |

**The rules** (`Check.refError?`), from black-box GNU `ld` probes, 2.42, 2.45.1 and 2.46 alike
(`docs/ASM-aarch64.md`, "Code models on AArch64"):

* a GOT form names a symbol of global or weak binding (`gotLocal`): against a local one GNU `as`
  writes the relocation against the section symbol plus an offset, and `ld` drops the offset,
  so the slot would hold the section's start;
* no `b`/`bl` to a nullable name (`nullableBranch`), hidden ones included: `ld` turns it into a
  `nop` in a static link, and into a call through a PLT entry to address 0 otherwise;
* no direct reference (`adrp`, `:lo12:`, a data word other than the dynamic 8-byte one) to a
  nullable name (`nullableDirect`): `ld` resolves `adrp` and `PREL32` to a hidden undefined weak
  symbol to a nonzero address, even under `-pie` and `-shared`, and a `PREL32` word to a default
  one under `-pie`, without a diagnostic; the dynamic 8-byte word has no addend
  (`nullableAddend`: `ld` resolves it to `S + A`, so an absent name's word would hold `A`);
* no direct reference to a preemptible name (`preemptibleDirect`), except, under `nonPic`, one
  that relies on a copy relocation or a canonical PLT entry the program forces, opted in
  (`SymInfo.copyForced`, `SymInfo.cpltForced`). Under `-shared`, `ld` refuses only `adrp` and
  `PREL` in a read-only section to a preemptible definition, and links `:lo12:` alone and `PREL`
  in `.data` to the local definition, silently;
* `ABS32` not at all under `pie` and `pic` (`abs32Pic`), and to a name that may be in a shared
  library only by relying on a copy or canonical PLT entry another reference forces
  (`abs32Shared`: `ld` refuses it alone, and links it to the copy or the entry otherwise); under
  `pie` and `pic` an `ABS64` word is in a writable section (`textReloc`: otherwise a text
  relocation);
* under `nonPic`, an `ABS64` word in a writable section to an indirect name of default
  visibility not declared an object, which may be a shared library's function: `ld` resolves it
  to a canonical PLT entry when the reference or the library's symbol is `STT_FUNC` (an untyped
  reference to an untyped export stays a dynamic `ABS64`, the function's own address; black box,
  2.42, 2.45.1, 2.46), so it relies on the canonical-PLT contract (`functionWord`, without
  `--assume-canonical-plt`; the word itself forces the entry), and to an undefined weak one it
  gives a PLT entry that is not canonical, nonzero when the function is absent
  (`nullableFunctionWord`).

**Copy relocations and canonical PLT entries.** Under `nonPic`, with `--assume-copy-relocs`, a
direct reference may rely on `ld` copying an extern data object into the executable
(`Symbol.copyable`), and with `--assume-canonical-plt` on `ld` giving an extern function a
canonical PLT entry (`Symbol.canonicalPlt`), when the program forces it. AArch64's forcing rules
differ from x86-64's: a PC-relative reference alone forces either.

* `Check.forcesCopy`: from an allocated section (`.tdata` included), `adrp` and
  `PREL32`/`PREL64`, and `:lo12:` and `ABS64` in a read-only section; not a GOT form, nor
  `:lo12:` or `ABS64` in a writable section (`Check.copyExempt`: `ld` refuses the first alone
  and leaves the second a dynamic relocation). (`ABS32` forces nothing.)
* `Check.forcesCanonicalPlt`: from an allocated section (`.tdata` included), every reference
  other than a GOT form, a branch and `ABS32`, in a writable section or a read-only one.
* A reference from any section, `.tdata` and a non-allocated one included, may rely on what
  another reference forces.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm

open Kraken.AArch64
open Encode (RelocKind)

/-- The field of a reference. -/
inductive RefField where
  /-- An `adrp` target: `ADR_PREL_PG_HI21`, or `ADR_GOT_PAGE` through the GOT. -/
  | page
  /-- A `:lo12:` operand: of `add #imm` (`none`, `ADD_ABS_LO12_NC`), or the unsigned offset of a
  load, store or `prfm` of `2 ^ n` bytes (`some n`, `LDSTn_ABS_LO12_NC`; `LD64_GOT_LO12_NC`
  through the GOT). -/
  | lo12 (size : Option Nat)
  /-- A `b` (`JUMP26`) or `bl` (`call`, `CALL26`) target. -/
  | branch26 (call : Bool)
  /-- A `b.cond`, `cbz` or `cbnz` target (`CONDBR19`). -/
  | condbr19
  /-- A `tbz` or `tbnz` target (`TSTBR14`). -/
  | tstbr14
  /-- An `adr` target (`ADR_PREL_LO21`). -/
  | adr
  /-- A data word of `bytes` bytes, absolute (`ABS32`, `ABS64`) or relative to itself
  (`PREL32`, `PREL64`). -/
  | data (pcrel : Bool) (bytes : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A reference to a symbol that may need a relocation: the symbol, whether it goes through the
GOT (`:got:`, `:got_lo12:`), its field and its addend (`sym + addend`; 0 for the GOT forms). -/
structure Ref where
  sym : Kraken.Label
  got : Bool := false
  field : RefField
  addend : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- An instruction operand, rather than a data word. -/
def Ref.inCode (r : Ref) : Bool := !(r.field matches .data ..)

/-- The relocation kind of a reference, as the encoder and `as` emit it (`tests/A64LinkTests`
checks it against the encoder's fixups). -/
def Ref.kind? (r : Ref) : Option RelocKind :=
  match r.got, r.field with
  | true, .page => some .adrGotPage
  | true, .lo12 (some 3) => some .ld64GotLo12Nc
  | true, _ => none
  | false, .page => some .adrPrelPgHi21
  | false, .lo12 none => some .addAbsLo12Nc
  | false, .lo12 (some n) => some (RelocKind.ldstLo12 n)
  | false, .branch26 true => some .call26
  | false, .branch26 false => some .jump26
  | false, .condbr19 => some .condbr19
  | false, .tstbr14 => some .tstbr14
  | false, .adr => some .adrPrelLo21
  | false, .data false 8 => some .abs64
  | false, .data false 4 => some .abs32
  | false, .data true 8 => some .prel64
  | false, .data true 4 => some .prel32
  | false, .data .. => none

/-- The fields `as` can resolve itself, relative to the reference, within a section: the branches,
`adr` and the words relative to themselves. Not `adrp`, whose page depends on the final address. -/
def RefField.foldable : RefField → Bool
  | .branch26 _ | .condbr19 | .tstbr14 | .adr | .data true _ => true
  | _ => false

/-- `as` resolves a reference itself, with no relocation: a branch, `adr` or word relative to
itself to a label of its own section name (`as` concatenates the entries) that is not indirect,
not weak and, for an instruction, not a global symbol (`as` keeps a relocation against a global
or weak branch target; a data word `sym - .` it folds). -/
def Ref.resolvedByAs (r : Ref) (si : SymInfo) : Bool :=
  r.field.foldable && !r.got && si.here && !si.pre && !si.weak && !(r.inCode && si.global)

namespace AArch64

/-- The access size of an operation's `:lo12:` offset, as a power of two (`none` for `add`):
a load or store of an X register 8 bytes, of a W register 4, `ldrsw` 4, the byte forms 1,
the halfword forms 2, and `prfm` 8 (`LDST64_ABS_LO12_NC`, as GNU `as` emits it). -/
def opLo12Size {w} : Operation w → Option Nat
  | .LDR .. | .STR .. => some (if w = .W64 then 3 else 2)
  | .LDRSW .. => some 2
  | .LDRB .. | .STRB .. | .LDRSB .. => some 0
  | .LDRH .. | .STRH .. | .LDRSH .. => some 1
  | .PRFM .. => some 3
  | _ => none

/-- The field of an operation's branch or `adr` target. -/
def opBranchField {w} : Operation w → RefField
  | .B _ => .branch26 false
  | .BL _ => .branch26 true
  | .B_cond .. | .CBZ .. | .CBNZ .. => .condbr19
  | .TBZ .. | .TBNZ .. => .tstbr14
  | _ => .adr

/-- The references of an instruction: its `adrp` target, `:lo12:` operand, GOT form, or branch or
`adr` target, each a label plus addend (`labelAddend`; a literal displacement has none). -/
def instrRefList (i : Instr) : List Ref :=
  (instrConsts i).filterMap fun
    | (.adrp, .got_entry .got l) => some { sym := l, got := true, field := .page }
    | (.ldr64, .got_entry_lo12 .got l) => some { sym := l, got := true, field := .lo12 (some 3) }
    | (.adrp, .pg_hi21 x) | (.adrp, x) =>
      (labelAddend x).map fun (l, a) => { sym := l, field := .page, addend := a }
    | (.addLo12, .lo12 x) | (.lo12Imm, .lo12 x) | (.ldr64, .lo12 x) =>
      (labelAddend x).map fun (l, a) =>
        { sym := l, field := .lo12 (opLo12Size i.operation), addend := a }
    | (.branch, t) =>
      (labelAddend t).map fun (l, a) => { sym := l, field := opBranchField i.operation, addend := a }
    | _ => none

/-- The reference of a data word of `n` bytes, if it has one (by `wordShape`: `l + a` and
`l + a - .`; a difference of labels has none, `as` folds it). -/
def wordRef (n : Nat) (e : ConstExpr) : Option Ref :=
  match wordShape n e with
  | some (.abs l a) => some { sym := l, field := .data false n, addend := a }
  | some (.pcRel l a) => some { sym := l, field := .data true n, addend := a }
  | _ => none

end AArch64

/-! ## The rules -/

/-- Why the code model refuses a reference (see the module documentation). -/
inductive RefIssue where
  /-- A GOT form to a symbol of local binding. -/
  | gotLocal
  /-- A `b`/`bl` to a nullable name. -/
  | nullableBranch
  /-- A direct reference to a nullable name. -/
  | nullableDirect
  /-- A direct reference to a preemptible name that relies on nothing the program forces. -/
  | preemptibleDirect
  /-- An `ABS32` word to a name that may be in a shared library, which relies on no copy
  relocation or canonical PLT entry the program forces. -/
  | abs32Shared
  /-- An `ABS32` word under `pie` or `pic`. -/
  | abs32Pic
  /-- An `ABS64` word in a read-only section under `pie` or `pic`. -/
  | textReloc
  /-- Under `nonPic`, an `ABS64` word in a writable section to a preemptible name that may be a
  shared library's function (of default visibility, not declared an object), without
  `--assume-canonical-plt`: `ld` resolves it to a canonical PLT entry when the reference or the
  library's symbol is `STT_FUNC` (only an untyped reference to an untyped export stays a dynamic
  `ABS64`). -/
  | functionWord
  /-- Under `nonPic`, an `ABS64` word in a writable section to an undefined weak name of default
  visibility not declared an object: if a shared library defines it as a function, `ld`
  resolves the word to a PLT entry that is not canonical. -/
  | nullableFunctionWord
  /-- An `ABS64` word in a writable section to an undefined weak name with a nonzero addend: when
  the name is absent the word holds the addend, not 0 (`ld` resolves it to `S + A`). -/
  | nullableAddend
  deriving DecidableEq, Repr, Inhabited

namespace Check

/-- Whether the loader can apply a dynamic relocation in a section: allocated and writable. A
TLS section (`.tdata`) included: the relocation applies to the TLS template, before any thread
copies it (black box, 2.42, 2.45.1, 2.46: an `ABS64` word in `.tdata` to a name that is not a
TLS symbol links under `-pie -z text` and `-shared -z text` to a dynamic `ABS64` or `RELATIVE`
relocation, and each thread's copy holds the address). A plain reference to a TLS symbol is the
structural checker's (`plainTlsReference`), so here the section is where the word is stored,
never what it names. -/
def dynRelocOk (sec : SectionName) : Bool :=
  sec.flags.alloc && sec.flags.write

/-- The references that do not make `ld` copy an extern data object into a non-PIC executable:
the GOT forms; an `ABS64` word in a writable section, which stays a dynamic `ABS64`
relocation; and a `:lo12:` operand in a writable section, which `ld` refuses alone (black box,
2.42, 2.45.1, 2.46; `.tdata` and a writable code section alike). -/
def copyExempt (sec : SectionName) (r : Ref) : Bool :=
  r.got || ((r.field == .data false 8 || r.field matches .lo12 _) && sec.flags.write)

/-- Whether a reference in section `sec` makes `ld` resolve a copyable name into a non-PIC
executable (`Symbol.copyable`; for a shared library's object, with an `R_AARCH64_COPY`
relocation): from an allocated section (`.tdata` included), every reference that is not
`copyExempt`: `adrp` and `PREL32`/`PREL64` anywhere, and `:lo12:` and `ABS64` in a read-only
section (black box, 2.42, 2.45.1, 2.46, over every section kind; on x86-64 only references from
read-only sections do). `ABS32` forces nothing (`ld` refuses it alone), and a branch to a data
object is refused. -/
def forcesCopy (sec : SectionName) (r : Ref) : Bool :=
  sec.flags.alloc && !copyExempt sec r &&
    match r.field with
    | .page | .lo12 _ | .data true _ | .data false 8 => true
    | _ => false

/-- Whether a reference in section `sec` makes `ld` give a function of a shared library a
canonical PLT entry in a non-PIC executable (`Symbol.canonicalPlt`: the executable's dynamic
symbol records the entry's address, `st_value` nonzero and `SHN_UNDEF`, which every module's
lookup then reaches): from an allocated section (`.tdata` included), every reference other than
a GOT form, a branch and `ABS32` (which forces nothing): `adrp`, any `:lo12:`, `ABS64` and
`PREL32`/`PREL64`, in a writable section or a read-only one (black box, 2.42, 2.45.1, 2.46, over
every section kind). Unlike on x86-64, a PC-relative reference alone forces the entry. This is for
a function (`SymInfo.cplt`), which is printed `STT_FUNC` under the opt-in
(`Target.typedImports`); `ld` forces the entry for an `STT_FUNC` reference whatever the
provider's type. For an untyped reference to an untyped export, a writable `ABS64` stays a
dynamic relocation and the other forms make `ld` copy the function's bytes (`R_AARCH64_COPY`),
but no such name is a function here, so nothing relies on it (black box). -/
def forcesCanonicalPlt (sec : SectionName) (r : Ref) : Bool :=
  sec.flags.alloc && !r.got &&
    match r.field with
    | .page | .lo12 _ | .data _ 8 | .data true _ => true
    | _ => false

/-- The addend bound of a relocated reference to a name not defined in this program (an
external name the code model lets the program reach directly: a hidden one, or one that relies
on a copy relocation or a canonical PLT entry), as on x86-64 (`X86Asm.Check.addendBound`):
`2 ^ 22`. The range theorem's windows include it. -/
def addendBound : Nat := 2 ^ 22

/-- The code-model error of a reference `r` in section `sec` under `cm`, if any (see the module
documentation); `si` describes its symbol, with the evidence fields (`copyForced`,
`cpltForced`) set by the program-wide checker, `dsoFn` says the symbol may be bound to a shared
library's function (of default visibility and not declared a data object), and `assumePlt` is
`--assume-canonical-plt`. The branch rules other than
`nullableBranch` (no data symbol, no addend through the PLT, the local-only branches) are the
branch-target checks' (`AArch64Asm.Interface.branchErrors`); the fold, load and addend rules are
the program-wide checker's. -/
def refError? (cm : CodeModel) (assumePlt : Bool) (sec : SectionName) (si : SymInfo)
    (dsoFn : Bool) (r : Ref) : Option RefIssue :=
  if r.got then (if si.global then none else some .gotLocal) else
  match r.field with
  | .branch26 _ => if si.nullable then some .nullableBranch else none
  | .condbr19 | .tstbr14 | .adr => none
  | f =>
    let abs32 := f == .data false 4
    -- Opted in, and forced by the program (`nonPic` only); from any section, `.tdata` and a
    -- non-allocated one included (black box: every form links to the copy or the entry).
    let relies := si.pre && (si.copyForced || si.cpltForced)
    -- An 8-byte absolute word in allocated, writable data (`.tdata` included): a dynamic relocation, but
    -- for a non-PIC executable's word to a shared library's function, which `ld` resolves to a
    -- PLT entry: canonical (under the contract) for a name that is not weak, not canonical for
    -- an undefined weak one (black box, 2.42, 2.45.1, 2.46).
    if f == .data false 8 && dynRelocOk sec then
      if cm == .nonPic && si.pre && dsoFn then
        if si.nullable then some .nullableFunctionWord
        else if assumePlt then none else some .functionWord
      else if si.nullable && r.addend != 0 then some .nullableAddend
      else none
    else if si.nullable then some .nullableDirect
    else if abs32 && cm != .nonPic then some .abs32Pic
    -- `ABS32` relies on a copy or canonical PLT entry another reference forces (it forces
    -- neither itself: `ld` refuses it alone).
    else if si.pre && !relies then some (if abs32 then .abs32Shared else .preemptibleDirect)
    else if f == .data false 8 && cm != .nonPic && !sec.flags.write then some .textReloc
    else none

end Check

/-! ## Thread-local access (milestone 20, step 20.9)

A TLS access is one of three sequences (`TlsSeq`), each of 64-bit general-purpose registers (not
`sp` or `xzr`), consecutive in a section body but for comments (no label, CFI directive or other
item inside but the descriptor's call marker, so nothing enters or annotates it part-way). Each
is a dataflow rule (Codex's rounds 14 and 16): every instruction reads the result the
computation needs, any register is free unless the dataflow, GNU `ld`'s rewriting or the ABI ties
it, and the operand forms (64-bit, `lsl #0` on the final `add`, the relocations' symbol and
addend) are fixed. The register equalities that remain, and why:

* **local-exec** (`localExecAt`): `mrs xT, tpidr_el0; add xH, xT, :tprel_hi12:s+a, lsl #12;
  add xD, xH, :tprel_lo12_nc:s+a`. The first `add` reads `xT` and the second `xH` (dataflow:
  `TP + TPREL(S + A)`, its high bits then its low ones); `xH` and `xD` are free (Clang writes
  `x8` then `x0`). The two relocations (`TLSLE_ADD_TPREL_HI12`, `_LO12_NC`) carry the same
  symbol and addend, so that together they add `TPREL(S + A)`. `ld` rewrites nothing.
* **initial-exec** (`initialExecAt`): `adrp xA, :gottprel:s; ldr xA, [xA, :gottprel_lo12:s]`,
  with `mrs xT, tpidr_el0` before either, between them or after them (GCC 15 at `-O0` puts it
  first), then `add xD, xA, xT` or `add xD, xT, xA` (GCC 15 and Clang). The `ldr`'s base is the
  `adrp`'s register (dataflow: the slot's address); it loads into that register (GNU `ld`
  rewrites the two in an executable, register by register, to `movz xA`/`movk xA` of the offset,
  so the result must be where the `movk` writes); the `add` reads `xA` and `xT`; `xT` is not `xA`
  (the `adrp` or `ldr` would overwrite it, or it them); `xD` is free.
* **TLS descriptor** (`descriptorAt`): `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s];
  add x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1; mrs xT, tpidr_el0; add xD, x0, xT` or
  `add xD, xT, x0`, where `.tlsdesccall s` is the marker item (`Item.tlsdescCall`), so that `as`
  puts `R_AARCH64_TLSDESC_CALL` at the `blr`. `x0` and `x1` are fixed: the resolver takes the
  descriptor in `x0` and returns the offset there (SYSVABI64), and GNU `ld` rewrites the first
  four instructions, by position and register, to initial-exec or local-exec ones that write
  `x0`. The `add` reads
  `x0` and `xT`; `xT` is not `x0` (the result), and free otherwise (GCC writes `x1`, Clang
  `x8`); `xD` is free.

Every instruction with a TLS operator, and every TLS-descriptor call marker, must be in one of
these (the program-wide checker, `AArch64Asm.Interface.checkCodeModel`); the forms of each
instruction are the printer's (`AArch64.relocOpIssues`). The code-model rules on a TLS reference
(`Check.tlsError?`), as on x86-64 (`X86Asm.Check.refError?`):

* no TLS reference to a nullable name (`TlsIssue.nullable`, an undefined weak symbol): an absent
  symbol has no thread-local storage, and GNU `ld` keeps an unrelaxed descriptor with a dynamic
  `R_AARCH64_TLSDESC` for one even in an executable (black box, 2.42, 2.45.1, 2.46);
* local-exec only under `nonPic` and `pie` (`localExecPic`: GNU `ld -shared` accepts it
  silently against the unit's own symbols and an undefined weak one, with an executable's
  offsets), and only to a name that is not preemptible (`localExecPreemptible`: one that may be
  defined in a shared library has no link-time offset from the thread pointer);
* initial-exec under `pic` only with the opt-in `iePic` (`initialExecPic`: it needs static TLS
  space in every process that loads the library; GNU `ld` never sets `DF_STATIC_TLS` to say so);
* initial-exec, linked into an executable, needs the final `TPREL(S)` below `2 ^ 32`: GNU `ld`
  relaxes the sequence there to `movz`/`movk` of the low 32 bits, even with `--no-relax`, without
  a diagnostic (black box, 2.45.1 and 2.46). The checker refuses an offset it already shows to be
  that large from the symbol's own section (`Interface.ieOverflowIssue`); the rest, which only
  the final link fixes (the alignment and placement of the other TLS sections, of this unit or
  other inputs, included), is a link-time assumption the user guarantees (docs/ASM-aarch64.md,
  "Platform assumption: initial-exec offsets");
* no initial-exec or descriptor access from a non-allocated section (`Interface.entryIssue`, as
  for the GOT forms): GNU `ld` creates their slots and descriptors only for allocated sections'
  relocations;
* a descriptor only under `pic` (`descriptorExe`: GNU `ld` relaxes a descriptor in an executable,
  to initial-exec or local-exec, so the linked words are not the sequence's, and
  `CodeModel.kindOk` allows the descriptor kinds only under `pic`), and not to a name the unit
  also reaches by initial-exec (`Interface.descWithIeIssue`, program-wide: GNU `ld -shared` then
  relaxes the descriptor to initial-exec). Across link inputs the checker cannot see this: the
  user must not link a descriptor access and another input's initial-exec access to the same
  name into one shared library (the plan's shared-library exception: `ld -shared` keeps
  descriptors except alongside an initial-exec access).

Whether a local-exec offset is in range (`TLSLE_ADD_TPREL_HI12`'s `[0, 2 ^ 24)`) depends on the
whole link, so it is not checked: the checker accepts such references and reports them
(`AArch64Asm.Interface.tprelNote`). The names under the TLS operators and of `.tlsdesccall` are
`tlsObject` symbols (the structural checker, through `Arch.instrModRefs` and its check of
`Item.tlsdescCall`). -/

namespace AArch64

/-- The TLS model and symbol of a TLS relocation operator, as a whole operand: local-exec
(`:tprel_hi12:`, `:tprel_lo12_nc:`), initial-exec (`:gottprel:`, `:gottprel_lo12:`) or
general-dynamic through a descriptor (`:tlsdesc:`, `:tlsdesc_lo12:`). -/
def constTlsRef : ConstExpr → Option (TlsModel × Kraken.Label)
  | .got_entry .gottprel l | .got_entry_lo12 .gottprel l => some (.initialExec, l)
  | .got_entry .tlsdesc l | .got_entry_lo12 .tlsdesc l => some (.generalDynamic, l)
  | .tprel_hi12 l _ | .tprel_lo12_nc l _ => some (.localExec, l)
  | _ => none

/-- The TLS reference of an instruction, if it makes one: its model and symbol (the first TLS
operator among its operands, `constTlsRef`). -/
def instrTlsRef (i : Instr) : Option (TlsModel × Kraken.Label) :=
  (instrConsts i).findSome? (constTlsRef ·.2)

/-- Whether an instruction has a TLS relocation operator in an operand. -/
def isTlsInstr (i : Instr) : Bool := (instrConsts i).any (hasTls ·.2)

/-- `mrs xT, tpidr_el0`: `xT`. -/
def mrsTp? : Instr → Option XReg
  | ⟨.W64, .MRS (.low (.reg t) _) .TPIDR_EL0⟩ => some t
  | _ => none

/-- `add xD, xN, #imm` with the shift `sh` (`lsl #12` or none): `xD`, `xN` and the immediate. -/
def addImm? (sh : ImmShift) : Instr → Option (XReg × XReg × ConstExpr)
  | ⟨.W64, .ADD_e (.low (.reg d) _) (.low (.reg n) _) (.imm { imm, shift })⟩ =>
    if shift == sh then some (d, n, imm) else none
  | _ => none

/-- `adrp xD, t`: `xD` and `t`. -/
def adrp? : Instr → Option (XReg × ConstExpr)
  | ⟨.W64, .ADRP (.low (.reg d) _) t⟩ => some (d, t)
  | _ => none

/-- `ldr xT, [xN, #off]`, 64-bit, unsigned offset: `xT`, `xN` and the offset. -/
def ldr64? : Instr → Option (XReg × XReg × ConstExpr)
  | ⟨.W64, .LDR (.low (.reg t) _)
      (.addr { base := .low (.reg n) _, off := .imm { imm, index := none } })⟩ => some (t, n, imm)
  | _ => none

/-- `add xD, xN, xM` (shifted register, `lsl #0`): `xD`, `xN` and `xM`. -/
def addReg? : Instr → Option (XReg × XReg × XReg)
  | ⟨.W64, .ADD_s (.low (.reg d) _) (.low (.reg n) _)
      { reg := .low (.reg m) _, amount, shift := .LSL }⟩ =>
    if amount == 0 then some (d, n, m) else none
  | _ => none

/-- `blr xN`: `xN`. -/
def blr? : Instr → Option XReg
  | ⟨.W64, .BLR (.low (.reg r) _)⟩ => some r
  | _ => none

/-- The index of the first item at or after index `j` that is not a comment, if any. Comments
occupy no bytes and mean nothing, so the items a sequence reads as adjacent are the ones on
either side of any comments (as on x86-64, `X86Asm.X86.nextNonComment`). -/
def nextNonComment (items : Array Item) (j : Nat) : Option Nat :=
  if h : j < items.size then
    match items[j] with
    | .comment _ => nextNonComment items (j + 1)
    | _ => some j
  else none
termination_by items.size - j

/-- The index of the last item before index `j` that is not a comment, if any. -/
def prevNonComment (items : Array Item) : Nat → Option Nat
  | 0 => none
  | j + 1 => match items[j]? with
    | some (.comment _) => prevNonComment items j
    | some _ => some j
    | none => none

/-- `n` instructions from index `i` (an instruction), consecutive but for comments, with their
indices; `none` if another item comes first. -/
def instrRun (items : Array Item) : Nat → Nat → Option (List (Nat × Instr))
  | _, 0 => some []
  | i, n + 1 => match items[i]? with
    | some (.kraken (.instr x)) =>
      if n = 0 then some [(i, x)] else do
        let j ← nextNonComment items (i + 1)
        return (i, x) :: (← instrRun items j n)
    | _ => none

/-- A TLS access sequence of a section body (see the section's documentation): its model, its
symbol and addend (0 but for local-exec), and the indices of its items, in order. -/
structure TlsSeq where
  model : TlsModel
  sym : Kraken.Label
  addend : Int
  items : List Nat
  deriving DecidableEq, Repr

/-- The local-exec sequence starting at index `i`, if there is one. -/
def localExecAt (items : Array Item) (i : Nat) : Option TlsSeq := do
  let [(i0, x0), (i1, x1), (i2, x2)] ← instrRun items i 3 | none
  let t ← mrsTp? x0
  let (h, n, .tprel_hi12 l k) ← addImm? .S12 x1 | none
  let (_, n', .tprel_lo12_nc l' k') ← addImm? .S0 x2 | none
  -- The `:tprel_hi12:` `add` reads the thread pointer, the `:tprel_lo12_nc:` one its result;
  -- either destination is free (Clang: `add x8, x8, :tprel_hi12:s; add x0, x8, …`).
  guard (n == t && n' == h && l' == l && k' == k)
  return { model := .localExec, sym := l, addend := k.toInt, items := [i0, i1, i2] }

/-- The initial-exec sequence starting at index `i`, if there is one. -/
def initialExecAt (items : Array Item) (i : Nat) : Option TlsSeq := do
  let [(i0, x0), (i1, x1), (i2, x2), (i3, x3)] ← instrRun items i 4 | none
  -- The `mrs` is first, second or third (GCC 15 at `-O0` puts it first), the `adrp` and `ldr` in
  -- order among the rest, and the `add` last.
  let (t, a, ld) ← match mrsTp? x0, mrsTp? x1, mrsTp? x2 with
    | some t, _, _ => some (t, x1, x2)
    | none, some t, _ => some (t, x0, x2)
    | none, none, some t => some (t, x0, x1)
    | _, _, _ => none
  let (r, .got_entry .gottprel l) ← adrp? a | none
  let (r', b, .got_entry_lo12 .gottprel l') ← ldr64? ld | none
  let (_, n, m) ← addReg? x3
  guard (l' == l && r' == r && b == r && t != r &&
    ((n == r && m == t) || (n == t && m == r)))
  return { model := .initialExec, sym := l, addend := 0, items := [i0, i1, i2, i3] }

/-- The TLS descriptor sequence starting at index `i`, if there is one: its items are the six
instructions and, between the `add` and the `blr`, the call marker. -/
def descriptorAt (items : Array Item) (i : Nat) : Option TlsSeq := do
  let [(i0, x0), (i1, x1), (i2, x2)] ← instrRun items i 3 | none
  let (.X0, .got_entry .tlsdesc l) ← adrp? x0 | none
  let (.X1, .X0, .got_entry_lo12 .tlsdesc l1) ← ldr64? x1 | none
  let (.X0, .X0, .got_entry_lo12 .tlsdesc l2) ← addImm? .S0 x2 | none
  -- `.tlsdesccall s`, then the call it marks.
  let im ← nextNonComment items (i2 + 1)
  let .tlsdescCall l3 ← items[im]? | none
  let [(i3, x3), (i4, x4), (i5, x5)] ← instrRun items (← nextNonComment items (im + 1)) 3 | none
  let .X1 ← blr? x3 | none
  let t ← mrsTp? x4
  let (_, n, m) ← addReg? x5
  -- The thread pointer in any register but `x0`, which holds the resolver's result (Clang:
  -- `mrs x8, tpidr_el0; add x0, x8, x0`).
  guard (t != .X0 && ((n == .X0 && m == t) || (n == t && m == .X0)))
  guard (l1 == l && l2 == l && l3 == l)
  return { model := .generalDynamic, sym := l, addend := 0,
           items := [i0, i1, i2, im, i3, i4, i5] }

/-- The TLS access sequence starting at index `i` of a section body, if there is one. Local-exec
starts `mrs; add`, initial-exec `mrs; adrp :gottprel:` or `adrp :gottprel:`, and the descriptor
`adrp :tlsdesc:`; none contains another's start followed by its second instruction, so the
sequences of a body never overlap. -/
def tlsSeqAt (items : Array Item) (i : Nat) : Option TlsSeq :=
  (localExecAt items i).orElse fun _ =>
    (initialExecAt items i).orElse fun _ => descriptorAt items i

/-- Every TLS access sequence of a section body, by its first index. -/
def tlsSeqs (items : Array Item) : List TlsSeq :=
  (List.range items.size).filterMap (tlsSeqAt items)

end AArch64

/-- Why the code model refuses a TLS reference (see the section's documentation). -/
inductive TlsIssue where
  /-- A TLS reference to a nullable name (an undefined weak symbol). -/
  | nullable
  /-- Local-exec under `pic`. -/
  | localExecPic
  /-- Local-exec to a preemptible name. -/
  | localExecPreemptible
  /-- Initial-exec under `pic` without the opt-in. -/
  | initialExecPic
  /-- A descriptor outside `pic`. -/
  | descriptorExe
  deriving DecidableEq, Repr, Inhabited

namespace Check

/-- The code-model error of a TLS reference of model `m` under `cm`, if any (see the section's
documentation); `si` describes its symbol, and `iePic` allows initial-exec under `pic`. -/
def tlsError? (cm : CodeModel) (iePic : Bool) (si : SymInfo) (m : TlsModel) :
    Option TlsIssue :=
  if si.nullable then some .nullable else
  match m with
  | .localExec =>
    if cm == .pic then some .localExecPic else if si.pre then some .localExecPreemptible else none
  | .initialExec => if cm == .pic && !iePic then some .initialExecPic else none
  | .generalDynamic | .localDynamic => if cm == .pic then none else some .descriptorExe

end Check

/-! ## The access sequences and their emitters -/

/-- Kraken code: directives over Kraken's AArch64 instructions and constants. -/
abbrev Code := List Kraken.AArch64.Directive

/-- How an address or a load reaches its symbol. -/
inductive Access where
  /-- Directly, relative to the code: `adrp Xd, s` (`ADR_PREL_PG_HI21`) and a `:lo12:s`
  operand (`ADD_ABS_LO12_NC`, `LDST64_ABS_LO12_NC`). -/
  | pageLo12
  /-- Through the symbol's GOT slot: `adrp Xd, :got:s` (`ADR_GOT_PAGE`) and
  `ldr Xd, [Xd, :got_lo12:s]` (`LD64_GOT_LO12_NC`). -/
  | got
  deriving DecidableEq, Repr, Inhabited

/-- How a call reaches its symbol. A separate type from `Access`: a `bl` may go to a local
definition or through a PLT entry, so it says nothing of how to take the callee's address
(`CodeModel.funcAddr` does that). -/
inductive CallAccess where
  /-- A call `bl s` (`CALL26`): direct, or through a PLT entry or a veneer `ld` adds. -/
  | branch
  /-- A call through the GOT slot: its address in `x16` (`Access.got`), then `blr x16` unless it
  is 0. -/
  | gotCall
  deriving DecidableEq, Repr, Inhabited

namespace CodeModel

/-- How the address of a symbol, or a load from it, is emitted, for a symbol that is (`pre`, see
`CodeModel.indirectName`) or is not indirect: through its GOT slot, or directly. On AArch64 the
direct sequences are PC-relative under every code model, so the code model (`_cm`, kept so that
the signature matches x86-64's) matters only through `pre`. Under `nonPic`, a direct sequence to
a copyable or canonical-PLT name (`pre := false`) relies on the copy relocation or canonical PLT
entry, opted in (`--assume-copy-relocs`, `--assume-canonical-plt`); it forces it itself only
from an allocated section, a TLS one included (`Check.forcesCopy`, `Check.forcesCanonicalPlt`),
and from a non-allocated one another reference of the program must force it. -/
def access (_cm : CodeModel) (pre : Bool) : Access :=
  if pre then .got else .pageLo12

/-- How a call to a symbol is emitted, for a symbol that is (`nullable`, `nullableName`: an
undefined weak symbol) or is not nullable: a `bl` (through the PLT for a preemptible name),
except to a nullable name, which goes through its GOT slot and is skipped when the slot holds 0
(no `b`/`bl` to a nullable name, Q4 of the milestone-16 plan). -/
def callAccess (_cm : CodeModel) (nullable : Bool) : CallAccess :=
  if nullable then .gotCall else .branch

end CodeModel

namespace Emit

/-- An instruction. -/
def ins {w} (op : Operation w) : Kraken.AArch64.Directive := .instr ⟨w, op⟩

/-- `adrp Xd, t`. -/
def adrp (dst : XReg) (t : ConstExpr) := ins (.ADRP (.low (.reg dst) .W64) t)

/-- `add Xd, Xn, #t`. -/
def addImm (dst src : XReg) (t : ConstExpr) :=
  ins (.ADD_e (w := .W64) (.low (.reg dst) .W64) (.low (.reg src) .W64)
    (.imm { imm := t, shift := .S0 }))

/-- `ldr Xt, [Xn, #t]`: 64 bits at `Xn + t`, unsigned offset. -/
def ldr (dst base : XReg) (t : ConstExpr) :=
  ins (.LDR (w := .W64) (.low (.reg dst) .W64)
    (.addr { base := .low (.reg base) .W64, off := .imm { imm := t, index := none } }))

/-- `bl t`. -/
def bl (t : ConstExpr) := ins (.BL t)

/-- `blr Xn`. -/
def blr (r : XReg) := ins (.BLR (.low (.reg r) .W64))

/-- `adrp Xd, :got:sym` and `ldr Xd, [Xd, :got_lo12:sym]`: the contents of `sym`'s GOT slot, its
address. -/
def gotLoad (sym : Kraken.Label) (dst : XReg) : Code :=
  [adrp dst (.got_entry .got sym), ldr dst dst (.got_entry_lo12 .got sym)]

/-- The address of `sym` in `dst`: `adrp Xd, sym; add Xd, Xd, :lo12:sym`, or from its GOT slot
(`Access.got`). -/
def addrSeq (a : Access) (sym : Kraken.Label) (dst : XReg) : Code :=
  match a with
  | .pageLo12 => [adrp dst (.label sym), addImm dst dst (.lo12 (.label sym))]
  | .got => gotLoad sym dst

/-- 64 bits at `sym`, in `dst`. Directly, with `aligned`: `adrp Xd, sym; ldr Xd, [Xd, :lo12:sym]`,
whose scaled `:lo12:` (`LDST64_ABS_LO12_NC`) needs `sym` at a multiple of 8, in a section aligned
to 8 (the checker's scaled-`:lo12:` rule, `Interface.lo12AlignErrors`); without `aligned`, for a
`sym` whose alignment the caller cannot establish: its address (`adrp Xd, sym;
add Xd, Xd, :lo12:sym`), then `ldr Xd, [Xd]`. Through the GOT: its address from its GOT slot,
then `ldr Xd, [Xd]` (`aligned` does not matter). The load is unconditional: for a nullable `sym`
the caller must know it is present, since an absent one's slot holds 0 (to handle absence, use
`addrSeq` and test the address for 0 before loading). -/
def loadSeq (a : Access) (sym : Kraken.Label) (dst : XReg) (aligned : Bool) : Code :=
  match a with
  | .pageLo12 =>
    if aligned then [adrp dst (.label sym), ldr dst dst (.lo12 (.label sym))]
    else addrSeq .pageLo12 sym dst ++ [ldr dst dst (.int64 0)]
  | .got => gotLoad sym dst ++ [ldr dst dst (.int64 0)]

/-- The register a call through the GOT holds the callee's address in: `x16` (IP0), which
AAPCS64 lets a call clobber, as a veneer or PLT entry does. -/
def callReg : XReg := .X16

/-- `cbz Xn, t`. -/
def cbz (r : XReg) (t : ConstExpr) := ins (.CBZ (w := .W64) (.low (.reg r) .W64) t)

/-- A call to `sym`: `bl sym`, or through its GOT slot, skipped when the slot holds 0
(`adrp x16, :got:sym; ldr x16, [x16, :got_lo12:sym]; cbz x16, skip; blr x16; skip:`). So an
absent undefined weak `sym` is not invoked, as `ld` makes of a `bl` to it in a static link (a
`nop`), but under every code model (`ld` sends a dynamic one through a PLT entry to address 0).
The skipped call is not a no-op: it still clobbers `x16` (0 when skipped), which AAPCS64 lets
any call do.
`skip` is a label the caller guarantees is fresh: not a label, symbol or section name of the
program (`Check.labelDefs` refuses a label that is a section name), a `.L` label not in the
symbol table, and plain (`VerifiedAsm.Names.isPlain`), since it is the `cbz`'s operand and
AArch64 does not quote names in operands. `VerifiedAsm.Names.LabelGen.fresh` gives a plain `.L`
label unique among the generator's, but does not know the section names: the caller must still
check those. The `bl` form does not use `skip`. -/
def callSeq (a : CallAccess) (sym skip : Kraken.Label) : Code :=
  match a with
  | .gotCall =>
    gotLoad sym callReg ++ [cbz callReg (.label skip), blr callReg, .label skip]
  | .branch => [bl (.label sym)]

/-! ### The TLS sequences (milestone 20, step 20.10)

Each is one of the checker's TLS sequences (`AArch64.tlsSeqs`, "Thread-local access" above),
with the register choices the rules leave free fixed: `AArch64.tlsSeqAt_tlsAddrSeq` shows that the
checker reads each as the sequence of its model, symbol and addend. -/

/-- `mrs Xd, tpidr_el0`: the thread pointer. -/
def mrsTp (dst : XReg) := ins (.MRS (.low (.reg dst) .W64) .TPIDR_EL0)

/-- `add Xd, Xn, #t, lsl #12`. -/
def addImmHi (dst src : XReg) (t : ConstExpr) :=
  ins (.ADD_e (w := .W64) (.low (.reg dst) .W64) (.low (.reg src) .W64)
    (.imm { imm := t, shift := .S12 }))

/-- `add Xd, Xn, Xm` (shifted register, `lsl #0`). -/
def addReg (dst n m : XReg) :=
  ins (.ADD_s (w := .W64) (.low (.reg dst) .W64) (.low (.reg n) .W64)
    { reg := .low (.reg m) .W64, amount := 0, shift := .LSL })

/-- Local-exec: `mrs Xd, tpidr_el0; add Xd, Xd, :tprel_hi12:sym+a, lsl #12;
add Xd, Xd, :tprel_lo12_nc:sym+a`, the thread pointer plus `TPREL(S + A)`. Only `dst` is written.
`CodeModel.tlsAddr` emits `a = 0`. -/
def localExecSeq (sym : Kraken.Label) (dst : XReg) (a : Int64 := 0) : Code :=
  [mrsTp dst, addImmHi dst dst (.tprel_hi12 sym a), addImm dst dst (.tprel_lo12_nc sym a)]

/-- Initial-exec: `adrp Xd, :gottprel:sym; ldr Xd, [Xd, :gottprel_lo12:sym];
mrs Xtmp, tpidr_el0; add Xd, Xd, Xtmp`, the thread pointer plus the offset in `sym`'s GOT slot.
`dst` and `tmp` are written; they must differ (the checker's `xT` not `xA`). -/
def initialExecSeq (sym : Kraken.Label) (dst tmp : XReg) : Code :=
  [adrp dst (.got_entry .gottprel sym), ldr dst dst (.got_entry_lo12 .gottprel sym),
   mrsTp tmp, addReg dst dst tmp]

/-- Code with its TLS-descriptor call markers, which is what the TLS accesses emit
(`tlsAddrSeq`): the code is emitted only with its markers, by `Marked.items` or as a fragment
(`Marked.toFragment`). A marker has no semantics; a sequence without one is not the descriptor
call the linker relaxes, and the checker refuses it (`AArch64.descriptorAt`). -/
structure Marked where
  /-- The directives without the markers, for the semantics only: emitting them would lose the
  markers. -/
  prog : Code
  /-- `(k, sym)`: `.tlsdesccall sym` just before directive `k`, as in `Fragment.tlsdescCalls`. -/
  tlsdescCalls : List (Nat × Kraken.Label)
  /-- Every marker marks one of the directives, as in `Fragment.tlsdescCalls_lt`. -/
  tlsdescCalls_lt : ∀ m ∈ tlsdescCalls, m.1 < prog.length := by simp

/-- The marked code as a fragment that changes `c`. -/
def Marked.toFragment {C : Type} (m : Marked) (c : C) : Fragment aarch64 C :=
  { prog := m.prog, tlsdescCalls := m.tlsdescCalls, tlsdescCalls_lt := m.tlsdescCalls_lt,
    clobbers := c }

/-- The marked code as program items, each marker before its directive, as a fragment emits it
(`Marked.items_toFragment`). -/
def Marked.items (m : Marked) : List Item := (m.toFragment ()).items

/-- A fragment of marked code emits its items, whatever its clobbers. -/
theorem Marked.items_toFragment {C : Type} (m : Marked) (c : C) :
    (m.toFragment c).items = m.items := rfl

/-- The TLS descriptor call: `adrp x0, :tlsdesc:sym; ldr x1, [x0, :tlsdesc_lo12:sym];
add x0, x0, :tlsdesc_lo12:sym; blr x1; mrs x1, tpidr_el0; add Xd, x0, x1`, with the call marker
`.tlsdesccall sym` before its `blr` (directive 3). The resolver returns the offset from the
thread pointer in `x0`; the thread pointer goes in `x1`, which the sequence already writes. It
writes `x0`, `x1`, `x30` and `dst`, and the resolver may change NZCV (SYSVABI64). -/
def descriptorSeq (sym : Kraken.Label) (dst : XReg) : Marked where
  prog := [adrp .X0 (.got_entry .tlsdesc sym), ldr .X1 .X0 (.got_entry_lo12 .tlsdesc sym),
    addImm .X0 .X0 (.got_entry_lo12 .tlsdesc sym), blr .X1, mrsTp .X1, addReg dst .X0 .X1]
  tlsdescCalls := [(3, sym)]

/-- The address of the thread-local `sym` in `dst`, by the model `m`, with the descriptor's call
marker. AArch64 has no separate local-dynamic sequence: `localDynamic` is the descriptor, as
`generalDynamic` (`Check.tlsError?` treats them alike, and `CodeModel.tlsModel` never chooses
it). `tmp` is used by initial-exec only. -/
def tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg) : Marked :=
  match m with
  | .localExec => { prog := localExecSeq sym dst, tlsdescCalls := [] }
  | .initialExec => { prog := initialExecSeq sym dst tmp, tlsdescCalls := [] }
  | .generalDynamic | .localDynamic => descriptorSeq sym dst

/-- Program items. -/
def items (c : Code) : List Item := c.map .kraken

/-- The descriptor call's items: `.tlsdesccall sym` immediately before its `blr x1`. -/
theorem items_descriptorSeq (sym : Kraken.Label) (dst : XReg) :
    (descriptorSeq sym dst).items =
      items ((descriptorSeq sym dst).prog.take 3) ++
        Item.tlsdescCall sym :: items ((descriptorSeq sym dst).prog.drop 3) := by
  simp [Marked.items, Marked.toFragment, VerifiedAsm.Fragment.items,
    VerifiedAsm.Fragment.cfiBuckets, VerifiedAsm.Fragment.tlsdescCallBuckets, descriptorSeq,
    items, List.zipIdx, Array.modify, Array.modifyM]

/-- **The TLS sequence's items**: its directives, with the descriptor's call marker immediately
before its `blr` (`items_descriptorSeq`); the static models have none. -/
theorem items_tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg) :
    (tlsAddrSeq m sym dst tmp).items =
      match m with
      | .localExec | .initialExec => items (tlsAddrSeq m sym dst tmp).prog
      | .generalDynamic | .localDynamic => (descriptorSeq sym dst).items := by
  cases m <;> first
    | rfl
    | simp [Marked.items, Marked.toFragment, VerifiedAsm.Fragment.items,
        VerifiedAsm.Fragment.cfiBuckets, VerifiedAsm.Fragment.tlsdescCallBuckets, tlsAddrSeq,
        localExecSeq, initialExecSeq, items, List.zipIdx]

end Emit

namespace CodeModel

open Emit

/-- The address of the data symbol `sym` in `dst`, for a symbol that is (`pre`) or is not
indirect (see `CodeModel.access`); 0 for an absent nullable one. -/
def dataAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : XReg) : Code :=
  addrSeq (CodeModel.access cm pre) sym dst

/-- 64 bits at the data symbol `sym` in `dst` (see `Emit.loadSeq`). `aligned` says the caller has
established that `sym` is at a multiple of 8 in a section aligned to 8, which the direct load's
scaled `:lo12:` needs; without it the direct load forms the address first. `dataLoad` does not
decide this itself: the layout facts are the program's. A nullable `sym` must be known to be
present (the load from an absent one's GOT slot reads address 0): to handle absence, use
`dataAddr` and test the address for 0. -/
def dataLoad (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : XReg)
    (aligned : Bool) : Code :=
  loadSeq (CodeModel.access cm pre) sym dst aligned

/-- A call to `sym`, for a symbol that is (`nullable`) or is not nullable (see
`CodeModel.callAccess`): for a nullable one through `x16` (`Emit.callReg`), skipped to the fresh
local label `skip` when `sym` is absent (see `Emit.callSeq` for what `skip` must satisfy). -/
def call (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) : Code :=
  callSeq (CodeModel.callAccess cm nullable) sym skip

/-- The address of the function `sym` in `dst`, for a symbol that is (`pre`) or is not
indirect. -/
def funcAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : XReg) : Code :=
  addrSeq (CodeModel.access cm pre) sym dst

/-- The TLS model for a symbol that is (`pre`, `CodeModel.preemptibleName`) or is not
preemptible: local-exec or initial-exec in an executable, the descriptor under `pic`, or
initial-exec there with the opt-in `iePic` (the models `Check.tlsError?` allows). AArch64 has no
local-dynamic sequence: under `pic` a name that is not preemptible also goes through its
descriptor. -/
def tlsModel (cm : CodeModel) (pre : Bool) (iePic : Bool := false) : TlsModel :=
  match cm with
  | .pic => if iePic then .initialExec else .generalDynamic
  | .nonPic | .pie => if pre then .initialExec else .localExec

/-- The address of the thread-local `sym` in `dst`, for a symbol that is (`pre`) or is not
preemptible (`Emit.tlsAddrSeq` of `tlsModel`, with the descriptor's call marker); `tmp`,
distinct from `dst`, is written by initial-exec only. Not for an undefined weak `sym`, which no
sequence handles (`AArch64Asm.Tls.address` rejects it). -/
def tlsAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst tmp : XReg)
    (iePic : Bool := false) : Marked :=
  tlsAddrSeq (tlsModel cm pre iePic) sym dst tmp

end CodeModel

/-! ### The emitted TLS sequences are the checker's

Wherever it is placed in a section body, each emitted sequence is the TLS sequence the checker
reads there (`AArch64.tlsSeqAt`), of its model, symbol and addend, over exactly its items. -/

namespace AArch64

private theorem xreg_beq (a b : XReg) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- `nextNonComment` stops at an item that is not a comment. -/
theorem nextNonComment_self {items : Array Item} {j : Nat}
    (h : (items[j]?.any (!·.isComment)) = true) : nextNonComment items j = some j := by
  rw [nextNonComment]
  by_cases hj : j < items.size
  · rw [dite_eq_left_of_eq_true (eq_true hj)]
    split
    · simp_all [Item.isComment]
    · rfl
  · simp_all

theorem tlsSeqAt_localExecSeq (sym : Kraken.Label) (dst : XReg) (a : Int64)
    (pre rest : List Item) :
    tlsSeqAt (pre ++ Emit.items (Emit.localExecSeq sym dst a) ++ rest).toArray pre.length =
      some { model := .localExec, sym, addend := a.toInt,
             items := [pre.length, pre.length + 1, pre.length + 2] } := by
  simp +decide [tlsSeqAt, localExecAt, instrRun, Emit.items, Emit.localExecSeq, Emit.mrsTp,
    Emit.ins, Emit.addImmHi, Emit.addImm, mrsTp?, addImm?, nextNonComment_self, Item.isComment,
    xreg_beq, guard, Nat.add_sub_cancel_left, Nat.add_assoc]

theorem tlsSeqAt_initialExecSeq (sym : Kraken.Label) (dst tmp : XReg) (h : tmp ≠ dst)
    (pre rest : List Item) :
    tlsSeqAt (pre ++ Emit.items (Emit.initialExecSeq sym dst tmp) ++ rest).toArray pre.length =
      some { model := .initialExec, sym, addend := 0,
             items := [pre.length, pre.length + 1, pre.length + 2, pre.length + 3] } := by
  simp +decide [tlsSeqAt, localExecAt, initialExecAt, instrRun, Emit.items, Emit.initialExecSeq,
    Emit.mrsTp, Emit.ins, Emit.addReg, Emit.adrp, Emit.ldr, mrsTp?, addImm?, adrp?, ldr64?,
    addReg?, nextNonComment_self, Item.isComment, xreg_beq, guard, bne, h,
    Nat.add_sub_cancel_left, Nat.add_assoc]

theorem tlsSeqAt_descriptorSeq (sym : Kraken.Label) (dst : XReg) (pre rest : List Item) :
    tlsSeqAt (pre ++ (Emit.descriptorSeq sym dst).items ++ rest).toArray pre.length =
      some { model := .generalDynamic, sym, addend := 0,
             items := [pre.length, pre.length + 1, pre.length + 2, pre.length + 3,
               pre.length + 4, pre.length + 5, pre.length + 6] } := by
  rw [Emit.items_descriptorSeq]
  simp +decide [tlsSeqAt, localExecAt, initialExecAt, descriptorAt,
    instrRun, Emit.items, Emit.descriptorSeq, Emit.mrsTp, Emit.ins, Emit.addReg, Emit.adrp,
    Emit.ldr, Emit.addImm, Emit.blr, mrsTp?, addImm?, adrp?, ldr64?, addReg?, blr?,
    nextNonComment_self, Item.isComment, xreg_beq, guard, Nat.add_sub_cancel_left,
    Nat.add_assoc]

/-- The model of the checker's sequence for code emitted by the model `m`: the descriptor for
both dynamic models. -/
def tlsSeqModel : TlsModel → TlsModel
  | .localDynamic => .generalDynamic
  | m => m

/-- **The emitted TLS sequence is the checker's.** Wherever the items of
`Emit.tlsAddrSeq m sym dst tmp` (with the descriptor's call marker) are placed in a section body,
the checker reads at their first item the TLS sequence of its model, of `sym` with addend 0, over
exactly those items; for initial-exec, provided `tmp` is not `dst`. -/
theorem tlsSeqAt_tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg)
    (h : m = .initialExec → tmp ≠ dst) (pre rest : List Item) :
    tlsSeqAt (pre ++ (Emit.tlsAddrSeq m sym dst tmp).items ++ rest).toArray pre.length =
      some { model := tlsSeqModel m, sym, addend := 0,
             items := List.range' pre.length (Emit.tlsAddrSeq m sym dst tmp).items.length } := by
  rw [Emit.items_tlsAddrSeq]
  cases m
  · exact tlsSeqAt_localExecSeq sym dst 0 pre rest
  · exact tlsSeqAt_initialExecSeq sym dst tmp (h rfl) pre rest
  all_goals
    have h := tlsSeqAt_descriptorSeq sym dst pre rest
    rw [Emit.items_descriptorSeq] at h ⊢
    exact h

end AArch64

end AArch64Asm
