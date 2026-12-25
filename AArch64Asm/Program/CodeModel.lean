/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.AArch64
public import AArch64Asm.Encode.Basic
public import VerifiedAsm.Program.CodeModel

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
    | (.adrp, .pg_hi21 (.sym .got l)) => some { sym := l, got := true, field := .page }
    | (.ldr64, .lo12 (.sym .got l)) => some { sym := l, got := true, field := .lo12 (some 3) }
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

A TLS access contains one of three sequences (`TlsSeq`), each of 64-bit general-purpose
registers (not `sp` or `xzr`), consecutive in a section body but for comments (no label, CFI
directive or other item inside, so nothing enters or annotates it part-way). For initial-exec and
the descriptor, the sequence is exactly the instructions GNU `ld` may rewrite (issue #156): the
`mrs` of the thread pointer and whatever uses the result (an `add`, a register-offset load or
store such as the compilers' fused `ldr w0, [x1, x0]`, or anything else) are ordinary code, which
`ld` never touches. Local-exec, which `ld` never rewrites, is a dataflow rule over its `mrs` and
its two `add`s, which together compute `TP + TPREL(S + A)`. Each register is free unless the
dataflow, `ld`'s rewriting or the ABI ties it, and the operand forms (64-bit, the relocations'
symbol and addend) are fixed:

* **local-exec** (`localExecAt`): `mrs xT, tpidr_el0; add xH, xT, :tprel_hi12:s+a, lsl #12;
  add xD, xH, :tprel_lo12_nc:s+a`. The first `add` reads `xT` and the second `xH` (dataflow:
  `TP + TPREL(S + A)`, its high bits then its low ones); `xH` and `xD` are free (Clang writes
  `x8` then `x0`). The two relocations (`TLSLE_ADD_TPREL_HI12`, `_LO12_NC`) carry the same
  symbol and addend, so that together they add `TPREL(S + A)`.
* **initial-exec** (`initialExecAt`): `adrp xA, :gottprel:s; ldr xA, [xA, :gottprel_lo12:s]`,
  or with one `mrs xT, tpidr_el0` between them, `xT` not `xA`. The `ldr`'s base is the `adrp`'s
  register (dataflow: the slot's address), and so is its destination (the rewrite below keeps
  each instruction's register, so the `movk` must write the `movz`'s). An `mrs` before the
  `adrp` (GCC 15 at `-O0`) or after the `ldr` (GCC 15 at `-O2`, Clang) is ordinary code.
* **TLS descriptor** (`descriptorAt`): `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s];
  add x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1`. `x0` and `x1` are fixed: the resolver
  takes the descriptor in `x0` and returns the offset there, and is called through the register
  the `ldr` loads (SYSVABI64; `ld` writes `x0` whatever the input's registers). The code after
  the `blr` that adds the thread pointer (GCC: `mrs x1`, then the `add` or the access, with
  `ldp x29, x30` between at `-O2`; Clang: `mrs x8`) is ordinary code.

**What `ld` rewrites, and what the checker relies on** (GNU `ld` 2.42 and 2.46 alike:
`elfNN_aarch64_tls_relax` and `aarch64_tls_transition` are the same code in both). `ld` rewrites
each instruction by its own relocation, so a rewritten sequence's intermediate states are not
the written one's; the sequence being consecutive, with nothing entering it and the optional
`mrs` neither reading nor writing `xA`, no other instruction of the program runs between them. The checker refuses a direct
branch or `adr` of the unit into a sequence (`Interface.tlsEntryErrors`); that no computed
branch, and no transfer from separately linked code, enters one past its first instruction is
the caller's assumption (the kept `ldr` and the rewritten `movk` need different values in `xA`).
What the checker relies on is the state at the sequence's end, and only that. The guarantees
below are about the sequence, from a state at its first instruction to the instruction after
it, in one program. They do not say that the code after the sequence behaves alike in two links,
whose addresses, layout and relocated values differ by design; that code's proof is made for the
image it runs in, from the state the sequence leaves.

* initial-exec, in an executable to a name that resolves within it (IE to LE): the `adrp` becomes
  `movz xA, #:tprel_g1:s, lsl #16` and the `ldr` `movk xA, #:tprel_g0_nc:s`, each keeping its own
  destination; otherwise the pair is kept, and the slot holds `TPREL(S)` (as `ld` or the loader
  fills it, assumed). Either way the pair
  ends with `TPREL(S)` in `xA` (rewritten, for an offset below `2 ^ 32`, which
  `Interface.tprelOverflowIssue` and the platform assumption cover), the thread pointer in `xT`
  when the `mrs` is between, and every other register, the flags and memory as before it: from
  the same state, the kept and the rewritten pair reach the same end state, at the instruction
  after the pair, when the GOT slot and the rewrite's immediates supply the same offset (two links may assign different offsets). `AArch64Asm.Link.TlsRelax` proves this symbolically (`ieKept_at`,
  `ieKeptMrs_at`, `ieRelaxed_at`, `ieRelaxedMrs_at`; for the kept pair, the slot's lookup and its
  contents assumed).
* the descriptor, in an executable (to local-exec for a name that resolves within it, otherwise
  to initial-exec), or under `-shared` to initial-exec for a name with an initial-exec slot: to
  local-exec, `movz x0, #:tprel_g1:s, lsl #16; movk x0, #:tprel_g0_nc:s; nop; nop`; to
  initial-exec, `adrp x0, :gottprel:s; ldr x0, [x0, :gottprel_lo12:s]; nop; nop`. Either way the
  four end with `TPREL(S)` in `x0` (to local-exec, for an offset below `2 ^ 32`, which
  `Interface.tprelOverflowIssue` and the platform assumption cover) and everything else as before
  them, `x1`, `x30` and NZCV included: a state that meets the register part of the call's contract
  (`x0` the offset; besides it only `x1`, `x30`, NZCV and the exclusive monitor may differ,
  `tlsDescClobbers`), with memory, known and UNKNOWN, unchanged (`DescRegRet`). That memory
  preservation is the rewrite's, not the call's: a resolver call `ld` keeps may also change its
  stack allowance and the loader's memory within `Lp` (`LinkModel.TlsDescRet`), so a proof of the
  code after a kept call may not assume memory unchanged. So a proof of the code after the `blr`, made
  for the rewritten program and relying only on the call's register convention (a continuation
  that holds at every state `DescRegRet` allows), composes with the rewrite at the return address (`Link.descLe_runs`,
  `Link.descIe_runs`, run symbolically over the rewritten instructions, the thread pointer in
  `tpidr_el0`; for initial-exec, the GOT slot's lookup and its contents, the static offset,
  assumed). These theorems state each rewrite, a `-shared` one to initial-exec included, under
  those premises. What the rewrite loses is the written
  image's own contract: `Link.Tls`'s linked-image theorems take the descriptor's words as written,
  so the checker refuses the descriptor outside `pic` and beside an initial-exec access of the
  unit to the same name (`descriptorExe`, `Interface.descWithIeIssue`), and the rule below asks
  the user not to link a descriptor and another input's initial-exec access to one name into a
  shared library. For a library that does, the linked-image theorems do not apply; all that is
  stated is that its rewritten sequence meets `DescRegRet` under `Link.descIe_runs`'s premises.

Every instruction with a TLS operator or `.tlsdesccall` must be in one of these (the program-wide
checker, `AArch64Asm.Interface.checkCodeModel`); the forms of each instruction are the printer's
(`AArch64.tlsIssues`). The code-model rules on a TLS reference (`Check.tlsError?`), as on x86-64
(`X86Asm.Check.refError?`):

* no TLS reference to a nullable name (`TlsIssue.nullable`, an undefined weak symbol): an absent
  symbol has no thread-local storage, and GNU `ld` keeps an unrelaxed descriptor with a dynamic
  `R_AARCH64_TLSDESC` for one even in an executable (black box, 2.42, 2.45.1, 2.46);
* local-exec only under `nonPic` and `pie` (`localExecPic`: GNU `ld -shared` accepts it
  silently against the unit's own symbols and an undefined weak one, with an executable's
  offsets), and only to a name that is not preemptible (`localExecPreemptible`: one that may be
  defined in a shared library has no link-time offset from the thread pointer);
* initial-exec under `pic` only with the opt-in `iePic` (`initialExecPic`: it needs static TLS
  space in every process that loads the library; GNU `ld` never sets `DF_STATIC_TLS` to say so);
* an access that `ld` rewrites to local-exec, initial-exec in an executable to a name that
  resolves there (IE to LE) or a descriptor in `pic` code linked into such an executable (TLSDESC
  to LE), needs the final `TPREL(S)` below `2 ^ 32`: `ld` writes `movz`/`movk` of the low 32 bits,
  even with `--no-relax`, without a diagnostic (black box, 2.45.1 and 2.46; the descriptor, 2.42
  and 2.46). That is the link-time precondition; a kept GOT load, and TLSDESC to IE, load the
  full 64-bit slot. The checker does not know the eventual link, so it conservatively refuses any
  initial-exec or descriptor access whose offset it already shows to be that large from the
  symbol's own section (`Interface.tprelOverflowIssue`), as it would be if the name resolved in
  the executable; the rest, which only the final link fixes (the alignment and placement of the
  other TLS sections, of this unit or other inputs, included), is a link-time assumption the user
  guarantees for the accesses `ld` rewrites to local-exec (docs/ASM-aarch64.md, "Platform
  assumption: initial-exec offsets");
* no descriptor access from a non-allocated section, nor an initial-exec one but in an
  executable to a name that is not preemptible there (`SectionName.entryIssue`, as for the GOT
  forms; `Interface.ieExeExempt`): GNU `ld` creates their slots and descriptors only for
  allocated sections' relocations, and in an executable rewrites initial-exec to local-exec for
  a name that resolves within it;
* a descriptor only under `pic` (`descriptorExe`: GNU `ld` relaxes a descriptor in an executable,
  to initial-exec or local-exec, so the linked words are not the sequence's, and
  `CodeModel.kindOk` allows the descriptor kinds only under `pic`), and not to a name the unit
  also reaches by initial-exec (`Interface.descWithIeIssue`, program-wide: GNU `ld -shared` then
  relaxes the descriptor to initial-exec). Across link inputs the checker cannot see this: the
  user must not link a descriptor access and another input's initial-exec access to the same
  name into one shared library (the plan's shared-library exception: `ld -shared` keeps
  descriptors except alongside an initial-exec access), so that the linked-image theorems, which
  take the descriptor as written, apply; otherwise only `Link.descIe_runs` (above), under its
  premises, speaks to the rewritten sequence.

Whether a local-exec offset is in range (`TLSLE_ADD_TPREL_HI12`'s `[0, 2 ^ 24)`) depends on the
whole link, so it is not checked: the checker accepts such references and reports them
(`AArch64Asm.Interface.tprelNote`). The names under the TLS operators and `.tlsdesccall` are
`tlsObject` symbols (the structural checker, through `Arch.instrModRefs`). -/

namespace AArch64

/-- The TLS model an operator belongs to: local-exec (`:tprel_*:`), initial-exec (`:gottprel*:`)
or general-dynamic through a descriptor (`:tlsdesc*:`). -/
def TlsOp.model : TlsOp → TlsModel
  | .gottprelPage | .gottprelLo12 => .initialExec
  | .tlsdescPage | .tlsdescLo12 => .generalDynamic
  | .tprelHi12 | .tprelLo12 => .localExec

/-- The TLS reference of an instruction, if it makes one: its model and symbol (the first TLS
operator of its operands, `tlsOperand`, or the symbol of `.tlsdesccall`). -/
def instrTlsRef (i : Instr) : Option (TlsModel × Kraken.Label) :=
  match i with
  | ⟨_, .BLR_tlsdesc l _⟩ => some (.generalDynamic, l)
  | _ => (instrConsts i).findSome? fun c => (tlsOperand c.2).map fun (op, l, _) => (op.model, l)

/-- Whether an instruction has a TLS modifier in an operand, or is `.tlsdesccall`'s `blr`. -/
def isTlsInstr (i : Instr) : Bool :=
  i matches ⟨_, .BLR_tlsdesc ..⟩ || (instrConsts i).any (hasTls ·.2)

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

/-- `.tlsdesccall s; blr xN`: `s` and `xN`. -/
def blrTlsdesc? : Instr → Option (Kraken.Label × XReg)
  | ⟨.W64, .BLR_tlsdesc l (.low (.reg r) _)⟩ => some (l, r)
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
  let (h, n, hi) ← addImm? .S12 x1
  let (.tprelHi12, l, k) ← tlsOperand hi | none
  let (_, n', lo) ← addImm? .S0 x2
  let (.tprelLo12, l', k') ← tlsOperand lo | none
  -- The `:tprel_hi12:` `add` reads the thread pointer, the `:tprel_lo12_nc:` one its result;
  -- either destination is free (Clang: `add x8, x8, :tprel_hi12:s; add x0, x8, …`).
  guard (n == t && n' == h && l' == l && k' == k)
  return { model := .localExec, sym := l, addend := k, items := [i0, i1, i2] }

/-- The initial-exec sequence starting at index `i`, if there is one: the `adrp` and the `ldr`,
or with an `mrs` of the thread pointer into another register between them. -/
def initialExecAt (items : Array Item) (i : Nat) : Option TlsSeq := do
  let [(i0, x0), (i1, x1)] ← instrRun items i 2 | none
  let (r, pg) ← adrp? x0
  let (.gottprelPage, l, k) ← tlsOperand pg | none
  -- The `ldr` next, or after an `mrs xT, tpidr_el0` that neither reads nor writes `xA`.
  let (mid, i2, ld) ← match mrsTp? x1 with
    | some t => do
      let [_, _, (i2, x2)] ← instrRun items i 3 | none
      guard (t != r)
      pure ([i1], i2, x2)
    | none => pure ([], i1, x1)
  let (r', b, lo) ← ldr64? ld
  let (.gottprelLo12, l', k') ← tlsOperand lo | none
  guard (k == 0 && k' == 0 && l' == l && r' == r && b == r)
  return { model := .initialExec, sym := l, addend := 0, items := i0 :: mid ++ [i2] }

/-- The TLS descriptor sequence starting at index `i`, if there is one: its four instructions up
to the call. -/
def descriptorAt (items : Array Item) (i : Nat) : Option TlsSeq := do
  let [(i0, x0), (i1, x1), (i2, x2), (i3, x3)] ← instrRun items i 4 | none
  let (.X0, pg) ← adrp? x0 | none
  let (.tlsdescPage, l, k) ← tlsOperand pg | none
  let (.X1, .X0, lo) ← ldr64? x1 | none
  let (.tlsdescLo12, l1, k1) ← tlsOperand lo | none
  let (.X0, .X0, lo') ← addImm? .S0 x2 | none
  let (.tlsdescLo12, l2, k2) ← tlsOperand lo' | none
  let (l3, .X1) ← blrTlsdesc? x3 | none
  guard (k == 0 && k1 == 0 && k2 == 0 && l1 == l && l2 == l && l3 == l)
  return { model := .generalDynamic, sym := l, addend := 0, items := [i0, i1, i2, i3] }

/-- The TLS access sequence starting at index `i` of a section body, if there is one. Local-exec
starts `mrs; add`, initial-exec `adrp :gottprel:` and the descriptor `adrp :tlsdesc:`; none
contains another's start followed by its second instruction, so the sequences of a body never
overlap. -/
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
  [adrp dst (.pg_hi21 (.sym .got sym)), ldr dst dst (.lo12 (.sym .got sym))]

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

/-- `.tlsdesccall sym; blr Xn`. -/
def blrTlsdesc (sym : Kraken.Label) (r : XReg) := ins (.BLR_tlsdesc sym (.low (.reg r) .W64))

/-- `sym@tprel + a`, the operand of both local-exec operators: the bare `sym tprel sym` when `a`
is 0 (the form the pinned printer renders, `tlsZeroBare`). -/
def tprelOf (sym : Kraken.Label) (a : Int64) : ConstExpr :=
  if a == 0 then .sym .tprel sym else .add (.sym .tprel sym) (.int64 a)

/-- Local-exec: `mrs Xd, tpidr_el0; add Xd, Xd, :tprel_hi12:sym+a, lsl #12;
add Xd, Xd, :tprel_lo12_nc:sym+a`, the thread pointer plus `TPREL(S + A)`. Only `dst` is written.
Whether the checker accepts a nonzero addend depends on the pinned printer (Kraken's
`a64-tls-addend`, step 20.3b); `CodeModel.tlsAddr` emits `a = 0`. -/
def localExecSeq (sym : Kraken.Label) (dst : XReg) (a : Int64 := 0) : Code :=
  [mrsTp dst, addImmHi dst dst (.hi12 (tprelOf sym a)), addImm dst dst (.lo12 (tprelOf sym a))]

/-- Initial-exec: `adrp Xd, :gottprel:sym; ldr Xd, [Xd, :gottprel_lo12:sym];
mrs Xtmp, tpidr_el0; add Xd, Xd, Xtmp`, the thread pointer plus the offset in `sym`'s GOT slot.
`dst` and `tmp` are written; they must differ (an `mrs` into `dst` would overwrite the offset).
The checker's sequence is the first two instructions; the `mrs` and the `add` are ordinary code. -/
def initialExecSeq (sym : Kraken.Label) (dst tmp : XReg) : Code :=
  [adrp dst (.pg_hi21 (.sym .gottprel sym)), ldr dst dst (.lo12 (.sym .gottprel sym)),
   mrsTp tmp, addReg dst dst tmp]

/-- The TLS descriptor call: `adrp x0, :tlsdesc:sym; ldr x1, [x0, :tlsdesc_lo12:sym];
add x0, x0, :tlsdesc_lo12:sym; .tlsdesccall sym; blr x1; mrs x1, tpidr_el0; add Xd, x0, x1`. The
resolver returns the offset from the thread pointer in `x0`; the thread pointer goes in `x1`,
which the sequence already writes. It writes `x0`, `x1`, `x30` and `dst`, and the resolver may
change NZCV (SYSVABI64). The checker's sequence is the first four instructions; the `mrs` and the
`add` are ordinary code. -/
def descriptorSeq (sym : Kraken.Label) (dst : XReg) : Code :=
  [adrp .X0 (.pg_hi21 (.sym .tlsdesc sym)), ldr .X1 .X0 (.lo12 (.sym .tlsdesc sym)),
   addImm .X0 .X0 (.lo12 (.sym .tlsdesc sym)), blrTlsdesc sym .X1, mrsTp .X1, addReg dst .X0 .X1]

/-- The address of the thread-local `sym` in `dst`, by the model `m`. AArch64 has no separate
local-dynamic sequence: `localDynamic` is the descriptor, as `generalDynamic` (`Check.tlsError?`
treats them alike, and `CodeModel.tlsModel` never chooses it). `tmp` is used by initial-exec
only. -/
def tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg) : Code :=
  match m with
  | .localExec => localExecSeq sym dst
  | .initialExec => initialExecSeq sym dst tmp
  | .generalDynamic | .localDynamic => descriptorSeq sym dst

/-- Program items. -/
def items (c : Code) : List Item := c.map .kraken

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
preemptible (`Emit.tlsAddrSeq` of `tlsModel`); `tmp`, distinct from `dst`, is written by
initial-exec only. Not for an undefined weak `sym`, which no sequence handles
(`AArch64Asm.Tls.address` rejects it). -/
def tlsAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst tmp : XReg)
    (iePic : Bool := false) : Code :=
  tlsAddrSeq (tlsModel cm pre iePic) sym dst tmp

end CodeModel

/-! ### The emitted TLS sequences are the checker's

Wherever it is placed in a section body, each emitted sequence starts with the TLS sequence the
checker reads there (`AArch64.tlsSeqAt`), of its model, symbol and addend, over exactly its first
`Emit.tlsSeqLen` items, and the rest of it has no TLS operator (`Emit.tlsAddrSeq_rest`): ordinary
code, initial-exec's and the descriptor's `mrs` and `add`. -/

namespace Emit

/-- How many of the first instructions of `tlsAddrSeq m` are the checker's TLS sequence: all
three of local-exec, initial-exec's `adrp` and `ldr`, and the descriptor's four up to the `blr`. -/
def tlsSeqLen : TlsModel → Nat
  | .localExec => 3
  | .initialExec => 2
  | .generalDynamic | .localDynamic => 4

end Emit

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
    (ha : a ≠ Int64.minValue) (pre rest : List Item) :
    tlsSeqAt (pre ++ Emit.items (Emit.localExecSeq sym dst a) ++ rest).toArray pre.length =
      some { model := .localExec, sym, addend := a.toInt,
             items := [pre.length, pre.length + 1, pre.length + 2] } := by
  by_cases h0 : a = 0
  · subst h0
    simp +decide [tlsSeqAt, localExecAt, instrRun, Emit.items, Emit.localExecSeq, Emit.mrsTp,
      Emit.ins, Emit.addImmHi, Emit.addImm, Emit.tprelOf, mrsTp?, addImm?, tlsOperand, symAddend,
      nextNonComment_self, Item.isComment, xreg_beq, guard, Nat.add_sub_cancel_left,
      Nat.add_assoc]
  · simp +decide [tlsSeqAt, localExecAt, instrRun, Emit.items, Emit.localExecSeq, Emit.mrsTp,
      Emit.ins, Emit.addImmHi, Emit.addImm, Emit.tprelOf, mrsTp?, addImm?, tlsOperand, symAddend,
      nextNonComment_self, Item.isComment, xreg_beq, guard, Nat.add_sub_cancel_left,
      Nat.add_assoc, h0, ha]

theorem tlsSeqAt_initialExecSeq (sym : Kraken.Label) (dst tmp : XReg) (pre rest : List Item) :
    tlsSeqAt (pre ++ Emit.items (Emit.initialExecSeq sym dst tmp) ++ rest).toArray pre.length =
      some { model := .initialExec, sym, addend := 0,
             items := [pre.length, pre.length + 1] } := by
  simp +decide [tlsSeqAt, localExecAt, initialExecAt, instrRun, Emit.items, Emit.initialExecSeq,
    Emit.mrsTp, Emit.ins, Emit.addReg, Emit.adrp, Emit.ldr, mrsTp?, addImm?, adrp?, ldr64?,
    tlsOperand, symAddend, nextNonComment_self, Item.isComment, xreg_beq, guard,
    Nat.add_sub_cancel_left, Nat.add_assoc]

theorem tlsSeqAt_descriptorSeq (sym : Kraken.Label) (dst : XReg) (pre rest : List Item) :
    tlsSeqAt (pre ++ Emit.items (Emit.descriptorSeq sym dst) ++ rest).toArray pre.length =
      some { model := .generalDynamic, sym, addend := 0,
             items := [pre.length, pre.length + 1, pre.length + 2, pre.length + 3] } := by
  simp +decide [tlsSeqAt, localExecAt, initialExecAt, descriptorAt, instrRun, Emit.items,
    Emit.descriptorSeq, Emit.mrsTp, Emit.ins, Emit.addReg, Emit.adrp, Emit.ldr, Emit.addImm,
    Emit.blrTlsdesc, mrsTp?, addImm?, adrp?, ldr64?, blrTlsdesc?, tlsOperand, symAddend,
    nextNonComment_self, Item.isComment, xreg_beq, guard, Nat.add_sub_cancel_left, Nat.add_assoc]

/-- The model of the checker's sequence for code emitted by the model `m`: the descriptor for
both dynamic models. -/
def tlsSeqModel : TlsModel → TlsModel
  | .localDynamic => .generalDynamic
  | m => m

/-- **The emitted TLS sequence is the checker's.** Wherever `Emit.tlsAddrSeq m sym dst tmp` is
placed in a section body, the checker reads at its first item the TLS sequence of its model, of
`sym` with addend 0, over exactly its first `Emit.tlsSeqLen m` items. -/
theorem tlsSeqAt_tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg)
    (pre rest : List Item) :
    tlsSeqAt (pre ++ Emit.items (Emit.tlsAddrSeq m sym dst tmp) ++ rest).toArray pre.length =
      some { model := tlsSeqModel m, sym, addend := 0,
             items := List.range' pre.length (Emit.tlsSeqLen m) } := by
  cases m
  · exact tlsSeqAt_localExecSeq sym dst 0 (by decide) pre rest
  · exact tlsSeqAt_initialExecSeq sym dst tmp pre rest
  · exact tlsSeqAt_descriptorSeq sym dst pre rest
  · exact tlsSeqAt_descriptorSeq sym dst pre rest

/-- **The rest of an emitted sequence is ordinary code**: past its first `Emit.tlsSeqLen m`
instructions, `Emit.tlsAddrSeq m sym dst tmp` has no TLS operator and no `.tlsdesccall`, so the
checker's sequence rule does not apply to it. -/
theorem tlsAddrSeq_rest (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg) :
    ((Emit.tlsAddrSeq m sym dst tmp).drop (Emit.tlsSeqLen m)).all
      (fun d => match d with | .instr i => !isTlsInstr i | _ => true) = true := by
  cases m <;> simp +decide [Emit.tlsAddrSeq, Emit.tlsSeqLen, Emit.localExecSeq,
    Emit.initialExecSeq, Emit.descriptorSeq, Emit.mrsTp, Emit.addReg, Emit.ins, isTlsInstr,
    instrConsts, operation]

end AArch64

end AArch64Asm
