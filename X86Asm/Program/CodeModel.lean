/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.X86
public import VerifiedAsm.Program.CodeModel
public import Std.Data.HashMap.Lemmas

/-!
# Code models

How references to symbols are emitted under each code model (`CodeModel`: `nonPic`, `pie`,
`pic`, all with the small address-size model), and the checker rules that enforce it. The
architecture-neutral parts (`RefKind`, `TlsModel`, `Field`, `SymInfo`, the symbol predicates
`Symbol.nullable`, `CodeModel.preemptibleName` and `CodeModel.indirectName`) are in
`VerifiedAsm.Program.CodeModel`.

**Access.** A reference has a kind (`RefKind`: the address of data, a load of data, a call, the
address of a function) and a symbol, which is *preemptible* or not (`Symbol.preemptible`: a
definition elsewhere may take its place at link or load time). `CodeModel.access` picks how the
reference reaches it:

| reference          | preemptible     | not preemptible, `nonPic` | not preemptible, `pie`/`pic` |
|--------------------|-----------------|---------------------------|------------------------------|
| data or function address | GOT: `movq s@GOTPCREL(%rip), %r` | absolute: `movq $s, %r` | PC-relative: `leaq s(%rip), %r` |
| data load          | GOT, then `movq (%r), %r` | absolute: `movq s, %r` | PC-relative: `movq s(%rip), %r` |
| call               | GOT: `call *s@GOTPCREL(%rip)` | direct: `call s` | direct: `call s`   |

The emitters reach preemptible symbols through the GOT under every code model, including
`nonPic`: unlike GCC's position-dependent code, nothing they emit relies on copy relocations or
canonical PLT entries, so every reference to a symbol binds to the same (possibly interposed)
definition. With `assumeCopy` (opt-in, `Target.assumeCopyRelocs`), the checker also accepts,
under `nonPic` only, the direct references GCC's `-fno-pic` code makes to copyable symbols (`Symbol.copyable`: preemptible data objects,
undefined or common, not weak), when they force `ld` to resolve the symbol into the executable
(see the checker rules): statically, or with a copy relocation, after which every reference
that looks the symbol up, GOT entries included, binds to the executable's copy
(`VerifiedAsm.Link.LinkCore.inUnit`). Whether `ld` does is a property of the whole link (other
objects' PLT references, `--gc-sections`, symbol versions, the provider's `st_size`), which the
user guarantees under the contract in `docs/ASM-x86_64.md`, *Copy relocations*. Likewise, with
`assumePlt` (opt-in, `Target.assumeCanonicalPlt`), the checker accepts, under `nonPic` only, the
direct references GCC's `-fno-pic` code makes to the address of an extern function
(`Symbol.canonicalPlt`: preemptible functions, not weak), when the program forces `ld` to give
the function a canonical PLT entry, whose address every module then sees as the function's
(`docs/ASM-x86_64.md`, *Canonical PLT entries*). A default-visible
common symbol is preemptible in executables too (`Symbol.preemptible`). Labels that are not in
the symbol table (`.L…`) are never preemptible. An undefined weak symbol (`Symbol.nullable`) may
resolve to 0, which no direct reference can reach, so it is treated like a preemptible one: the
emitters take `pre := CodeModel.indirectName` (preemptible or nullable). Calls go through the
GOT rather than the PLT so that a call to an absent weak symbol reaches 0, as the link model
says, where `ld` resolves a PLT call to an absent hidden one to the image base.

**Thread-local access** (`CodeModel.tlsModel`). Local-exec for non-preemptible symbols in
executables (`nonPic`, `pie`); initial-exec for preemptible ones in executables, and in shared
libraries only with the explicit opt-in (it needs static TLS space); otherwise general-dynamic
(preemptible) or local-dynamic (not), which call `__tls_get_addr` with the instruction padding
the psABI prescribes for linker relaxation. The address ends up in a register:

* local-exec: `movq %fs:0, %r; leaq s@tpoff(%r), %r`;
* initial-exec: `movq s@gottpoff(%rip), %r; addq %fs:0, %r` (the `movq` is the form `ld` relaxes
  to `movq $s@tpoff, %r`; the `addq` is a real addition either way, so the flags do not depend
  on the link);
* general-dynamic: `.byte 0x66; leaq s@tlsgd(%rip), %rdi; .byte 0x66, 0x66, 0x48;
  call __tls_get_addr@PLT`, result in `%rax`;
* local-dynamic: `leaq s@tlsld(%rip), %rdi; call __tls_get_addr@PLT;
  leaq s@dtpoff(%rax), %rax`.

The dynamic models are calls: they clobber the caller-saved registers and need an aligned
stack, and the program must declare `__tls_get_addr` (undefined, global, `function`).

**Checker rules** (`Program.checkCodeModel`). Every relocated reference of an instruction or a
data word (`Ref`) is classified by its field; the rules are:

* a reference to an indirect (preemptible or nullable) symbol goes through `@GOTPCREL` or `@PLT`
  (or a TLS modifier), except an absolute 64-bit data word in an allocated, writable, non-TLS
  section (a symbolic dynamic relocation), and except, under `nonPic` with `assumeCopy`, a
  reference to a copyable symbol that `ld` resolves into the executable, which is then checked like one to a
  direct symbol: the program must also refer to the symbol from a read-only section without
  modifier (`Check.forcesCopy`: that is what makes `ld` copy a shared library's object; from
  writable data alone it keeps dynamic relocations), never through a branch or `@PLT` (`ld`
  would make a canonical PLT entry, which direct references would reach instead of the data),
  and the reference itself must not be in a TLS section or a 32-bit absolute field in an
  allocated, writable section (`Check.copyExempt`); and except, under `nonPic` with
  `assumePlt`, a reference to a function that may have a canonical PLT entry
  (`Symbol.canonicalPlt`), checked the same way, branches without addend included
  (`pltAddend`: `call f+1` reaches `f@plt+1`), when the program also
  refers to the function absolutely from a read-only section without modifier
  (`Check.forcesCanonicalPlt`: that is what makes `ld` give the PLT entry the function's
  address; a PC-relative `leaq f(%rip)` alone does not, and then reaches a PLT entry other
  modules do not see). This
  rejects direct PC-relative references, same-section `sym - .` words and label differences
  `sym - .Lx` or `.Lx - sym` (either operand, copyable or not), which `as` resolves against
  the local definition (`preemptibleDirect`, `nullableDirect`);
* a relocated field is at least 4 bytes wide (`narrowReference`); exempt are the references
  `as` resolves itself (`Ref.resolvedByAs`): PC-relative ones to a direct label of their own
  section, which in an instruction must not be a global or weak symbol (`as` keeps a
  relocation against those, e.g. `R_X86_64_PC8` for a `jrcxz`), and for an instruction only when
  the label is in the same list of items and the items in between bound the displacement
  within the field (`narrowInRange`; `as` rejects an out-of-range `jrcxz`; for data words the
  structural checker bounds it);
* no folded same-section `w - .` word or difference `w - .Lx` / `.Lx - w` for a weak `w`, which
  a strong definition elsewhere may replace at static link time (`replaceableFolded`; a local
  label at the same place names the original storage);
* no folded reference (a label difference, or a PC-relative reference `as` resolves) to a label
  in a mergeable section, whose entries `ld` may merge or move (`mergeFolded`);
* a label difference folded into an instruction field provably fits it (`foldedOutOfRange`,
  `diffFits`; the span bounds are cumulative per fragment, `cumBounds`, so the checks are
  linear);
* no symbolic `(%eip)` operand under `pie` and `pic`: the address is truncated to 32 bits
  (`eipReference`);
* under `pie` and `pic`, absolute references (`R_X86_64_32`, `_32S`, `_64`, and the narrow ones)
  appear only as 64-bit data words in allocated, writable, non-TLS sections, where
  `R_X86_64_64` becomes a relative or symbolic dynamic relocation (`absoluteInPic`). In code and
  read-only data they would need text relocations (`-z text` rejects them), in a non-allocated
  section the loader cannot apply them, and narrower ones cannot hold a run-time address;
* `@tpoff` only on non-preemptible symbols and not in `pic`; `@gottpoff` not in `pic` unless
  initial-exec is allowed there, and never for an undefined weak symbol (it needs a static TLS
  allocation), nor `@tlsgd` (an absent symbol has no module and offset); `@tlsld` only in `pic`
  (in an executable `ld` relaxes the sequence but leaves `@dtpoff` data words module-relative)
  and, like `@dtpoff`, only on non-preemptible symbols (the local-dynamic sequence finds the
  unit's own module, not an interposed definition); `@dtpoff` in code only in `pic` (an
  executable's `ld` rewrites it to the thread-pointer offset), and as a data word only in a
  non-executable section (`ld` rewrites it there too) (`tlsModel`);
* `@gottpoff` only in `movq s@gottpoff(%rip), %r64`, the form the linker relaxes to local-exec
  in an executable without touching the flags; `addq s@gottpoff(%rip), %r64` may become a
  `lea` (`gottpoffForm`);
* `@tlsgd` and `@tlsld` only in the sequences above (`tlsSequence`), which the linker may
  rewrite;
* `@PLT` only as the target of a direct `call` or `jmp` (`pltOutsideBranch`):
  `leaq s@PLT(%rip)` is the PLT entry's address, not the function's; not to an undefined weak
  symbol (`nullableDirect`: `ld` resolves it to the image base for a hidden one); and without
  addend (`pltAddend`: `s@PLT+1` jumps into the stub). The emitters use `@PLT` only for
  `__tls_get_addr`;
* from a non-allocated section, no GOT, PLT or TLS reference (`Ref.gotPltTls`: any modified
  symbol, and a direct branch to a global symbol, which `as` makes `R_X86_64_PLT32` unless it
  relaxes a `jcc` or `jmp` within the section), after the rules above (`entryError?`,
  `nonAllocEntry`; the core's `SectionName.makesEntries`): GNU `ld`
  refuses those relocations there but in debugging sections (2.46-3ubuntu2.2: `in non-alloc
  section`; upstream 2.46
  fails on a GOT load, initial-exec and general-dynamic to a global symbol or under `-shared`, and
  a local-dynamic sequence against libc's resolver, and links the other cases: the link oracle's
  `nonAllocCases`). `Program.makesEntries_of_checkLink` states the rule.

`@GOTPCREL` is allowed everywhere else. The rules are about references as written; the relocations
actually emitted are checked against the same code model by `Program.checkLink`
(`X86Asm.Link.Relocs`). The structural checker (`Program.check`) is a
separate pass; these rules assume it holds.
-/

@[expose] public section
open VerifiedAsm

namespace X86Asm

/-- Kraken code: directives over Kraken's x86-64 instructions and constants. -/
abbrev Code := List (Kraken.Directive _root_.Instr _root_.ConstExpr)

/-- How a reference reaches its symbol. -/
inductive Access where
  /-- An absolute address in the instruction (`R_X86_64_32S`). -/
  | abs
  /-- Relative to the instruction (`R_X86_64_PC32`; a direct call for `call`). -/
  | pcrel
  /-- Through the symbol's GOT slot (`R_X86_64_GOTPCREL` and relaxable variants); for a call,
  `call *s@GOTPCREL(%rip)`. -/
  | got
  deriving DecidableEq, Repr, Inhabited

namespace CodeModel

/-- How a reference of kind `k` to a symbol that needs (`pre`, see `CodeModel.indirectName`) or
does not need indirect access is emitted. -/
def access (cm : CodeModel) (pre : Bool) : RefKind → Access
  | .call => if pre then .got else .pcrel
  | .dataAddr | .dataLoad | .funcAddr =>
    if pre then .got else if cm == .nonPic then .abs else .pcrel

/-- The TLS model for a symbol that is (`pre`) or is not preemptible. `iePic` allows
initial-exec in shared libraries. -/
def tlsModel (cm : CodeModel) (pre : Bool) (iePic : Bool := false) : TlsModel :=
  match cm with
  | .pic => if iePic then .initialExec else if pre then .generalDynamic else .localDynamic
  | .nonPic | .pie => if pre then .initialExec else .localExec

end CodeModel

namespace Emit

/-- `t(%rip)`: the displacement is `t` minus the end of the instruction. -/
def ripRel (t : ConstExpr) : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub t .after_current_instruction, seg := none }

/-- `t`, an absolute address. -/
def absAt (t : ConstExpr) : AddrExpr := { base := none, idx := none, disp := t, seg := none }

/-- `d(%r)`. -/
def regAt (r : Reg64) (d : ConstExpr := .int64 0) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := d, seg := none }

/-- `%fs:0`: the thread pointer's self-pointer (the TCB's first word). -/
def fsZero : AddrExpr := { base := none, idx := none, disp := .int64 0, seg := some .fs }

def ins (op : Operation .W64) : Kraken.Directive _root_.Instr _root_.ConstExpr :=
  .instr (.regular .W64 .W64 op false)

/-- `movq src, %dst`. -/
def movq (dst : Reg64) (src : Operand .W64) := ins (.mov (.reg (.low dst .W64)) src)

/-- `leaq a, %dst`. -/
def leaq (dst : Reg64) (a : AddrExpr) := ins (.lea (.low dst .W64) a)

/-- `addq src, %dst`. -/
def addq (dst : Reg64) (src : Operand .W64) := ins (.add (.reg (.low dst .W64)) src)

/-- `call t`. -/
def callq (t : ConstExpr) := ins (.call (.rel (.sub t .after_current_instruction)) false)

/-- The address of `sym` in `dst`. -/
def addrSeq (a : Access) (sym : Kraken.Label) (dst : Reg64) : Code :=
  match a with
  | .abs => [movq dst (.imm (.label sym))]
  | .pcrel => [leaq dst (ripRel (.label sym))]
  | .got => [movq dst (.regOrMem (.mem (ripRel (.sym .got sym))))]

/-- 64 bits at `sym`, in `dst`. -/
def loadSeq (a : Access) (sym : Kraken.Label) (dst : Reg64) : Code :=
  match a with
  | .abs => [movq dst (.regOrMem (.mem (absAt (.label sym))))]
  | .pcrel => [movq dst (.regOrMem (.mem (ripRel (.label sym))))]
  | .got =>
    [movq dst (.regOrMem (.mem (ripRel (.sym .got sym)))), movq dst (.regOrMem (.mem (regAt dst)))]

/-- `call *t`: an indirect call through the 64-bit word at `t`. -/
def callMem (t : AddrExpr) := ins (.call (.mem t) false)

/-- A call to `sym`: direct, or through its GOT slot (`call *sym@GOTPCREL(%rip)`, which `ld`
relaxes to a direct call when `sym` binds locally, and which reaches address 0 for an absent
undefined weak `sym`, where a PLT call would reach the image base). -/
def callSeq (a : Access) (sym : Kraken.Label) : Code :=
  match a with
  | .got => [callMem (ripRel (.sym .got sym))]
  | _ => [callq (.label sym)]

/-- `__tls_get_addr`, which the dynamic TLS models call. -/
def tlsGetAddr : Kraken.Label := "__tls_get_addr"

/-- The call to `__tls_get_addr` of the dynamic TLS sequences. -/
def tlsCall : Kraken.Directive _root_.Instr _root_.ConstExpr := callq (.sym .plt tlsGetAddr)

/-- `leaq sym@m(%rip), %rdi`: the argument of `__tls_get_addr`. -/
def tlsArg (m : SymModifier) (sym : Kraken.Label) := leaq .rdi (ripRel (.sym m sym))

/-- The general-dynamic padding before and after `leaq sym@tlsgd(%rip), %rdi`: `data16`, and
`data16 data16 rex64` on the call, so the sequence is 16 bytes. -/
def gdPrefix : ByteArray := ⟨#[0x66]⟩
def gdInfix : ByteArray := ⟨#[0x66, 0x66, 0x48]⟩

/-- The address of the thread-local `sym` under model `m`, in `dst` (the dynamic models leave
it in `%rax`, ignoring `dst`). -/
def tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst : Reg64) : Code :=
  match m with
  | .localExec => [movq dst (.regOrMem (.mem fsZero)), leaq dst (regAt dst (.sym .tpoff sym))]
  | .initialExec =>
    [movq dst (.regOrMem (.mem (ripRel (.sym .gottpoff sym)))), addq dst (.regOrMem (.mem fsZero))]
  | .generalDynamic =>
    [.byteArray gdPrefix, tlsArg .tlsgd sym, .byteArray gdInfix, tlsCall]
  | .localDynamic => [tlsArg .tlsld sym, tlsCall, leaq .rax (regAt .rax (.sym .dtpoff sym))]

/-- Where `tlsAddrSeq` leaves the address. -/
def tlsResult (m : TlsModel) (dst : Reg64) : Reg64 :=
  match m with
  | .localExec | .initialExec => dst
  | .generalDynamic | .localDynamic => .rax

/-- Program items. -/
def items (c : Code) : List Item := c.map .kraken

end Emit

namespace CodeModel

open Emit

/-- The address of the data symbol `sym` in `dst`, for a symbol that is (`pre`) or is not
preemptible. -/
def dataAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) : Code :=
  addrSeq (CodeModel.access cm pre .dataAddr) sym dst

/-- 64 bits at the data symbol `sym` in `dst`. -/
def dataLoad (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) : Code :=
  loadSeq (CodeModel.access cm pre .dataLoad) sym dst

/-- A call to `sym`. -/
def call (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) : Code :=
  callSeq (CodeModel.access cm pre .call) sym

/-- The address of the function `sym` in `dst`. -/
def funcAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) : Code :=
  addrSeq (CodeModel.access cm pre .funcAddr) sym dst

/-- The address of the thread-local `sym` (in `Emit.tlsResult`). -/
def tlsAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64)
    (iePic : Bool := false) : Code :=
  tlsAddrSeq (CodeModel.tlsModel cm pre iePic) sym dst

end CodeModel

/-! ## Relocated references -/

/-- A reference to a symbol that may need a relocation: the symbol, its modifier, and the field.
`inCode`: an instruction operand (rather than a data word); `branch`: a direct branch target. -/
structure Ref where
  sym : Kraken.Label
  mod : Option SymModifier
  field : Field
  inCode : Bool
  branch : Bool := false
  /-- The addend (`sym + addend`). -/
  addend : Int := 0
  /-- A `(%eip)` operand: PC-relative at a 32-bit address size, so the address is truncated
  to 32 bits. -/
  eip : Bool := false
  /-- The target of a `jcc` or `jmp` to a label, which `as` relaxes to its short or near form and
  resolves itself, with no relocation, when the label is of the branch's own section and not
  weak, a global one included (`Elf.relaxCandidate`; a `call` keeps its relocation). -/
  relaxable : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Whether reference `r` to a symbol `si` describes is a GOT, PLT or TLS one for GNU `ld`: any
modified symbol (`@GOTPCREL`, `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@tpoff`, `@dtpoff`), and
a direct branch to a global or weak symbol, which `as` emits as `R_X86_64_PLT32`, but for a
`jcc` or `jmp` that `as` relaxes and resolves within its section (`Ref.relaxable`, to a label
here that is not weak). Conservatively, a branch with an addend and a `jrcxz` to a global, which
keep a PC-relative relocation, count too.

From a non-allocated section other than a debugging one, the tested `ld` builds refuse them.
2.46-3ubuntu2.2 (Ubuntu's 2.46 security update, with PR ld/34444) fails every tested input that
holds one, with `relocation R_X86_64_... against symbol ... in non-alloc section`
(black box, `ld -shared`, `-pie` and `-no-pie`, to a global and to a hidden symbol, one input per
reference: `@GOTPCREL` (`REX_GOTPCRELX`), `call` and `jmp` (`PLT32`), `@gottpoff`, `@tpoff` as an
immediate and as a word, `@dtpoff` words of 4 and 8 bytes, `@GOT` and `@GOTOFF` words, and the
sequences `@tlsgd` and `@tlsld` (each with a `PLT32` call) and `@tlsdesc` with `@tlscall`, whose
diagnostic names their first relocation; `R_X86_64_64` and `PC32` words link). The debugging
sections, measured the same way with `@dtpoff` and `@tpoff` words and a `PLT32` call, are those
whose names start with `.debug`, `.zdebug`, `.gnu.debuglto_.debug_`, `.gnu.linkonce.wi.`, `.line` or
`.stab`, and the exact name `.gdb_index`, in a section group or not (`.gdb_index.x`,
`.gnu.debuglto_.foo`, `.gnu.linkonce.wix`, `.my_debug_info` and `.comment.x` are refused). Upstream
2.46's outcomes, by case (the link oracle's `nonAllocCases`, with no allocated reference of the same
name): a GOT load stops with an internal error (`elf64-x86-64.c:3727`); initial-exec and
general-dynamic to a global symbol, a hidden one included, or under `-shared`, with an internal
error (`:4714`); a local-dynamic sequence against libc's resolver with
`unresolvable R_X86_64_PLT32 relocation`; and `@tpoff` under `-shared` fails an assertion (`:5022`).
The rule takes the newer `ld`'s, and is conservative for the older one: an initial-exec or
general-dynamic access to a symbol of local binding in an executable, a local-exec one, a `@dtpoff`
word, a `PLT32` branch to a defined function and a local-dynamic sequence with a locally bound
resolver link there. It is conservative for `.gdb_index` too, the only debugging section a program
can name (`Check.reservedPrefixes` reserves the prefixes), which the newer `ld`'s ban skips: there
it links what upstream 2.46 links, `@dtpoff` words and a `PLT32` call to a function of the link
among them, and `@tpoff` words in an executable (under `-shared` both builds fail an assertion).
This is the entry rule's predicate only: the code model's rules come first (`Check.refError?`), so a
folded `jmp` to a preemptible global is still `preemptibleDirect`. -/
def Ref.gotPltTls (si : SymInfo) (r : Ref) : Bool :=
  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))

/-- `as` resolves a reference itself, with no relocation: a PC-relative one to a label of its
own section, which for an instruction must not be a global or weak symbol (`as` keeps a
relocation against those, even in the same section; a data word `sym - .` it resolves). -/
def Ref.resolvedByAs (r : Ref) (si : SymInfo) : Bool :=
  match r.field with
  | .pcrel _ => si.here && !si.pre && !si.weak && !(r.inCode && si.global)
  | .abs .. => false

namespace X86

/-- `t` as a label or a modified symbol, and its addend. -/
def atomOf (t : ConstExpr) : Option (Kraken.Label × Option SymModifier × Int) :=
  match labelAddend t, modAddend t with
  | some (l, a), _ => some (l, none, a)
  | none, some (m, l, a) => some (l, some m, a)
  | none, none => none

/-- A `lea` into a 16- or 32-bit register: it keeps only the low bits of the address, so `as`
emits its displacement as an unsigned field (`R_X86_64_32`, as for `X86.fieldIssues`). -/
def isNarrowLea : Instr → Bool
  | .regular _ .W16 (.lea ..) _ | .regular _ .W32 (.lea ..) _ => true
  | _ => false

/-- The field of a non-PC-relative operand constant: displacements are signed 32 bits at a
64-bit address size (except in a `lea` into a 16- or 32-bit register, `narrow`) and
zero-extended otherwise; immediates of 64-bit operations are signed 32 bits, and the others
their operand's width (`imm8`: 8 bits). -/
def ctxField (aw : Width) (narrow : Bool := false) : Ctx → Field
  | .disp | .absMem => .abs 4 (aw == .W64 && !narrow)
  | .imm .W64 => .abs 4 true
  | .imm .W32 => .abs 4 false
  | .imm .W16 => .abs 2 false
  | .imm .W8 | .imm8 => .abs 1 false
  | .rip | .branch => .pcrel 4

/-- The reference of one operand constant, if it has one: label-free constants and label
differences (`l₁ - l₂`, resolved by `as` within a section) have none. -/
def ctxRef (aw : Width) (narrow : Bool := false) : Ctx × ConstExpr → Option Ref
  | (c, e) =>
    if (constValue e).isSome then none else
    match c, e with
    | .rip, .sub t .after_current_instruction | .branch, .sub t .after_current_instruction =>
      (atomOf t).map fun (l, m, a) =>
        { sym := l, mod := m, field := .pcrel 4, inCode := true, branch := c == .branch,
          addend := a, eip := c == .rip && aw != .W64 }
    | _, .sub (.label _) (.label _) => none
    | c, e => (atomOf e).map fun (l, m, a) =>
      { sym := l, mod := m, field := ctxField aw narrow c, inCode := true, addend := a }

/-- The references of an instruction. -/
def instrRefList (i : Instr) : List Ref :=
  let aw := match i with | .regular aw .. | .avx aw .. => aw
  let br := match i with
    | .regular _ _ (.jcc _ l) _ =>
      [{ sym := l, mod := none, field := .pcrel 4, inCode := true, branch := true }]
    | .regular _ _ (.jrcxz l) _ =>
      [{ sym := l, mod := none, field := .pcrel 1, inCode := true, branch := true }]
    | _ => []
  -- `as` relaxes a `jcc` or a `jmp` to a label (`Elf.relaxCandidate`).
  let relaxable := match i with
    | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _) _) _ => true
    | _ => false
  (br ++ (instrConsts i).filterMap (ctxRef aw (isNarrowLea i))).map fun r =>
    if r.branch && relaxable then { r with relaxable := true } else r

/-- The reference of a data word of `n` bytes, if it has one (by `wordShape`). -/
def wordRef (n : Nat) (e : ConstExpr) : Option Ref :=
  match wordShape n e with
  | some (.abs l a) =>
    some { sym := l, mod := none, field := .abs n false, inCode := false, addend := a }
  | some (.pcRel l a) =>
    some { sym := l, mod := none, field := .pcrel n, inCode := false, addend := a }
  | some (.modified _ _ l _) =>
    let x := match e with | .sub x .before_current_instruction => x | x => x
    (modAddend x).map fun (m, _, _) =>
      { sym := l, mod := some m, field := if m.pcRelative then .pcrel 4 else .abs n true,
        inCode := false }
  | _ => none

/-- The initial-exec form the checker allows: `movq sym@gottpoff(%rip), %r` into a 64-bit
register, at a 64-bit address size, without addend, which GNU `ld` can relax to local-exec
(`movq $sym@tpoff, %r`; psABI TLS supplement). The other relaxable form, `addq
sym@gottpoff(%rip), %r`, is rejected: `ld` may rewrite it to a `lea`, which leaves the flags
unchanged, so the flags after it would depend on where `sym` is defined. -/
def isIeForm (i : Instr) : Bool :=
  let ie (a : AddrExpr) : Bool := match a with
    | { base := some .rip, idx := none, disp := .sub (.sym .gottpoff _) .after_current_instruction,
        seg := none } => true
    | _ => false
  match i with
  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem a))) false => ie a
  | _ => false

/-- Whether `d` is `leaq sym@m(%rip), %rdi` for some `sym` (the argument of `__tls_get_addr`). -/
def isTlsArg (m : SymModifier) (d : Kraken.Directive _root_.Instr _root_.ConstExpr) : Bool :=
  match d with
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.sym m' _) .after_current_instruction,
        seg := none }) false) => m' == m
  | _ => false

/-- The index of the first item at or after index `j` that is not a comment, if any. Comments
occupy no bytes and mean nothing, so the items a check reads as adjacent are the ones on either
side of any comments (`prevNonComment` the other way). -/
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

/-- Whether the items from index `i` of a section body are part of a dynamic TLS sequence in
which index `i` is the `leaq` (see the module documentation). Comments between the items of the
sequence are skipped (`nextNonComment`, `prevNonComment`): they add no bytes to it. -/
def tlsSequenceAt (items : Array Item) (i : Nat) (m : SymModifier) : Bool :=
  let get (j : Option Nat) : Option (Kraken.Directive _root_.Instr _root_.ConstExpr) :=
    match j.bind (items[·]?) with | some (.kraken d) => some d | _ => none
  let next (j : Nat) : Option Nat := nextNonComment items (j + 1)
  match m with
  | .tlsgd =>
    get (prevNonComment items i) == some (.byteArray Emit.gdPrefix) &&
      (get (some i)).any (isTlsArg .tlsgd) &&
      get (next i) == some (.byteArray Emit.gdInfix) &&
      get ((next i).bind next) == some Emit.tlsCall
  | .tlsld => (get (some i)).any (isTlsArg .tlsld) && get (next i) == some Emit.tlsCall
  | _ => true

end X86

/-! ## The checker -/

namespace Check
open VerifiedAsm.Check

/-- Whether the loader can apply a dynamic relocation in a section: allocated, writable and not
thread-local. -/
def dynRelocOk (sec : SectionName) : Bool :=
  sec.flags.alloc && sec.flags.write && !sec.isTls

/-- Whether a reference in section `sec` makes `ld` resolve a copyable symbol into a non-PIC
executable (`Symbol.copyable`): without modifier, not a branch target, in an allocated,
read-only, non-TLS section (code or read-only data). Against a shared library's data object,
`ld` then makes a copy (`R_X86_64_COPY`); in writable data it keeps dynamic relocations instead
(`R_X86_64_64`, `R_X86_64_PC32`, `R_X86_64_PC64`; observed with GNU `ld` 2.41 and 2.46 and
`-z text`), and in a non-allocated section, alone, it fails. -/
def forcesCopy (sec : SectionName) (r : Ref) : Bool :=
  r.mod.isNone && !r.branch && sec.flags.alloc && !sec.flags.write && !sec.isTls

/-- Whether a reference in section `sec` makes `ld` give a function of a shared library a
*canonical* PLT entry in a non-PIC executable (`Symbol.canonicalPlt`): without modifier, not a
branch target, absolute (`R_X86_64_32`, `_32S`, `_64`), in an allocated, read-only, non-TLS
section (code or read-only data): `movq $f`, `movl $f`, `.quad f` and `.long f` in `.rodata`.
`ld` then sets the executable's dynamic symbol to the PLT entry's address, which every module's
lookup of the name reaches (psABI, *Function Addresses*). PC-relative references in code
(`leaq f(%rip)`, `R_X86_64_PC32`), 64-bit PC-relative words (`.quad f - .`), branches and `@PLT`
references do not: `ld` resolves them to a PLT entry whose address the executable's dynamic
symbol does not record, so the shared libraries see the function's own address. A `.quad f` in
writable data alone stays a dynamic relocation (observed with GNU `ld` 2.41 and 2.46, `-z text`). A
`.long f - .` in data does give the entry its canonical address, but is not counted here. -/
def forcesCanonicalPlt (sec : SectionName) (r : Ref) : Bool :=
  forcesCopy sec r && r.field.isAbs

/-- Whether a direct reference to a copyable symbol that the program forces a copy of may be
checked like one to a direct symbol: not in a TLS section, and not a
32-bit absolute field in an allocated, writable section (`ld`: "relocation R_X86_64_32 against
symbol `s' can not be used when making a PDE object", also with the copy). Elsewhere, in writable
and in non-allocated sections included, the copy's address is fixed at link time. The same holds
of a function's canonical PLT entry (`forcesCanonicalPlt`). -/
def copyExempt (sec : SectionName) (r : Ref) : Bool :=
  !sec.isTls && !(sec.flags.alloc && sec.flags.write && r.field matches .abs 4 _)

/-- The addend bound of the references that rely on a copy relocation or a canonical PLT entry,
in fields of at most 32 bits: the range theorem's `a` (`LinkModel.SmallModel`,
`X86Asm.Link.Range`), `2 ^ 22`. The theorem assumes the reached addresses `S` (the copy, the PLT
entry) and the patched fields `P` lie in `[a, 2 ^ 31 - a)` under `nonPic`, and the fixup's addend
`|A| ≤ a`; then `S + A` fits `R_X86_64_32` and `_32S`, and `S + A - P` fits `R_X86_64_PC32`.
This `a` makes the window hold for the usual non-PIC layout: the psABI's small code model puts
every symbol below `2 ^ 31 - 2 ^ 24` (*Code Models*), and GNU `ld` maps a non-PIC executable
from `0x400000 = 2 ^ 22` (observed with GNU `ld` 2.41 and 2.46, `-no-pie`), so the PLT and the
copies lie above `2 ^ 22`. A bound on the addend alone does not do: `S + A` must fit, so
`movq $puts+2147483647` does not link (`ld`: "relocation truncated to fit"). -/
def addendBound : Nat := 2 ^ 22

/-- Whether the addend of `r`, as its fixup's, is within `addendBound`. For a PC-relative field
of an instruction the fixup's addend is `A` less the distance from the field to the end of the
instruction (below 16 bytes), so `|A| + 16 ≤ 2 ^ 22`; otherwise `|A| ≤ 2 ^ 22`. -/
def addendOk (r : Ref) : Bool :=
  r.addend.natAbs + (if r.inCode && r.field matches .pcrel _ then 16 else 0) ≤ addendBound

/-- The error of the code model's rules for one reference in section `sec`, if any (see the
module documentation): `si` describes its symbol. -/
def modelError? (cm : CodeModel) (iePic : Bool) (sec : SectionName) (si : SymInfo) (r : Ref) :
    Option ErrorKind :=
  let l := r.sym
  -- An absolute 64-bit data word in allocated, writable data: a dynamic relocation is allowed
  -- there.
  let dynWord := r.field == .abs 8 false && !r.inCode && dynRelocOk sec
  if r.eip && cm != .nonPic then some (.eipReference l) else
  match r.mod with
  | none =>
    -- A direct reference to a copyable symbol (`nonPic` only; `si.copy` already says the
    -- program forces a copy and has no branch or `@PLT` reference to the symbol, which would
    -- give it a canonical PLT entry instead, `Program.checkCodeModel`) resolves to a
    -- definition in the executable, so it is checked like one to a direct symbol: not in a
    -- TLS section, and not as an `R_X86_64_32` in an allocated, writable section (`ld` refuses
    -- it there, copy or not). A branch to it is refused: `si.copy` is false then. Likewise a
    -- direct reference to a function whose canonical PLT entry the program forces (`si.cplt`,
    -- `nonPic` only), a branch included, which reaches the entry; but a branch with an addend
    -- (`call f+1`) would jump into the PLT stub, not into the function (`ld` resolves it to
    -- `f@plt+1`), as for `@PLT` (`pltAddend`). Only the evidence fields count
    -- (`copyForced`, `cpltForced`: opted in and forced, set by `Program.checkCodeModel`), not
    -- eligibility (`copy`, `cplt`, which `SymInfo.of` sets from the symbol alone). Such a
    -- reference in a field of at most 32 bits must have an addend within the range theorem's
    -- bound (`addendOk`: `|A| ≤ 2 ^ 22`, as the fixup's), or `ld` need not fit it
    -- (`addendRange`).
    let relies := si.pre && (si.copyForced || si.cpltForced) && Check.copyExempt sec r
    if si.pre && si.cpltForced && r.branch && r.addend != 0 then some (.pltAddend l) else
    if relies && r.field.bytes ≤ 4 && !addendOk r then some (.addendRange l) else
    if si.pre && !relies then
      if dynWord then none
      else some (if si.nullable then .nullableDirect l else .preemptibleDirect l)
    -- `as` folds a same-section `w - .` word even for a weak `w`, which a strong definition
    -- elsewhere may replace at static link time.
    else if !r.inCode && r.field matches .pcrel _ && si.here && si.weak then
      some (.replaceableFolded l)
    -- `as` folds it, but `ld` may move or merge the entries of a mergeable section.
    else if r.resolvedByAs si then (if sec.flags.merge then some (.mergeFolded l) else none)
    else if r.field.bytes < 4 then some (.narrowReference l)
    else if cm != .nonPic && r.field.isAbs && !dynWord then some (.absoluteInPic l)
    else none
  | some .tpoff => if si.pre || cm == .pic then some (.tlsModel l "tpoff") else none
  | some .gottpoff =>
    -- Initial-exec needs a real static TLS allocation: not for a possibly absent weak symbol.
    if (cm == .pic && !iePic) || si.nullable then some (.tlsModel l "gottpoff")
    else if !r.inCode then some (.gottpoffForm l) else none
  -- An absent undefined weak symbol has no TLS module and offset.
  | some .tlsgd =>
    if si.nullable then some (.tlsModel l "tlsgd")
    else if r.inCode then none else some (.tlsSequence l)
  -- Local-dynamic only in shared libraries: in an executable `ld` relaxes the sequence to the
  -- thread pointer but leaves `@dtpoff` data words module-relative.
  | some .tlsld =>
    if si.pre || cm != .pic then some (.tlsModel l "tlsld")
    else if r.inCode then none else some (.tlsSequence l)
  | some .dtpoff =>
    -- In an executable `ld` rewrites `@dtpoff` in code to the offset from the thread pointer;
    -- it does the same to a `@dtpoff` word in an executable section (and a 64-bit one there
    -- fails to link), so data words are allowed only in non-executable sections.
    if si.pre || (r.inCode && cm != .pic) || (!r.inCode && sec.isCode) then
      some (.tlsModel l "dtpoff")
    else none
  | some .plt =>
    if !r.branch then some (.pltOutsideBranch l)
    -- `ld` resolves `call w@PLT` to an absent hidden weak `w` to the image base, not to 0.
    else if si.nullable then some (.nullableDirect l)
    else if r.addend != 0 then some (.pltAddend l) else none
  | some .got => none

/-- The entry rule's error for one reference in section `sec`, if any (`si` describes its
symbol): a GOT, PLT or TLS reference (`Ref.gotPltTls`) from a non-allocated section
(`SectionName.makesEntries`: GNU `ld` refuses those relocations there). The second field names
the modifier, `PLT` for a direct branch. -/
def entryError? (sec : SectionName) (si : SymInfo) (r : Ref) : Option ErrorKind :=
  if r.gotPltTls si && !sec.makesEntries then
    some (.nonAllocEntry r.sym ((r.mod.map toString).getD "PLT"))
  else none

/-- The code-model error of one reference in section `sec`, if any (see the module
documentation): `si` describes its symbol. The code model's rules first (`modelError?`), then
the entry rule (`entryError?`). -/
def refError? (cm : CodeModel) (iePic : Bool) (sec : SectionName) (si : SymInfo) (r : Ref) :
    Option ErrorKind :=
  (modelError? cm iePic sec si r).orElse fun _ => entryError? sec si r

/-- A GOT, PLT or TLS reference the code-model rules accept is in an allocated section. -/
theorem makesEntries_of_refError? {cm : CodeModel} {iePic : Bool} {sec : SectionName}
    {si : SymInfo} {r : Ref} (h : refError? cm iePic sec si r = none)
    (hr : r.gotPltTls si = true) :
    sec.makesEntries = true := by
  unfold refError? entryError? at h
  revert h
  cases modelError? cm iePic sec si r <;> cases sec.makesEntries <;> simp_all [Option.orElse]

/-- The code-model errors of one reference in section `sec`, at `pos`. -/
def refErrors (cm : CodeModel) (iePic : Bool) (pos : Pos) (sec : SectionName) (si : SymInfo)
    (r : Ref) : List CheckError :=
  (refError? cm iePic sec si r).toList.map (⟨pos, ·⟩)

end Check

/-- An upper bound on the encoded size of an instruction, shared by the link checker
(`Item.maxSize`) and the short-branch check of the phase-safe API (`Interface.maxSize`): a
`jrcxz` without `lock` is `E3 rel8` (2 bytes), `jecxz` (32-bit address size) `67 E3 rel8` (3);
the AST has no segment or REP prefix on it, and the checker rejects `lock`. Any other
instruction counts `maxInstrSize` (15, the architectural limit). -/
def instrMaxSize : Instr → Nat
  | .regular aw _ (.jrcxz _) false => if aw == .W32 then 3 else 2
  | _ => x86_64.maxInstrSize

/-- An upper bound on the encoded size of an item (as in `Check.sectionBounds`, with
instructions bounded by `instrMaxSize`), or `none` for an alignment beyond `maxLog2Align`
(which `Program.check` rejects; its span is unbounded). -/
def Item.maxSize : Item → Option Nat
  | .kraken (.instr i) => some (instrMaxSize i)
  | .kraken (.byteArray b) => some b.size
  | .kraken (.word w _) => some w
  | .kraken (.label _) => some 0
  | .zero n => some n
  | .align k _ => if k ≤ maxLog2Align then some (2 ^ k - 1) else none
  | .loc .. | .cfi _ | .comment _ | .comm _ => some 0

/-- Cumulative size bounds of a list of items: entry `k` bounds the size of the first `k` items
(`none` from an unbounded alignment on). One pass, so that span bounds are constant-time. -/
def cumBounds (items : List Item) : Array (Option Nat) :=
  items.foldl (init := #[some 0]) fun acc it =>
    acc.push (do let c ← acc.back?.join; let n ← it.maxSize; return c + n)

/-- A bound on the size of the items from index `lo` (inclusive) to `hi` (exclusive). -/
def spanBound (cum : Array (Option Nat)) (lo hi : Nat) : Option Nat := do
  let a ← cum[lo]?.join
  let b ← cum[hi]?.join
  return b - a

/-- Whether the narrow PC-relative field (`n` bytes) of the instruction at index `i` of section
fragment `si`, which `as` resolves to the label `l` (defined at `ldef`) with addend `a`,
provably holds the displacement: `l` is in the same fragment, and the largest distance the
items in between allow (`cum`; each instruction counting `maxInstrSize`, a `jrcxz` its 2 or 3 bytes,
the referring one included for a backward reference) is within the signed `n`-byte range. -/
def narrowInRange (cum : Array (Option Nat)) (si i n : Nat) (ldef : Option Check.LabelDef)
    (a : Int) : Bool :=
  match ldef.map (·.pos) with
  | some (Pos.item si' j) =>
    si' == si && match (if j > i then spanBound cum (i + 1) j else spanBound cum j (i + 1)) with
      | some d => if j > i then Field.fits (.pcrel n) 0 (d + a.natAbs)
                  else Field.fits (.pcrel n) (-(d + a.natAbs : Int)) 0
      | none => false
  | _ => false

/-- Whether the folded difference `a - b` in field `f` provably fits: with both labels in the
same fragment, by the span between them (and its sign); otherwise by the bound on their
section's size (`bounds`, from `Check.sectionBounds`). With `nonneg`, the difference must also
be provably non-negative: `a` at or after `b` in one fragment, or the span between them provably
empty (adjacent labels, difference zero). -/
def diffFits (cums : Array (Array (Option Nat))) (bounds : Std.HashMap String Nat)
    (defs : Std.HashMap String Check.LabelDef) (f : Field) (a b : Kraken.Label)
    (nonneg : Bool := false) : Bool :=
  match defs[a]?, defs[b]? with
  | some da, some db =>
    match da.pos, db.pos with
    | .item sa ja, .item sb jb =>
      if sa == sb then
        let cum := cums[sa]?.getD #[]
        if ja ≥ jb then (spanBound cum jb ja).any fun d => f.fits 0 d
        -- `a` before `b`: `a - b ≤ 0`, so with `nonneg` only a provably zero span (adjacent labels).
        else (spanBound cum ja jb).any fun d => if nonneg then d == 0 else f.fits (-(d : Int)) 0
      else
        let d : Int := bounds.getD da.sec.name 0
        !nonneg && f.fits (-d) d
    | _, _ => false
  | _, _ => false

/-- The references of an item: an instruction's, or a data word's. -/
def itemRefs (it : Item) : List Ref :=
  match it with
  | .kraken (.instr i) => X86.instrRefList i
  | .kraken (.word n e) => (X86.wordRef n e).toList
  | _ => []

open Check in
/-- The code-model errors of a program under `cm` (see the module documentation); `iePic`
allows initial-exec TLS in shared libraries, and `assumeCopy` (off by default) lets direct
references to copyable symbols rely on copy relocations, and `assumePlt` (off by default)
lets direct references to extern functions rely on canonical PLT entries, whole-link properties
the user guarantees (*Copy relocations* in the module documentation). Independent of
`Program.check`, which should also hold. -/
def Program.checkCodeModel (p : Program) (cm : CodeModel) (iePic : Bool := false)
    (assumeCopy : Bool := false) (assumePlt : Bool := false) : List CheckError :=
  let defs := (labelDefs p).1
  let idx := symIndex p.symbols
  let cums : Array (Array (Option Nat)) := (p.sections.map fun s => cumBounds s.items).toArray
  let bounds := sectionBounds p
  -- Copy relocations: the names some reference forces into the executable (`forcesCopy`), and
  -- those reached through a branch or `@PLT`, for which `ld` makes a canonical PLT entry
  -- instead of a copy, which the direct references would then reach; and canonical PLT
  -- entries: the names some reference gives one (`forcesCanonicalPlt`).
  -- Only with `assumeCopy` or `assumePlt` under `nonPic`: otherwise no symbol is copyable or
  -- has a canonical PLT entry here, and the scan is skipped.
  let scan := (assumeCopy || assumePlt) && cm == .nonPic
  let empty : Std.HashSet String := {}
  let (forced, viaPlt, pltForced) := if !scan then (empty, empty, empty)
    else p.sections.foldl (init := (empty, empty, empty))
    fun acc s => s.items.foldl (init := acc) fun acc it =>
      (itemRefs it).foldl (init := acc) fun (f, q, c) r =>
        (if Check.forcesCopy s.name r then f.insert r.sym else f,
         if r.branch || r.mod == some .plt then q.insert r.sym else q,
         if Check.forcesCanonicalPlt s.name r then c.insert r.sym else c)
  p.sections.zipIdx.flatMap fun (s, si) =>
    let arr := s.items.toArray
    let cum := cums[si]?.getD #[]
    s.items.zipIdx.flatMap fun (it, ii) =>
      let pos := Pos.item si ii
      let info := fun l =>
        let i := SymInfo.ofEntry defs cm s.name l idx[l]?
        { i with copyForced := assumeCopy && i.copy && forced.contains l && !viaPlt.contains l,
                 cpltForced := assumePlt && i.cplt && pltForced.contains l }
      let refs : List Ref := itemRefs it
      -- `as` computes `a - b` from the local definitions of `a` and `b`.
      let diffs : List (Kraken.Label × Kraken.Label) := match it with
        | .kraken (.instr i) => X86.instrDiffs i
        | .kraken (.word n e) => match X86.wordShape n e with
          | some (.diff a b) => [(a, b)]
          | _ => []
        | _ => []
      -- A narrow PC-relative field `as` resolves must hold the displacement.
      let narrow : List CheckError := match it with
        | .kraken (.instr _) => refs.filterMap fun r =>
          match r.field with
          | .pcrel n =>
            if n < 4 && r.mod.isNone && r.resolvedByAs (info r.sym) &&
                !narrowInRange cum si ii n defs[r.sym]? r.addend then
              some ⟨pos, .narrowReference r.sym⟩
            else none
          | .abs .. => none
        | _ => []
      -- A label difference `as` folds into an instruction field must fit it (data words: the
      -- structural checker). In the 8-bit immediates of shifts, `bt` and the like (`Ctx.imm8`)
      -- `as` rejects a negative value it knows when parsing ("operand type mismatch for `shl`"),
      -- so there the difference must be provably non-negative.
      let foldedRange : List CheckError := match it with
        | .kraken (.instr i) =>
          let aw := match i with | .regular aw .. | .avx aw .. => aw
          (X86.instrConsts i).filterMap fun
            | (c, .sub (.label a) (.label b)) =>
              if diffFits cums bounds defs (X86.ctxField aw (X86.isNarrowLea i) c) a b
                  (nonneg := c == .imm8) then none
              else some ⟨pos, .foldedOutOfRange a b⟩
            | _ => none
        | _ => []
      let ieForm : List CheckError := match it with
        | .kraken (.instr i) =>
          if refs.any (·.mod == some .gottpoff) && !X86.isIeForm i then
            refs.filterMap fun r =>
              if r.mod == some .gottpoff then some ⟨pos, .gottpoffForm r.sym⟩ else none
          else []
        | _ => []
      (refs.flatMap fun r =>
        refErrors cm iePic pos s.name (info r.sym) r ++
        match r.mod with
        | some m@(.tlsgd) | some m@(.tlsld) =>
          if r.inCode && !X86.tlsSequenceAt arr ii m then [⟨pos, .tlsSequence r.sym⟩] else []
        | _ => []) ++
      ieForm ++ narrow ++ foldedRange ++
      diffs.flatMap fun (a, b) =>
        [a, b].filterMap (fun x =>
          if (info x).pre then
            some ⟨pos, if (info x).nullable then .nullableDirect x else .preemptibleDirect x⟩
          else if (info x).weak then some ⟨pos, .replaceableFolded x⟩
          else none) ++
        -- `ld` may move or merge the entries of a mergeable section independently.
        (if defs[a]?.any (·.sec.flags.merge) || defs[b]?.any (·.sec.flags.merge) then
          [⟨pos, .mergeFolded a⟩] else [])

/-- `checkCodeModel` finds nothing. -/
def Program.codeModelOk (p : Program) (cm : CodeModel) (iePic : Bool := false)
    (assumeCopy : Bool := false) (assumePlt : Bool := false) : Bool :=
  (p.checkCodeModel cm iePic assumeCopy assumePlt).isEmpty

end X86Asm
