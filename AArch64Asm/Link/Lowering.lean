/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Model
public import AArch64Asm.Link.Range
public import VerifiedAsm.Layout
public import AArch64Asm.Program.CodeModel
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Sep
import Kraken.Tactics
import Kraken.SeparationTactics
import AArch64Asm.StepLemmas

/-!
# Lowering: every code model computes the binding

For each reference kind, the code `CodeModel` emits under `nonPic`, `pie` and `pic`
(`CodeModel.dataAddr`, `dataLoad`, `call`, `funcAddr`; `AArch64Asm.Program.CodeModel`) computes
what the reference binds to under the link model (`LinkCore.bind`), whichever access it uses:
`adrp` and `:lo12:`, or through the GOT. The AArch64 counterpart of `X86Asm.Link.Lowering`.

**Statements.** Code is run anywhere in a link unit `before ++ (code ++ rest)`: `before` and `rest`
are the rest of the unit, arbitrary, and define the symbols the direct accesses reach, before the
code or after it (Kraken resolves labels only within the program, here the whole unit). `RunsAt R
before code rest P Q` says that from every state satisfying `P`, the unit, linked against the
resolver `R` (`Kraken.AArch64.Executable.withResolver`), runs from the start of `code` (`addrOf
before.length`) to its end in a state satisfying `Q`, at Kraken's `addrOf (before.length +
code.length)`. (`Runs`, the same at the start of a unit, is what the GOT sequence lemmas state;
`RunsAt.of_fragment` lifts them, their labels being their own.) That end is the linked code's
fall-through only under a matching instruction layout (4 bytes per instruction, `A64Layout`): the
address and load theorems are generic in the layout, so carrying them over to linked code needs that
too, and then the end is `start + 4 k` for `k` instructions from the sequence's own start `addrOf
before.length`, whatever `before` holds (`addrOf_instrs`, at index `before.length`).
The address and load theorems give the final state exactly:
the state before, with the destination register set (so every other register, `sp`, the flags
and memory are unchanged). Like the range theorem (`AArch64Asm.Link.Relocs`) they are relative to
the model: they are about Kraken's run of the program under the model's values, and say nothing
of the linked image beyond the image assumption documented there. Kraken evaluates the GOT and
page operands as exact 64-bit arithmetic, with no reach check, so that the linked instructions
compute the same addresses needs the range theorem's premises as well
(`CheckedProgram.relocs_ok`: each fixup in reach, a scaled `:lo12:` aligned); GNU `ld` silently
wraps an out-of-range `ADR_GOT_PAGE`, so a filled slot alone is not enough for the linked code.
They assume:

* the image is mapped as laid out: the layout's labels are the unit's definitions
  (`hplace : ∀ l, label? l = M.defAddr l`), and the model is well formed (`LinkCore.Wf`).
  `hplace` is about the unit's own labels only: the run-time address of a binding outside the
  unit (another module's, an interposing definition: `M.bind`, `M.got`) is the image
  assumption's;
* for GOT accesses, the loader (or `ld`, statically) filled the symbol's GOT slot with the address
  the reference computes (`LinkModel.GotReady`, `GotFilled`): its binding, or 0 for a nullable
  name nothing binds (`LinkModel.addrValue`, the address form of `absValue`);
* for a `bl`, the call-resolution assumption (`Veneer`): the target `ld` resolved the call to
  (the definition, its PLT entry or a veneer) reaches the binding, changing only `x16`, `x17`
  and the flags.

A name that is not nullable must have a binding (`addrValue` is `none` otherwise), so a missing
lookup is never read as 0.

Kraken does not model alignment, so the theorems hold whatever `aligned` says (`dataLoad`), and
Kraken computes the address `page + lo12` in 64 bits either way. The direct load's scaled
`:lo12:` needs the target 8-aligned to be encodable; that is not these theorems' concern, and not
the checker's alone either. `Interface.lo12AlignErrors` checks the program's own layout, which
gives the alignment for the program's labels and common symbols only together with a separate
linked-placement obligation, `CheckedProgram.relocs_ok`'s `LinkModel.PlacedFor` premise (also
named `hplace` there, but not this file's `hplace`, which only equates Kraken's labels with
`M.defAddr`): the label linked at its layout offset modulo the access size, the common symbol
at a multiple of it. A common symbol that another object's definition replaces, at 4 modulo 8,
passes the check but fails `PlacedFor`, and `hext` does not apply to it either, since the program
still declares it common. For a name whose final address the checker does not know (a copied
object, another object's hidden definition) the alignment is `relocs_ok`'s `hext`. Nor do the
theorems
check that the page displacement is in range: that is the range theorem's.

The theorems hold for every destination register. Kraken's `kstep` does not compute with a symbolic
register (`docs/KRAKEN.md`, gap A1), so each GOT sequence lemma does `cases r` and runs the same
script for each of the 31 registers. The direct sequences (`pageAddr_at`, `pageLoad_at`,
`pageAddrLoad_at`) are stepped by hand instead (`step_at_withResolver`), at any index of any
program, with a symbolic register (`setRegOrZr_reg` and its kin), because `kstep` could not run them
in the middle of a unit with an unknown `before`. The whole file takes well under a minute, with no
raised `maxHeartbeats`. `kstep` cannot step the nullable call's `cbz x16, skip` either: it resolves
the label `skip`, a variable, with a proof that the kernel rejects (gap L2), so `gotCall_runs` steps
it by hand.

An indirect name (`LinkCore.pre`: preemptible, or an undefined weak name that may be 0) is reached
through its GOT slot for an address or a load, so the theorems cover a binding to another module and
a null binding alike (a load from an absent weak name reads address 0, which the theorems do not
model: `dataLoad_correct` needs a binding). A call is a `bl`, except to a nullable name, which goes
through its GOT slot and is skipped when the slot holds 0 (`call_correct`). The emitter chooses by
nullability, not preemptibility, and where a `bl` goes is decided at the linked call site, not in
the referring object: a preemptible import that another object of the executable defines gets a
direct `bl` to that definition, one bound in another module goes through a PLT entry. So `T` is
whatever the linked site's `bl` targets. A name bound to a definition in the unit although
preemptible (`LinkCore.inUnit`: a definition from another object of the executable, or a copy
relocation or a function's canonical PLT entry in a non-PIC executable) may also be reached
directly: `dataAddr_copy_correct`, `dataLoad_copy_correct` and `funcAddr_plt_correct` show that the
direct sequences then compute the same binding as the GOT access.

**What a `bl` is in the model.** Kraken's `bl sym` branches to the program's label `sym`, but
`ld` resolves the call per call site, to a target `T` that need not be the label: the definition
in reach, its PLT entry, or a veneer near the call (`LinkModel.relocSym`). So the theorems run the
call as linked, `linkedCall`: the `bl` with its `R_AARCH64_CALL26` relocation resolved, a branch
by `off` from its own address `P` (`Seq.blRel`). `off` is the decoded signed byte displacement,
not the instruction's `imm26` (which is `off / 4`: a target at `P + 16` is `off = 16`, `imm26 =
4`). `LinkModel.Call26At` ties `off` to the site: it is the relocation's value for the site's
symbol value (`relocSym`, A = 0, `relocSym_call26`) and fits `CALL26` (`RelocKind.call26.Fits`:
±128 MiB, a multiple of 4), so `P + off` is the site's target `T` (`Call26At.target`). `Fits` is
a premise the caller establishes for the site, not a guarantee of the tools: GNU `ld` drops the
low bits of a misaligned target rather than refusing it, and a same-section local branch that
`as` resolves itself has no relocation for `ld` to veneer (the checker's branch-target rules,
`docs/ASM-aarch64.md`, "Branch targets", are what keep a checked program's own branches in
reach and aligned). The GOT call is as emitted (`linkedCall_branch`,
`linkedCall_gotCall`, `linkedCall_length`). The call theorems take the AArch64 layout
(`A64Layout`): every instruction 4 bytes and at a multiple of 4 (Kraken's layout guarantees
neither, gap A5), so the call is at an address A64 could fetch from, its return address is
`P + 4` or
`P + 16` (`linkedCall_end`), and a resolved target is 4-aligned too (`Call26At.target_aligned`).

The call sits anywhere in its link unit, `before ++ (linkedCall … ++ rest)` (`callUnit`), at `P =
addrOf before.length` (`Eventually.lift_mid`), and `Veneer` is over that whole executable, so a PLT
entry or a veneer may be modelled before the call (`.plt` usually precedes `.text`) or after it.
Executed stub code must be representable there, as Kraken AArch64 instructions: `Veneer` is not an
opaque summary of a transfer but a run of that executable, guarded so that it stops at the first
visit to the binding (`Eventually (stepUntil E a)`: a stub that reaches `a` with an argument
register clobbered and comes back later with it restored does not satisfy it), so a stub Kraken
cannot express (an authenticating `-z pac-plt` entry, with `autia1716`) cannot be traversed in the
model at all.
`call_correct` reaches the model's address `a`, the binding (`M.bind sym`), and takes no
`hplace`: that the image's selected binding is at `a` is the image assumption's. Only
`call_direct_correct` takes `hplace`, and only for the unit's own labels (the label `sym` at
`M.defAddr sym`); when another module interposes a definition, the unit's label can be at
`M.defAddr sym` while the call reaches a different `M.bind sym`. `Veneer` then says that `T`
reaches the binding. That covers every resolution: a call in reach of the unit's definition
(`call_direct_correct`, `Veneer.refl`), a far call through a veneer to it, a call through a
resolved PLT entry (to another module's definition, or to an interposing one of a preemptible
name the unit defines), with the PLT entry or the veneer modelled at `T`.

**What the theorems do not cover.**

* Calls with an addend. The calls the emitters make have addend 0 (`CodeModel.call`): the range
  theorem's addend-aware targets (`PLT(l) + A`, an offset of `A` from the stub's entry; a veneer
  for `l + A`) are not what these theorems take, and a `bl ext+4` that `ld` sends to `ext@plt+4`
  is not claimed to reach `ext`'s binding plus 4.
* The first call through a lazily bound PLT entry, whose resolver updates `.got.plt` before
  reaching the function, and leaves it updated: `Veneer` keeps memory at the arrival, so it
  describes an entry whose slot is already resolved (`-z now`, or once the resolver has written
  it, which it does not with glibc's `LD_BIND_NOT`).
* The body behind a canonical PLT entry. The binding is the callable address: for a function
  given a canonical PLT entry in a non-PIC executable (`LinkCore.inUnit`) it is the entry, and
  the call theorems reach the entry (with `Veneer.refl` for a `bl` resolved to it), not the
  function's code behind it.
* Calls that bypass the canonical PLT entry: a shared object calling the function through its own
  PLT (`R_AARCH64_JUMP_SLOT` does not use the canonical symbol value) reaches the body, not
  `M.bind`, and is outside the single-binding model.
* `STT_GNU_IFUNC`. A program cannot define one (`SymType` has no such type), but a name it
  imports may be one in the object that defines it. The model has one address per name, while
  an IFUNC's symbol value (its resolver) is not its callable address (for a non-PIE executable,
  a PLT entry), so the theorems assume no name the sequences reach is bound to an
  `STT_GNU_IFUNC` definition: a whole-link requirement, the user's, like the forms `ld` refuses
  against one (`docs/ASM-aarch64.md`, "Code models on AArch64").
* Traversing a PAC-enabled PLT entry (`-z pac-plt`): the AArch64 SysV ABI signs the `.got.plt`
  slot and the entry authenticates it with `autia1716`, which Kraken's instruction type lacks.
  `Veneer` is a run of the Kraken executable, so leaving the instruction out does not supply the
  steps: a call through such an entry to a different address is outside the faithful model. A
  call whose binding is the entry itself (`Veneer.refl`, stopping at the entry) is a separate
  case, which the theorems cover.
* A load from an absent weak name (address 0), and a GOT load whose binding overlaps its own
  slot (`dataLoad_correct`).
* Run-time alignment checking: the final `ldr Xd, [Xd]` of the GOT load and of the
  `aligned := false` direct load reads the 8 bytes at the binding whatever its alignment, so for
  an unaligned binding the linked code also needs the run-time environment to permit unaligned
  accesses (alignment checking off, `SCTLR_EL1.A` clear, normal memory); the range theorem's
  alignment premise is about the scaled relocation only.
* BTI enforcement: Kraken executes `bti` as a no-op and checks no landing pad, so on a
  BTI-guarded page an indirect hop on the real path (the GOT call's `blr x16`, a stub's `br`)
  also needs a compatible landing instruction at its target (PLAN.md, the `--bti` bit of
  `GNU_PROPERTY_AARCH64_FEATURE_1_AND`), which neither Kraken nor these theorems check.
* Access permissions: Kraken's `require_exec_access` and `require_read_access` always succeed
  (`Effects.All` follows their continuation unconditionally), so the theorems check no page
  permission. Applying them to an image also needs execute permission for the sequence and for
  any stub the call goes through, and read permission for the GOT slots and the data loaded: a
  direct load from an execute-only page, say, meets every premise here and still faults.
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Link
open Kraken.AArch64
namespace AArch64Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open _root_.AArch64Asm.Link.LinkModel

/-- `code`, at the start of the link unit `code ++ rest` linked against `R`, runs from every state
`s` satisfying `P` to its end, in a state `s'` with `Q s s'`: the form of the GOT sequence
lemmas; the theorems state `RunsAt`, anywhere in the unit (see the module documentation). -/
def Runs (R : SymbolResolver) (code rest : Code) [WellFormedLayout (code ++ rest)]
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 (Executable.withResolver (code ++ rest).toExecutable R))
    (fun st => st.pc = (code ++ rest).toExecutable.addrOf code.length ∧ Q s st.data)
    ⟨s, (code ++ rest).toExecutable.startAddr⟩

/-! ## The instruction sequences, written out

Kraken's `kstep` needs the instructions literally; each is the corresponding `Emit` sequence
(`rfl`). -/

namespace Seq

/-- `adrp Xd, sym; add Xd, Xd, :lo12:sym`. -/
def pageAddr (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩,
   .instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
    (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩]

/-- `adrp Xd, :got:sym; ldr Xd, [Xd, :got_lo12:sym]` (`Emit.gotLoad`). -/
def gotAddr (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.pg_hi21 (.sym .got sym))⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.sym .got sym), index := none } })⟩]

/-- `adrp Xd, sym; ldr Xd, [Xd, :lo12:sym]`. -/
def pageLoad (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.label sym), index := none } })⟩]

/-- `adrp Xd, sym; add Xd, Xd, :lo12:sym; ldr Xd, [Xd]`. -/
def pageAddrLoad (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩,
   .instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
    (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64, off := .imm { imm := .int64 0, index := none } })⟩]

/-- `adrp Xd, :got:sym; ldr Xd, [Xd, :got_lo12:sym]; ldr Xd, [Xd]`. -/
def gotLoad (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.pg_hi21 (.sym .got sym))⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.sym .got sym), index := none } })⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64, off := .imm { imm := .int64 0, index := none } })⟩]

/-- `bl sym`. -/
def bl (sym : Kraken.Label) : Code :=
  [.instr ⟨.W64, .BL (.label sym)⟩]

/-- The linked `bl`: its `R_AARCH64_CALL26` relocation resolved, a branch by `off` bytes from its
own address. `off` is the decoded signed byte displacement (`imm26 * 4`), not `imm26`. -/
def blRel (off : Int64) : Code :=
  [.instr ⟨.W64, .BL (.int64 off)⟩]

/-- `adrp x16, :got:sym; ldr x16, [x16, :got_lo12:sym]; cbz x16, skip; blr x16; skip:`. -/
def gotCall (sym skip : Kraken.Label) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg .X16) .W64) (.pg_hi21 (.sym .got sym))⟩,
   .instr ⟨.W64, .LDR (.low (.reg .X16) .W64)
    (.addr { base := .low (.reg .X16) .W64,
             off := .imm { imm := .lo12 (.sym .got sym), index := none } })⟩,
   .instr ⟨.W64, .CBZ (.low (.reg .X16) .W64) (.label skip)⟩,
   .instr ⟨.W64, .BLR (.low (.reg .X16) .W64)⟩,
   .label skip]

example (sym : Kraken.Label) (r : XReg) : Emit.addrSeq .pageLo12 sym r = pageAddr sym r := rfl
example (sym : Kraken.Label) (r : XReg) : Emit.addrSeq .got sym r = gotAddr sym r := rfl
example (sym : Kraken.Label) (r : XReg) : Emit.loadSeq .pageLo12 sym r true = pageLoad sym r := rfl
example (sym : Kraken.Label) (r : XReg) :
    Emit.loadSeq .pageLo12 sym r false = pageAddrLoad sym r := rfl
example (sym : Kraken.Label) (r : XReg) (al : Bool) : Emit.loadSeq .got sym r al = gotLoad sym r :=
  rfl
example (sym skip : Kraken.Label) : Emit.callSeq .branch sym skip = bl sym := rfl
example (sym skip : Kraken.Label) : Emit.callSeq .gotCall sym skip = gotCall sym skip := rfl

end Seq

/-- The call sequence `CodeModel.call` emits, as linked: a `bl sym` is the branch by `off`, the
decoded signed byte displacement its `CALL26` relocation was resolved to (`Seq.blRel`; the
target is `P + off`, the relocation's `S + A - P` with `A = 0`, `relocSym_call26`; the
instruction's `imm26` is `off / 4`); the GOT call is as emitted, its relocations being
the resolver's (`LinkModel.resolver`). -/
def linkedCall (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64) : Code :=
  match CodeModel.callAccess cm nullable with
  | .branch => Seq.blRel off
  | .gotCall => CodeModel.call cm nullable sym skip

/-- A `bl sym` is linked to the branch by `off`, its byte displacement. -/
theorem linkedCall_branch {cm : CodeModel} {nullable : Bool} (sym skip : Kraken.Label)
    (off : Int64) (h : CodeModel.callAccess cm nullable = .branch) :
    CodeModel.call cm nullable sym skip = Seq.bl sym ∧
      linkedCall cm nullable sym skip off = Seq.blRel off := by
  cases nullable
  · exact ⟨rfl, rfl⟩
  · simp [CodeModel.callAccess] at h

/-- The GOT call is linked as emitted. -/
theorem linkedCall_gotCall {cm : CodeModel} {nullable : Bool} (sym skip : Kraken.Label)
    (off : Int64) (h : CodeModel.callAccess cm nullable = .gotCall) :
    linkedCall cm nullable sym skip off = CodeModel.call cm nullable sym skip := by
  cases nullable
  · simp [CodeModel.callAccess] at h
  · rfl

/-- Linking keeps the directives, one for one: the linked call is the emitted one with the `bl`'s
label operand replaced by its resolved byte displacement, an instruction for an instruction. -/
theorem linkedCall_length (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label)
    (off : Int64) :
    (linkedCall cm nullable sym skip off).length =
      (CodeModel.call cm nullable sym skip).length := by
  cases nullable <;> rfl

/-- The `CALL26` field of a zero-addend `bl sym` at `P`: `S` is the call site's target
`T sym 0 P` (`LinkModel.relocSym`), so the relocation's value `S + A - P` is `T sym 0 P - P`, the
byte displacement `off` of `linkedCall` (the instruction's `imm26` is a quarter of it). -/
theorem relocSym_call26 (M : LinkModel) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (P : Int) (l : Kraken.Label) :
    M.relocSym null T 0 P .call26 l = T l 0 P := by
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- A label takes no space: the directive after it is at its address. -/
theorem addrOf_label_succ {p : Code} [l : Kraken.Layout p] {k : Nat} {lbl : Kraken.Label}
    (hk : p[k]? = some (.label lbl)) : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hc : p.toExecutable.program[k]? = some { directive := .label lbl, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hk]
  rw [p.toExecutable.addrOf_succ hc]
  simp [Kraken.Layout.size, hk]

/-- The AArch64 layout of a program: every instruction is 4 bytes (A64's fixed instruction size),
as `a64Layout` fixes it in `AArch64Asm.Feasibility.ConstPool`. Only indices holding an
instruction are constrained: labels, data and indices past the end may have any size the layout
gives them. Kraken's `Layout` allows any positive size (`docs/KRAKEN.md`, gap A5), so the call
theorems, whose return address is an instruction's end, take it as a premise. -/
def A64Sized (p : Code) [l : Kraken.Layout p] : Prop :=
  ∀ i ins, p[i]? = some (.instr ins) → l.instrSize i = 4

/-- **The AArch64 layout** of a link unit: every instruction 4 bytes (`A64Sized`) and at a
multiple of 4, where A64 can fetch it (`InstrAligned` in `AArch64Asm.Feasibility.JumpTable`).
Kraken's `Layout` guarantees neither (`docs/KRAKEN.md`, gap A5). -/
def A64Layout (p : Code) [l : Kraken.Layout p] : Prop :=
  A64Sized p ∧
    ∀ j ins, p[j]? = some (.instr ins) → (p.toExecutable.addrOf j).toBitVec.toNat % 4 = 0

/-- Under the AArch64 layout, an instruction is 4 bytes. -/
theorem addrOf_instr_succ {p : Code} [l : Kraken.Layout p] (h4 : A64Sized p) {k : Nat}
    {ins : Instr} (hk : p[k]? = some (.instr ins)) :
    p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k + 4 := by
  have hc : p.toExecutable.program[k]? = some { directive := .instr ins, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hk]
  rw [p.toExecutable.addrOf_succ hc]
  simp [Kraken.Layout.size, hk, h4 k ins hk]

/-- Under the AArch64 layout, `k` instructions from index `j` take `4 k` bytes: so the end of a
sequence of instructions (every address and load sequence, `Seq.*`) at `j = before.length`,
`RunsAt`'s final PC, is the linked fall-through `start + 4 k` from the sequence's own start
`addrOf j`, when the layout is the image's. Only the sequence's indices need be instructions:
`before` may hold labels and data. -/
theorem addrOf_instrs {p : Code} [l : Kraken.Layout p] (h4 : A64Sized p) (j : Nat) :
    ∀ {k : Nat}, (∀ i < k, ∃ ins, p[j + i]? = some (.instr ins)) →
      p.toExecutable.addrOf (j + k) = p.toExecutable.addrOf j + Int64.ofNat (4 * k)
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨ins, hi⟩ := hk k (Nat.lt_succ_self k)
    rw [← Nat.add_assoc, addrOf_instr_succ h4 hi,
      addrOf_instrs h4 j (fun i hi' => hk i (Nat.lt_succ_of_lt hi')),
      Int64.add_assoc, Nat.mul_succ, Int64.ofNat_add]
    rfl

/-- A call's link unit: `before`, the linked call, and `rest`; the call is at
`addrOf before.length`. -/
abbrev callUnit (before : Code) (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label)
    (off : Int64) (rest : Code) : Code :=
  before ++ (linkedCall cm nullable sym skip off ++ rest)

/-- The size of the linked call: 4 bytes for a `bl`, 16 for the GOT call. -/
def callBytes (cm : CodeModel) (nullable : Bool) : Int64 :=
  match CodeModel.callAccess cm nullable with
  | .branch => 4
  | .gotCall => 16

/-- Under the AArch64 layout, the linked call ends `callBytes` after its start: the return
address of the `bl` is `P + 4`, as A64's `BL` writes it, and that of the GOT call's `blr` the end
of the sequence, `P + 16`. -/
theorem linkedCall_end (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (rest : Code) [l : Kraken.Layout (linkedCall cm nullable sym skip off ++ rest)]
    (h4 : A64Sized (linkedCall cm nullable sym skip off ++ rest)) :
    (linkedCall cm nullable sym skip off ++ rest).toExecutable.addrOf
        (linkedCall cm nullable sym skip off).length =
      (linkedCall cm nullable sym skip off ++ rest).toExecutable.startAddr +
        callBytes cm nullable := by
  rw [← Kraken.Executable.addrOf_zero]
  cases nullable
  · exact addrOf_instr_succ h4 (k := 0) rfl
  · let q := linkedCall cm true sym skip off ++ rest
    show q.toExecutable.addrOf (4 + 1) = q.toExecutable.addrOf 0 + 16
    rw [addrOf_label_succ (p := q) (k := 4) rfl, addrOf_instr_succ (p := q) h4 (k := 3) rfl,
      addrOf_instr_succ (p := q) h4 (k := 2) rfl, addrOf_instr_succ (p := q) h4 (k := 1) rfl,
      addrOf_instr_succ (p := q) h4 (k := 0) rfl]
    simp only [Int64.add_assoc]
    rfl

/-- **The call site's resolution**: a zero-addend `bl sym` at `P` was resolved to the signed byte
displacement `off` (not `imm26`, which is `off / 4`). With `S` the symbol value
`LinkModel.relocSym` gives the site (its target `T sym 0 P`, `relocSym_call26`: the definition in
reach, the PLT entry or a veneer; for a branch `as` resolves itself, a definition in the same
section, the label), `off` is `CALL26`'s value `S + A - P` in 64-bit arithmetic
(`RelocKind.value`), and it fits (`RelocKind.call26.Fits`: within ±128 MiB, a multiple of 4).
**A premise, not a tool guarantee**: the caller establishes it for the site. GNU `ld` drops the
low bits of a misaligned target instead of refusing the branch (`docs/ASM-aarch64.md`, "Branch
targets"), and a same-section local branch `as` resolves has no relocation for `ld` to send
through a veneer; the theorems cover only sites whose final displacement satisfies `Fits`. -/
def LinkModel.Call26At (M : LinkModel) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (P : Int64) (sym : Kraken.Label) (off : Int64) :
    Prop :=
  ∃ S, M.relocSym null T 0 P.toInt .call26 sym = some S ∧
    off.toInt = Encode.RelocKind.call26.value S P.toInt ∧ Encode.RelocKind.call26.Fits off.toInt

/-- The resolved branch reaches the site's target: `P + off` is `T sym 0 P` (as an address, modulo
`2 ^ 64`). -/
theorem LinkModel.Call26At.target {M : LinkModel} {null : Kraken.Label → Bool}
    {T : Kraken.Label → Int → Int → Option Int} {P : Int64} {sym : Kraken.Label} {off : Int64}
    (h : M.Call26At null T P sym off) :
    ∃ S, T sym 0 P.toInt = some S ∧ P + off = Int64.ofInt S := by
  obtain ⟨S, hS, hoff, -⟩ := h
  refine ⟨S, by rw [← relocSym_call26 M null T P.toInt sym]; exact hS, ?_⟩
  rw [Encode.RelocKind.value_eq_bmod] at hoff
  simp only [Encode.RelocKind.exact, Encode.RelocKind.pcrel, ↓reduceIte] at hoff
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_ofInt]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt]
  simp only [Int64.toInt_toBitVec, hoff]
  rw [Int.add_bmod_bmod]
  congr 1
  omega

/-- The resolved branch's target is 4-aligned when the branch is: `CALL26`'s field is a multiple
of 4 (`RelocKind.call26.Fits`). -/
theorem LinkModel.Call26At.target_aligned {M : LinkModel} {null : Kraken.Label → Bool}
    {T : Kraken.Label → Int → Int → Option Int} {P : Int64} {sym : Kraken.Label} {off : Int64}
    (h : M.Call26At null T P sym off) (hP : P.toBitVec.toNat % 4 = 0) :
    (P + off).toBitVec.toNat % 4 = 0 := by
  obtain ⟨-, -, -, hfit⟩ := h
  simp only [Encode.RelocKind.Fits] at hfit
  have hi := BitVec.toInt_eq_toNat_cond off.toBitVec
  have hlt := off.toBitVec.isLt
  rw [Int64.toBitVec_add, BitVec.toNat_add]
  simp only [Int64.toInt] at hfit
  split at hi <;> omega

/-- The run of `code`, alone, is a run of `before ++ (code ++ rest)`: the instructions at `code`'s
addresses are the same, whatever comes before and after it. `hbound`: every label `code` uses is
its own. -/
theorem Eventually.lift_mid (R : SymbolResolver) (before code rest : Code)
    [l : WellFormedLayout (before ++ (code ++ rest))]
    (hbound : Program.usedLabels code ⊆ Kraken.Program.labels code) {post : MachineState → Prop}
    {init : MachineState}
    (h : letI : WellFormedLayout code :=
        @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
      Eventually (step1 (Executable.withResolver code.toExecutable R)) post init) :
    Eventually (step1 (Executable.withResolver (before ++ (code ++ rest)).toExecutable R)) post
      init := by
  letI l₂ : WellFormedLayout (code ++ rest) := WellFormedLayout.drop before
  letI l₁ : WellFormedLayout code := WellFormedLayout.take code (p₂ := rest)
  refine Eventually.mono_of_zeroSizePrefix R (fun lbl a ha => ?_) hbound (fun pc hpc => ?_) h
  · exact Kraken.labels_append_right_subset before (code ++ rest) lbl a
      (Kraken.labels_append_left_subset code rest lbl a ha)
  · have h1 := Kraken.Program.directivesAtAddress_append_left code rest pc hpc
    have hpc' : Kraken.Program.ContainsAddr (code ++ rest) pc := by
      obtain ⟨off, hoff, hpc⟩ := hpc
      refine ⟨off, ?_, hpc⟩
      have := Kraken.Program.size_append code rest (layout := l₂.toLayout)
      omega
    obtain ⟨pre, h2, hz⟩ :=
      Kraken.Program.directivesAtAddress_append_right before (code ++ rest) pc hpc'
    exact ⟨pre, h2.trans (by rw [h1]), hz⟩

/-! ## Each sequence

Each theorem is for every destination register `r`: `cases r` and the same script for each (the
direct sequences, stepped by hand with a symbolic register, are after this section). -/

section Sequences

variable (R : SymbolResolver) (sym : Kraken.Label) (rest : Code)

/-- `adrp :got:` and `ldr :got_lo12:` leave the contents of `sym`'s GOT slot in `r`. -/
theorem gotAddr_runs (r : XReg) [l : WellFormedLayout (Seq.gotAddr sym r ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (Rest : DataMem → Prop) :
    Runs R (Seq.gotAddr sym r) rest (fun s => s.dmem =⋆ GotFilled slot a ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg r a.toBitVec }) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
          SymbolResolver.symbol!_of_symbol? hslot, page_add_lo12']
        exact h_mem
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes_u]
    rfl

/-- The address of `sym` from its GOT slot, then `ldr [r]`: the 64 bits at that address, in
`r`. The slot and the 8 bytes at `a` are disjoint (`⋆`): an `a` overlapping the slot is not
covered. -/
theorem gotLoad_runs (r : XReg) [l : WellFormedLayout (Seq.gotLoad sym r ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (v : UInt64) (Rest : DataMem → Prop) :
    Runs R (Seq.gotLoad sym r) rest
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg r v.toBitVec }) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
          SymbolResolver.symbol!_of_symbol? hslot, page_add_lo12']
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [load_bytes_u, add_ofInt_zero,
          BitVec.extractLsb'_eq_self, show a.toUInt64.toBitVec = a.toBitVec from rfl]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes_u]

/-- The linked `bl`, by `off`, branches to its own address plus `off`, with the return address,
the next instruction's, in `x30`. -/
theorem blRel_runs (off : Int64) [l : WellFormedLayout (Seq.blRel off ++ rest)]
    (s : MachineData) :
    let ret := (Seq.blRel off ++ rest).toExecutable.addrOf (Seq.blRel off).length
    Eventually (step1 (Executable.withResolver (Seq.blRel off ++ rest).toExecutable R))
      (fun st => st.pc = (Seq.blRel off ++ rest).toExecutable.startAddr + off ∧
        st.data = { s with regs := s.regs.setXReg .X30 ret.toBitVec })
      ⟨s, (Seq.blRel off ++ rest).toExecutable.startAddr⟩ := by
  intro ret
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [ofInt_int64_toInt]
  rfl

/-- The call through the GOT: with `a`, the contents of `sym`'s slot, in `x16`, the sequence is
skipped when `a` is 0 (control at its end), and otherwise `blr x16` branches to `a`, with the
return address, the end of the sequence, in `x30`. -/
theorem gotCall_runs (skip : Kraken.Label) [l : WellFormedLayout (Seq.gotCall sym skip ++ rest)]
    (slot a : Int64) (hslot : R.symbol? .got sym = some slot) (Rest : DataMem → Prop)
    (s : MachineData) (h_mem : s.dmem =⋆ GotFilled slot a ⋆ Rest) :
    let ret := (Seq.gotCall sym skip ++ rest).toExecutable.addrOf (Seq.gotCall sym skip).length
    Eventually (step1 (Executable.withResolver (Seq.gotCall sym skip ++ rest).toExecutable R))
      (fun st => if a = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 a.toBitVec }
        else st.pc = a ∧
          st.data = { s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec })
      ⟨s, (Seq.gotCall sym skip ++ rest).toExecutable.startAddr⟩ := by
  intro ret
  have h4 : (Seq.gotCall sym skip ++ rest).toExecutable.addrOf 4 = ret :=
    (addrOf_label_succ (p := Seq.gotCall sym skip ++ rest) (k := 4) (lbl := skip) rfl).symm
  -- `kstep` cannot resolve the label `skip`, a variable (its proof of the label's index does
  -- not check in the kernel), so the `cbz` is stepped by hand.
  have hskip : (Seq.gotCall sym skip ++ rest).toExecutable.labels.label? skip =
      some ((Seq.gotCall sym skip ++ rest).toExecutable.addrOf 4) :=
    Kraken.label?_eq_some_addrOf (by simp [Seq.gotCall, List.findIdx?_cons])
  -- The GOT load (`gotAddr`), into `x16`.
  have h1 := gotAddr_runs R sym ((Seq.gotCall sym skip).drop 2 ++ rest) .X16 (l := l) slot a hslot
    Rest s h_mem
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨s1, pc⟩ ⟨hpc, hs1⟩
  dsimp only at hpc hs1
  subst hpc hs1
  refine step_at_withResolver R (p := Seq.gotCall sym skip ++ rest) (k := 2) rfl ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, getXReg_setXReg_self,
    ConstExpr.evalBranchTarget, ConstExpr.interp!, Labels.label!_of_label? hskip]
  by_cases ha : a = 0
  · have hc : (a.toBitVec.take RegWidth.W64.bits == 0) = true := by
      simp [ha, BitVec.take, RegWidth.bits]
    simp only [ite_eq_left ha, ite_eq_left hc]
    exact Eventually.done _ ⟨h4, rfl⟩
  · have hc : ¬(a.toBitVec.take RegWidth.W64.bits == 0) = true := by
      simpa [RegWidth.bits, BitVec.take, ← Int64.toBitVec_inj] using ha
    simp only [ite_eq_right ha, ite_eq_right hc]
    sym =>
    kstep
    tactic =>
    refine .done _ ⟨?_, ?_⟩
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [ofInt_int64_toInt, h4]

end Sequences

/-- Writing `Xr` through Kraken's operand form is `setXReg` (no `cases r`: gap A1). -/
theorem setRegOrZr_reg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setRegOrZr (.low (.reg r) .W64) v = regs.setXReg r v := by
  cases r <;> rfl

theorem setRegOrSp_reg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setRegOrSp (.low (.reg r) .W64) v = regs.setXReg r v := by
  cases r <;> rfl

theorem getRegOrSp_reg (regs : Reg64s) (r : XReg) :
    regs.getRegOrSp (.low (.reg r) .W64) = (regs.getXReg r).toBitVec := by
  simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take, RegWidth.bits]

theorem setXReg_setXReg (regs : Reg64s) (r : XReg) (v w : BitVec 64) :
    (regs.setXReg r v).setXReg r w = regs.setXReg r w := by
  cases r <;> rfl

/-- `page_add_lo12` as Kraken's symbolic step leaves it. -/
theorem page_add_lo12_bv (a : Int64) :
    (a.toBitVec &&& ~~~4095#64) + (Int64.ofNat (a.toBitVec &&& 4095#64).toNat).toBitVec =
      a.toBitVec := by
  have h := page_add_lo12 a
  have h1 : BitVec.ofInt 64 a.toInt = a.toBitVec := BitVec.ofInt_toInt
  have h2 : (~~~4095#64 : BitVec 64) = 18446744073709547520#64 := by decide
  rw [h1, ofInt_int64_toInt] at h
  rw [h2]; exact h

theorem ofInt_signed_add (x : BitVec 64) (n : Int) :
    BitVec.ofInt 64 (x.signed + n) = x + BitVec.ofInt 64 n := by
  rw [BitVec.ofInt_add]; simp [BitVec.signed]

/-- `adrp` and `add :lo12:` at index `k` of any program `p` leave the address of the label `sym`
(of `p`, wherever it is) in `r`. Stepped by hand (`step_at_withResolver`), so the sequence may be
anywhere in its unit and `sym` defined before it or after it. -/
theorem pageAddr_at (R : SymbolResolver) (sym : Kraken.Label) (r : XReg) (p : Code)
    [l : WellFormedLayout p] (k : Nat)
    (hk : p[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩))
    (hk1 : p[k+1]? = some (.instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
    (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩))
    (a : Int64) (hl : p.toExecutable.labels.label? sym = some a) (s : MachineData) :
    Eventually (step1 (Executable.withResolver p.toExecutable R))
      (fun st => st.pc = p.toExecutable.addrOf (k + 2) ∧
        st.data = { s with regs := s.regs.setXReg r a.toBitVec })
      ⟨s, p.toExecutable.addrOf k⟩ := by
  have hl' := Labels.label!_of_label? hl
  refine step_at_withResolver R hk ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    ConstExpr.interp!, hl']
  refine step_at_withResolver R hk1 ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  refine .done _ ⟨rfl, ?_⟩
  simp only [setRegOrZr_reg, setRegOrSp_reg, getRegOrSp_reg, getXReg_setXReg_self, setXReg_setXReg,
    ExtOrImmReg.interp, ConstExpr.interp!, hl', ofInt_int64_toInt]
  rw [page_add_lo12_bv]

/-- `adrp` and `ldr :lo12:` at index `k` of any program `p` load the 64 bits at the label `sym`
into `r`. -/
theorem pageLoad_at (R : SymbolResolver) (sym : Kraken.Label) (r : XReg) (p : Code)
    [l : WellFormedLayout p] (k : Nat)
    (hk : p[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩))
    (hk1 : p[k+1]? = some (.instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.label sym), index := none } })⟩))
    (a : Int64) (hl : p.toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) (s : MachineData) (h_mem : s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest) :
    Eventually (step1 (Executable.withResolver p.toExecutable R))
      (fun st => st.pc = p.toExecutable.addrOf (k + 2) ∧
        st.data = { s with regs := s.regs.setXReg r v.toBitVec })
      ⟨s, p.toExecutable.addrOf k⟩ := by
  have hl' := Labels.label!_of_label? hl
  refine step_at_withResolver R hk ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    ConstExpr.interp!, hl']
  refine step_at_withResolver R hk1 ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  simp only [AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    setRegOrZr_reg, getRegOrSp_reg, getXReg_setXReg_self, ConstExpr.interp!, hl', ofInt_int64_toInt]
  rw [ofInt_signed_add, ofInt_int64_toInt, page_add_lo12_bv,
    load_sep { s with regs := s.regs.setXReg r (a.toBitVec &&& ~~~4095#64) } _ _ _ v.toBytes Rest
      h_mem (UInt64.toBytes_length _)]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setRegOrZr, setRegOrZr_reg,
    setXReg_setXReg]
  refine .done _ ⟨rfl, ?_⟩
  simp only [load_bytes_u]

/-- The address of the label `sym`, then `ldr [r]`, at index `k` of any program `p`: the 64 bits
at `sym`, in `r`. -/
theorem pageAddrLoad_at (R : SymbolResolver) (sym : Kraken.Label) (r : XReg) (p : Code)
    [l : WellFormedLayout p] (k : Nat)
    (hk : p[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩))
    (hk1 : p[k+1]? = some (.instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
    (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩))
    (hk2 : p[k+2]? = some (.instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64, off := .imm { imm := .int64 0, index := none } })⟩))
    (a : Int64) (hl : p.toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) (s : MachineData) (h_mem : s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest) :
    Eventually (step1 (Executable.withResolver p.toExecutable R))
      (fun st => st.pc = p.toExecutable.addrOf (k + 3) ∧
        st.data = { s with regs := s.regs.setXReg r v.toBitVec })
      ⟨s, p.toExecutable.addrOf k⟩ := by
  refine eventually_trans _ _ _ _ (pageAddr_at R sym r p k hk hk1 a hl s) ?_
  rintro ⟨s1, pc⟩ ⟨hpc, hs1⟩
  dsimp only at hpc hs1
  subst hpc hs1
  refine step_at_withResolver R hk2 ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    getRegOrSp_reg, getXReg_setXReg_self, ConstExpr.interp!]
  rw [ofInt_signed_add, add_ofInt_zero,
    load_sep { s with regs := s.regs.setXReg r a.toBitVec } _ _ _ v.toBytes Rest
      h_mem (UInt64.toBytes_length _)]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setRegOrZr, setRegOrZr_reg,
    setXReg_setXReg]
  refine .done _ ⟨rfl, ?_⟩
  simp only [load_bytes_u]


/-- `code`, anywhere in its link unit `before ++ (code ++ rest)` linked against `R`, runs from
every state `s` satisfying `P` at its start (`addrOf before.length`) to its end, in a state `s'`
with `Q s s'`. Labels resolve in the whole unit, so a name `code` refers to may be defined before
it or after it. -/
def RunsAt (R : SymbolResolver) (before code rest : Code)
    [WellFormedLayout (before ++ (code ++ rest))]
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 (Executable.withResolver (before ++ (code ++ rest)).toExecutable R))
    (fun st => st.pc = (before ++
        (code ++ rest)).toExecutable.addrOf (before.length + code.length) ∧
      Q s st.data)
    ⟨s, (before ++ (code ++ rest)).toExecutable.addrOf before.length⟩

/-- The directive `i` of `q`, in `before ++ q`. -/
theorem getElem?_mid (before q : Code) (i : Nat) : (before ++ q)[before.length + i]? = q[i]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A run of `code` alone from its start to its end, for a `code` whose labels are its own
(`hbound`: the GOT sequences, which name `sym` only through the resolver), is `RunsAt`. -/
theorem RunsAt.of_fragment (R : SymbolResolver) (before code rest : Code)
    [l : WellFormedLayout (before ++ (code ++ rest))]
    (hbound : Program.usedLabels code ⊆ Kraken.Program.labels code)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : letI : WellFormedLayout code :=
        @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
      ∀ s, P s → Eventually (step1 (Executable.withResolver code.toExecutable R))
        (fun st => st.pc = code.toExecutable.addrOf code.length ∧ Q s st.data)
        ⟨s, code.toExecutable.startAddr⟩) :
    RunsAt R before code rest P Q := by
  intro s hs
  letI l₁ : WellFormedLayout code :=
    @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
  have hP : code.toExecutable.startAddr =
      (before ++ (code ++ rest)).toExecutable.addrOf before.length := by
    have := VerifiedAsm.Layout.addrOf_drop before (code ++ rest) (l := l.toLayout) 0
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at this
    exact this
  have hE : code.toExecutable.addrOf code.length =
      (before ++ (code ++ rest)).toExecutable.addrOf (before.length + code.length) := by
    have h1 := VerifiedAsm.Layout.addrOf_take code rest (l := (WellFormedLayout.drop before
      (p₂ := code ++ rest)).toLayout) (k := code.length) (Nat.le_refl _)
    have h2 := VerifiedAsm.Layout.addrOf_drop before (code ++ rest) (l := l.toLayout) code.length
    exact h1.trans h2
  have h' := Eventually.lift_mid R before code rest hbound (h s hs)
  rw [hP] at h'
  exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hq⟩ => ⟨hpc.trans hE, hq⟩) h'

/-! ## Calls -/

/-- `s'` agrees with `s` except on the general-purpose registers `rs` and the flags: everything
`Clobbers.Agree` covers for `{ xregs := rs, nzcv := true }` (every other general-purpose
register, `sp`, the exclusive monitor, `tpidr_el0` and the pointer-authentication state), and
memory (`memory`: the known and the UNKNOWN bytes) are as in `s`. -/
def Keeps (rs : List XReg) (s s' : MachineData) : Prop :=
  ({ xregs := rs, nzcv := true } : Clobbers).Agree s s' ∧ memory s' = memory s

theorem Keeps.xreg {rs : List XReg} {s s' : MachineData} (h : Keeps rs s s') {r : XReg}
    (hr : r ∉ rs) : s'.regs.getXReg r = s.regs.getXReg r :=
  h.1.1 r hr

theorem Keeps.sp {rs : List XReg} {s s' : MachineData} (h : Keeps rs s s') :
    s'.regs.SP = s.regs.SP :=
  h.1.2.1 rfl

theorem Keeps.dmem {rs : List XReg} {s s' : MachineData} (h : Keeps rs s s') : s'.dmem = s.dmem :=
  dmem_of_memory h.2

theorem Keeps.refl (rs : List XReg) (s : MachineData) : Keeps rs s s :=
  ⟨Clobbers.Agree.refl _ s, rfl⟩

theorem Keeps.mono {rs rs' : List XReg} {s s' : MachineData} (h : Keeps rs s s')
    (hsub : ∀ r, r ∈ rs → r ∈ rs') : Keeps rs' s s' :=
  ⟨Clobbers.Agree.mono (a := { xregs := rs, nzcv := true }) (b := { xregs := rs', nzcv := true })
    ⟨hsub, fun h => h, fun h => h, fun h => h, fun h => h⟩ h.1, h.2⟩

theorem Keeps.trans {rs : List XReg} {s₁ s₂ s₃ : MachineData} (h₁ : Keeps rs s₁ s₂)
    (h₂ : Keeps rs s₂ s₃) : Keeps rs s₁ s₃ :=
  ⟨(h₁.1.trans h₂.1).mono ⟨fun r hr => by simpa using hr, fun h => by simp at h,
    fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩, h₂.2.trans h₁.2⟩

theorem Keeps.setXReg (rs : List XReg) (s : MachineData) {r : XReg} (hr : r ∈ rs)
    (v : BitVec 64) : Keeps rs s { s with regs := s.regs.setXReg r v } :=
  ⟨⟨fun _ hr' => getXReg_setXReg_ne _ _ (fun h => hr' (h ▸ hr)), fun _ => SP_setXReg ..,
    fun h => by simp at h, fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl⟩

/-- A step of `E` from a state whose PC is not `a`: runs of it stop at the first visit to `a`, so
`Eventually (stepUntil E a) (fun st => st.pc = a ∧ Q st)` says that `Q` holds at that first
visit (a run that reaches `a` in a state failing `Q` cannot continue). -/
def stepUntil (E : Kraken.AArch64.Executable) (a : Int64) (st : MachineState)
    (next : MachineState → Prop) : Prop :=
  st.pc ≠ a ∧ step1 E st next

/-- A run that stops at the first visit to `a` is a run. -/
theorem Eventually.of_stepUntil {E : Kraken.AArch64.Executable} {a : Int64}
    {post : MachineState → Prop} {st : MachineState}
    (h : Eventually (stepUntil E a) post st) : Eventually (step1 E) post st := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hs _ ih => exact .step s mid hs.2 ih

/-- **The call-resolution assumption**, the lowering side of the range theorem's branch targets
(`LinkModel.relocSym`'s `T`): in the executable `E`, from every state whose memory satisfies `P`,
control at `T`, the address a `bl sym` was resolved to, reaches `a` (in `call_correct`, the
address `sym` binds to), changing only `x16`, `x17` and the flags (AAPCS64 lets a
veneer or a PLT entry clobber `IP0`, `IP1` and the condition flags). `T` is `sym`'s definition
itself (`Veneer.refl`), its PLT entry, or a veneer `ld` placed near the call. That the PLT entry
and the veneer behave so is an assumption about the linker's code, which is not in the program;
`P` is what they need of memory (for a PLT entry, its GOT slot filled), and the statement is over
the whole executable (the call's link unit, before the call and after it), so that their code
may be modelled in it. It is a run of that Kraken executable, not an opaque summary, so a stub
Kraken cannot express (an authenticating `-z pac-plt` entry) cannot be traversed, and a run that
Kraken allows may still fault on a BTI-guarded page (Kraken checks no landing pad). A PLT entry
whose slot is not yet
resolved (lazy binding) first runs the dynamic linker's resolver, which writes the resolved
address into the `.got.plt` slot and leaves it there, so memory at the first arrival at `a`
differs from memory at the call: the assumption describes an entry whose slot is already resolved
(`-z now`, or once the resolver has written it; with glibc's `LD_BIND_NOT` it never does, and
every call takes the resolver path).

The postcondition holds at the **first** visit to `a` (`stepUntil`): a stub that reached `a` with
a clobbered argument register, and only later came back to `a` with it restored, does not
satisfy `Veneer`. -/
def Veneer (E : Kraken.AArch64.Executable) (T a : Int64) (P : DataMem → Prop) : Prop :=
  ∀ s, P s.dmem →
    Eventually (stepUntil E a) (fun st => st.pc = a ∧ Keeps [.X16, .X17] s st.data) ⟨s, T⟩

/-- A call to a definition reached directly: no veneer. -/
theorem Veneer.refl (E : Kraken.AArch64.Executable) (a : Int64) (P : DataMem → Prop) :
    Veneer E a a P :=
  fun s _ => .done _ ⟨rfl, Keeps.refl _ s⟩

/-- Control has reached the callee's callable address `a` (for a canonical PLT entry, the entry),
which is 4-aligned, with the return address `ret` in `x30`, from the state `s` before the call
sequence: only `x16`, `x17`, `x30` and the flags differ. That is the PC only. That there is callee
code at `a` to fetch is a separate run-time premise, the caller's: neither this nor the image
assumption, which is only about addresses and displacements agreeing, says so
(`call_direct_correct`'s label `sym` may even be the end of the unit, with no instruction
there). -/
def Called (a ret : Int64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = a ∧ a.toBitVec.toNat % 4 = 0 ∧ st.data.regs.getXReg .X30 = ret.toUInt64 ∧
    Keeps [.X16, .X17, .X30] s st.data

/-! ## Lowering: the binding under every code model -/

/-- The loader assumption of an address or a load through the GOT: `sym`'s slot (at `slot`)
holds `a`, its binding (or 0 for an absent undefined weak name, `LinkModel.addrValue`). Direct
accesses assume nothing of memory. -/
def LinkModel.GotReady (acc : Access) (slot a : Int64) (Rest : DataMem → Prop) :
    DataMem → Prop :=
  match acc with
  | .got => GotFilled slot a ⋆ Rest
  | .pageLo12 => Rest

/-- The memory assumption of a call: through the GOT, `sym`'s slot (at `slot`) holds `a` (0 for
an absent undefined weak name, `LinkModel.addrValue`); for a `bl`, what the PLT entry or veneer
needs (`Veneer`). -/
def LinkModel.CallReady (acc : CallAccess) (slot a : Int64) (Rest : DataMem → Prop) :
    DataMem → Prop :=
  match acc with
  | .gotCall => GotFilled slot a ⋆ Rest
  | .branch => Rest

/-- A nullable name is indirect, under a model that agrees with the program
(`LinkCore.Agrees`): the `hnull` premise of `dataAddr_correct`, for `nullableName`. -/
theorem LinkModel.pre_of_nullable {M : LinkModel} {cm : CodeModel} {syms : List Symbol}
    (h : M.Agrees cm syms) {l : Kraken.Label} (hl : nullableName syms l = true) :
    M.pre l = true := by
  rw [h]; simp [CodeModel.indirectName, hl]

variable {M : LinkModel} (hwf : M.Wf) {sym : Kraken.Label} {pre : Bool}
  (hpre : M.pre sym = pre) {rest : Code}

include hwf hpre in
/-- **Data address.** Under every code model, the code `CodeModel.dataAddr` emits leaves the
address a reference to `sym` computes in `dst` (`LinkModel.addrValue`), and changes nothing else:
the unit's own definition when `sym` is direct (`adrp` and `:lo12:`), and through the GOT when it
is indirect the possibly interposed one, or 0 when `sym` is nullable (`null`, which `hnull` says
are indirect: `LinkModel.pre_of_nullable`) and nothing binds it. A name that is not nullable needs
a binding. -/
theorem dataAddr_correct (cm : CodeModel) (dst : XReg)
    (before : Code) [l : WellFormedLayout (before ++ (CodeModel.dataAddr cm pre sym dst ++ rest))]
    (hplace : ∀ x,
      (before ++
          (CodeModel.dataAddr cm pre sym dst ++ rest)).toExecutable.labels.label? x = M.defAddr x)
    (null : Kraken.Label → Bool) (hnull : null sym = true → pre = true)
    (a : Int64) (hval : M.addrValue null sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    RunsAt M.resolver before (CodeModel.dataAddr cm pre sym dst) rest
      (fun s => s.dmem =⋆ GotReady (CodeModel.access cm pre) slot a Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) := by
  have hdef : pre = false →
      (before ++
          (CodeModel.dataAddr cm pre sym dst ++ rest)).toExecutable.labels.label? sym = some a := by
    intro h
    have hn : null sym = false := by
      cases hn : null sym
      · rfl
      · rw [hnull hn] at h; cases h
    rw [hplace, ← hwf.bind_local sym (hpre.trans h), ← M.addrValue_of_not_null hn, hval]
  cases pre
  · intro s _
    exact pageAddr_at M.resolver sym dst _ before.length (getElem?_mid before _ 0)
      (getElem?_mid before _ 1) a (hdef rfl) s
  · refine RunsAt.of_fragment M.resolver before _ rest (fun x hx => by cases hx) ?_
    exact gotAddr_runs M.resolver sym [] dst
      (l := @WellFormedLayout.take _ _ (CodeModel.dataAddr cm true sym dst) rest
        (WellFormedLayout.drop before)) slot a (hslot rfl) Rest

/-- The function-address sequences are the data-address ones. -/
theorem funcAddr_eq (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : XReg) :
    CodeModel.funcAddr cm pre sym dst = CodeModel.dataAddr cm pre sym dst := rfl

include hwf hpre in
/-- **Function address**, as for data: the address of an absent weak function is 0. -/
theorem funcAddr_correct (cm : CodeModel) (dst : XReg)
    (before : Code) [l : WellFormedLayout (before ++ (CodeModel.funcAddr cm pre sym dst ++ rest))]
    (hplace : ∀ x,
      (before ++
          (CodeModel.funcAddr cm pre sym dst ++ rest)).toExecutable.labels.label? x = M.defAddr x)
    (null : Kraken.Label → Bool) (hnull : null sym = true → pre = true)
    (a : Int64) (hval : M.addrValue null sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    RunsAt M.resolver before (CodeModel.funcAddr cm pre sym dst) rest
      (fun s => s.dmem =⋆ GotReady (CodeModel.access cm pre) slot a Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) :=
  dataAddr_correct hwf hpre cm dst before (l := l) hplace null hnull a hval slot hslot Rest

include hwf hpre in
/-- **Data load.** Under every code model, and whether or not the caller has established the
alignment the direct load's scaled `:lo12:` needs (`aligned`), `CodeModel.dataLoad` loads the 64
bits at the address `sym` binds to into `dst`, and changes nothing else. Through the GOT, the slot
and the 8 bytes at the binding are separate parts of memory (`⋆`): the two 8-byte footprints may
not share any byte, so the theorem does not cover a name whose binding overlaps its own GOT slot
at all (a linker-script symbol placed at it or within 8 bytes of it, say). -/
theorem dataLoad_correct (cm : CodeModel) (dst : XReg) (aligned : Bool)
    (before : Code)
      [l : WellFormedLayout (before ++ (CodeModel.dataLoad cm pre sym dst aligned ++ rest))]
    (hplace : ∀ x,
      (before ++ (CodeModel.dataLoad cm pre sym dst aligned ++ rest)).toExecutable.labels.label? x =
        M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre = .got → M.got sym = some slot)
    (v : UInt64) (Rest : DataMem → Prop) :
    RunsAt M.resolver before (CodeModel.dataLoad cm pre sym dst aligned) rest
      (fun s => s.dmem =⋆
        GotReady (CodeModel.access cm pre) slot a (Eq (v.At a.toBitVec) ⋆ Rest))
      (fun s s' => s' = { s with regs := s.regs.setXReg dst v.toBitVec }) := by
  have hdef : pre = false →
      (before ++
          (CodeModel.dataLoad cm pre sym dst aligned ++ rest)).toExecutable.labels.label? sym =
        some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre
  · cases aligned
    · intro s hs
      exact pageAddrLoad_at M.resolver sym dst _ before.length (getElem?_mid before _ 0)
        (getElem?_mid before _ 1) (getElem?_mid before _ 2) a (hdef rfl) v Rest s hs
    · intro s hs
      exact pageLoad_at M.resolver sym dst _ before.length (getElem?_mid before _ 0)
        (getElem?_mid before _ 1) a (hdef rfl) v Rest s hs
  · refine RunsAt.of_fragment M.resolver before _ rest (fun x hx => by cases hx) ?_
    intro s hs
    refine gotLoad_runs M.resolver sym [] dst
      (l := @WellFormedLayout.take _ _ (CodeModel.dataLoad cm true sym dst aligned) rest
        (WellFormedLayout.drop before)) slot a (hslot rfl) v Rest s ?_
    rw [Std.ExtHashMap.sep_assoc]; exact hs

/-- **Call.** Under every code model, the call `CodeModel.call` emits, as linked (`linkedCall`)
at `P` in its link unit `before ++ (linkedCall … ++ rest)` under the AArch64 layout (`A64Layout`:
every instruction 4 bytes and 4-aligned), reaches the callee: control is at the model's address
`a` the call binds to (`Called`; the binding by `_hval`), with the return address, the end of
the sequence (`P + 4` after a `bl`, `P + 16` after the GOT call, `callBytes`), in `x30`, and only
`x16`, `x17`, `x30` and the flags changed; except for a nullable `sym` whose slot holds 0, where
the call is skipped: control is at the end of the sequence, and only `x16`, which holds 0,
changed. The slot holds 0 when nothing binds the name (an absent undefined weak name), and also
when a nullable name is bound at address 0, which is skipped too: the condition is
`nullable ∧ a = 0`, not the absence of a definition. `Veneer` gives its postcondition at the first
visit to `a` after `T` (`stepUntil`), and the conclusion's state is that one; the statement does
not exclude the call sequence's own addresses being `a` (a call to itself). A call that is not
skipped needs its target
4-aligned (`halign`), so that `Called` reaches an aligned address (whether callee code is there is
a separate run-time premise, not the image assumption's, which is only about addresses and
displacements): neither the layout nor the relocation aligns a binding read from a GOT slot
or reached through a stub.
`null` says which names are nullable (the
program's `nullableName`), and `_hnull` that `nullable` is `sym`'s: a call to a name that is not
nullable needs a binding (`_hval`).

The address reached is `bind sym`, the callable address a reference gets: for a function with a
canonical PLT entry (`LinkCore.inUnit`, a non-PIC executable) that is the entry, so the theorem
reaches the entry, not the function's body behind it (that the entry reaches the body is the
psABI's, not modelled). The theorem is about calls that do reach that entry: a shared object's
call through its own PLT (`R_AARCH64_JUMP_SLOT`, which does not use the canonical symbol value,
AArch64 SysV ABI "Function Addresses") reaches the body directly, which the single binding per
name does not model. A name bound to an `STT_GNU_IFUNC` definition (another object's; a
program cannot define one) is not covered: the model has one address per name, and an IFUNC's
symbol value, its resolver, is not its callable address.

* A call that is not to a nullable name is `bl sym` (`R_AARCH64_CALL26`), which `ld` resolves to
  a target `T sym 0 P`, per call site: `sym`'s definition when it is in reach, its PLT entry, or a
  veneer (`LinkModel.relocSym`). Linked, it is the branch by `off`, the signed byte displacement
  the site was resolved to (not `imm26`): `_hsite` (`LinkModel.Call26At`) says that `off` is the
  site's displacement and fits `CALL26`'s ±128 MiB as a multiple of 4, so `P + off` is the target
  (`Call26At.target`). That premise is the caller's, for sites whose final displacement fits; the
  tools do not guarantee it (`Call26At`).
  The call-resolution assumption (`Veneer`, `hV`, over the whole unit, so the stub
  may lie before the call or after it) says that the target reaches the binding. The target is
  not the label `sym`, so a faithful layout (`sym` at its definition) is
  covered whether the call reaches the definition directly (`call_direct_correct`), through a
  veneer, or through a PLT entry (resolved: `Veneer` excludes a lazy entry's first call; and
  not an authenticating `-z pac-plt` entry, which Kraken cannot run).
* A call to a nullable name goes through its GOT slot, which the loader filled with the binding,
  or 0 when nothing binds it (`LinkModel.addrValue`).

That the image places the definitions at the model's addresses is the caller's (`hplace`), not
a premise here: the theorem reaches `a` whatever the layout's labels are.

**Applying it to a linked image** needs `T` to be the target decoded from the linked `bl` at
`P` (`P + off`, `off` read from its `imm26`), and `Veneer` to model the stub that call actually
traverses (PLAN.md: the linker's veneer and PLT routing is an explicit assumption). `Call26At`
only relates `off` to the caller's `T`; nothing checks `T` against the image. A `T` chosen as the
binding itself, say, satisfies `Veneer.refl` and skips a PLT entry the linked call goes
through: the theorem then holds of that model, not of the image.

`_hnull`, `_hval` and `_hsite` are what make `a` the binding and `off` the linked field; the run
itself does not depend on them, hence their names. -/
theorem call_correct (cm : CodeModel) (nullable : Bool) (skip : Kraken.Label) (off : Int64)
    (before : Code) [l : WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (h4 : A64Layout (callUnit before cm nullable sym skip off rest))
    (null : Kraken.Label → Bool) (_hnull : null sym = nullable)
    (a : Int64) (_hval : M.addrValue null sym = some a)
    (halign : ¬(nullable = true ∧ a = 0) → a.toBitVec.toNat % 4 = 0)
    (T : Kraken.Label → Int → Int → Option Int)
    (_hsite : CodeModel.callAccess cm nullable = .branch →
      M.Call26At null T
        ((callUnit before cm nullable sym skip off rest).toExecutable.addrOf before.length) sym off)
    (slot : Int64) (hslot : CodeModel.callAccess cm nullable = .gotCall → M.got sym = some slot)
    (Rest : DataMem → Prop)
    (hV : CodeModel.callAccess cm nullable = .branch →
      Veneer (Executable.withResolver (callUnit before cm nullable sym skip off rest).toExecutable
          M.resolver)
        ((callUnit before cm nullable sym skip off rest).toExecutable.addrOf before.length + off) a
        Rest)
    (s : MachineData)
    (h_mem : s.dmem =⋆ CallReady (CodeModel.callAccess cm nullable) slot a Rest) :
    let P :=
      (callUnit before cm nullable sym skip off rest).toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    Eventually
      (step1 (Executable.withResolver (callUnit before cm nullable sym skip off rest).toExecutable
        M.resolver))
      (fun st => if nullable ∧ a = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 0 }
        else Called a ret s st)
      ⟨s, P⟩ := by
  intro P ret
  -- The call alone, at `P`: its layout is the unit's, from `before.length` on.
  letI l₁ : WellFormedLayout (linkedCall cm nullable sym skip off) :=
    @WellFormedLayout.take _ _ _ rest (WellFormedLayout.drop before)
  have hP : (linkedCall cm nullable sym skip off).toExecutable.startAddr = P := by
    have := VerifiedAsm.Layout.addrOf_drop before (linkedCall cm nullable sym skip off ++ rest)
      (l := l.toLayout) 0
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at this
    exact this
  have h4₁ : A64Sized (linkedCall cm nullable sym skip off) := fun i ins hi => by
    have hi' : (callUnit before cm nullable sym skip off rest)[before.length + i]? =
        some (.instr ins) := by
      rw [getElem?_mid]
      have hlt : i < (linkedCall cm nullable sym skip off).length :=
        (List.getElem?_eq_some_iff.mp hi).1
      rw [List.getElem?_append_left hlt]
      exact hi
    rw [Nat.add_comm] at hi'
    exact h4.1 _ _ hi'
  cases nullable
  · have hend : (linkedCall cm false sym skip off).toExecutable.addrOf 1 = ret := by
      show _ = P + callBytes cm false
      rw [← hP]
      exact linkedCall_end cm false sym skip off [] (l := l₁.toLayout) h4₁
    have hb := blRel_runs M.resolver [] off (l := l₁) s
    change Eventually (step1 (Executable.withResolver
        (linkedCall cm false sym skip off).toExecutable M.resolver))
      (fun st => st.pc = (linkedCall cm false sym skip off).toExecutable.startAddr + off ∧
        st.data = { s with regs := (s.regs.setXReg .X30
          ((linkedCall cm false sym skip off).toExecutable.addrOf 1).toBitVec) })
      ⟨s, (linkedCall cm false sym skip off).toExecutable.startAddr⟩ at hb
    rw [hend, hP] at hb
    have h := Eventually.lift_mid M.resolver before (linkedCall cm false sym skip off) rest
      (fun x hx => by cases hx) hb
    refine eventually_trans _ _ _ _ h ?_
    rintro ⟨s1, pc⟩ ⟨hpc, hs1⟩
    dsimp only at hpc hs1
    subst hpc hs1
    refine eventually_weaken _ _ _ _ ?_ (Eventually.of_stepUntil (hV rfl _ h_mem))
    rintro st ⟨hpc, hk⟩
    simp only [Bool.false_eq_true, false_and, ite_false]
    refine ⟨hpc, halign (by simp), ?_,
      (Keeps.setXReg [.X16, .X17, .X30] s (r := .X30) (by simp) _).trans
      (hk.mono (by simp))⟩
    rw [hk.xreg (r := .X30) (by simp)]
    simp only [getXReg_setXReg_self]; rfl
  · have hend : (linkedCall cm true sym skip off).toExecutable.addrOf 5 = ret := by
      show _ = P + callBytes cm true
      rw [← hP]
      exact linkedCall_end cm true sym skip off [] (l := l₁.toLayout) h4₁
    have hb := gotCall_runs M.resolver sym [] skip (l := l₁) slot a (hslot rfl) Rest s h_mem
    change Eventually (step1 (Executable.withResolver
        (linkedCall cm true sym skip off).toExecutable M.resolver))
      (fun st => if a = 0 then
          st.pc = (linkedCall cm true sym skip off).toExecutable.addrOf 5 ∧
            st.data = { s with regs := s.regs.setXReg .X16 a.toBitVec }
        else st.pc = a ∧
          st.data = { s with regs := ((s.regs.setXReg .X16 a.toBitVec).setXReg .X30
            ((linkedCall cm true sym skip off).toExecutable.addrOf 5).toBitVec) })
      ⟨s, (linkedCall cm true sym skip off).toExecutable.startAddr⟩ at hb
    rw [hend, hP] at hb
    have h := Eventually.lift_mid M.resolver before (linkedCall cm true sym skip off) rest
      (fun x hx => by
        change x ∈ Program.usedLabels (Seq.gotCall sym skip) at hx
        rw [show Program.usedLabels (Seq.gotCall sym skip) = [skip] from rfl] at hx
        change x ∈ Kraken.Program.labels (Seq.gotCall sym skip)
        rw [show Kraken.Program.labels (Seq.gotCall sym skip) = [skip] from rfl]
        exact hx) hb
    refine eventually_weaken _ _ _ _ ?_ h
    rintro st hst
    by_cases ha0 : a = 0
    · simp only [ha0, true_and, ite_true] at hst ⊢
      exact hst
    · simp only [ha0, and_false, ite_false] at hst ⊢
      obtain ⟨hpc, hd⟩ := hst
      refine ⟨hpc, halign (by simp [ha0]), ?_, ?_⟩
      · rw [hd]; simp only [getXReg_setXReg_self]; rfl
      · rw [hd]
        exact (Keeps.setXReg [.X16, .X17, .X30] s (r := .X16) (by simp) _).trans
          (Keeps.setXReg [.X16, .X17, .X30] _ (r := .X30) (by simp) _)

include hwf in
/-- **Call, in reach of the unit's definition**: for a direct name (`M.pre sym = false`) that the
caller's predicate says is not nullable (`hnull`, so the emitter's call is the `bl`) defined in
the unit, at its label `sym` in the executable (`hlabel`, which `hplace`
places at the model's definition), whose `bl` the site resolves to the definition itself (`hT`:
in reach, `LinkModel.relocSym`'s `T sym 0 P = sym`) with a displacement that fits (`hsite`, the
caller's premise), the call reaches that definition's address, its binding, with no veneer
(`Veneer.refl`): the PC, aligned, not a claim that code is there (`Called`). A far call to it,
through a veneer, is `call_correct`; `hsite` rules out a direct branch beyond ±128 MiB. -/
theorem call_direct_correct (cm : CodeModel) (skip : Kraken.Label) (hdirect : M.pre sym = false)
    (off : Int64) (before : Code)
    [l : WellFormedLayout (callUnit before cm false sym skip off rest)]
    (h4 : A64Layout (callUnit before cm false sym skip off rest))
    (hplace : ∀ x,
      (callUnit before cm false sym skip off rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64)
    (hlabel : (callUnit before cm false sym skip off rest).toExecutable.labels.label? sym = some a)
    (null : Kraken.Label → Bool) (hnull : null sym = false)
    (T : Kraken.Label → Int → Int → Option Int)
    (hsite : M.Call26At null T
      ((callUnit before cm false sym skip off rest).toExecutable.addrOf before.length) sym off)
    (hT : T sym 0
      ((callUnit before cm false sym skip off rest).toExecutable.addrOf before.length).toInt =
        some a.toInt)
    (s : MachineData) :
    let P :=
      (callUnit before cm false sym skip off rest).toExecutable.addrOf before.length
    Eventually
      (step1 (Executable.withResolver (callUnit before cm false sym skip off rest).toExecutable
        M.resolver))
      (fun st => Called a (P + 4) s st) ⟨s, P⟩ := by
  intro P
  have hoff : P + off = a := by
    obtain ⟨S, hS, h⟩ := hsite.target
    rw [hT] at hS
    cases hS
    rw [h, Int64.ofInt_toInt]
  have hval : M.addrValue null sym = some a := by
    rw [M.addrValue_of_not_null hnull, hwf.bind_local sym hdirect, ← hplace, hlabel]
  -- The call is at `P`, an instruction of an AArch64 layout, so 4-aligned, and so is its target.
  have hP : P.toBitVec.toNat % 4 = 0 :=
    h4.2 before.length ⟨.W64, .BL (.int64 off)⟩
      (by simp [callUnit, linkedCall, CodeModel.callAccess, Seq.blRel])
  have halign : a.toBitVec.toNat % 4 = 0 := hoff ▸ hsite.target_aligned hP
  have h := call_correct (M := M) cm false skip off before (l := l) h4 null hnull a hval
    (fun _ => halign) T (fun _ => hsite) 0 (fun h => nomatch h) (fun _ => True)
    (fun _ => by rw [hoff]; exact Veneer.refl _ a _) s trivial
  exact eventually_weaken _ _ _ _
    (fun st hst => by simpa [callBytes, CodeModel.callAccess] using hst) h

include hwf in
/-- **Copy relocations: data address.** For a preemptible name bound to a definition in the unit, a
non-PIC executable (`M.inUnit sym`: the executable's copy of a shared library's data object, or a
definition from another of its objects), the direct sequence `adrp Xd, sym; add Xd, Xd, :lo12:sym`
leaves the address it binds to in `dst`, as the GOT access of `dataAddr_correct` does. That is this
model's binding. That other modules' lookups get the same address needs those lookups to select the
copy: `Wf.sel_inUnit` equates `sel` and `localDef` within one model, and `Wf.lookup` rules out local
binding, but neither relates different lookup scopes, and a module using `RTLD_DEEPBIND` can select
the provider's original object instead (`VerifiedAsm.Link.LinkCore.Wf.sel_inUnit`). -/
theorem dataAddr_copy_correct (cm : CodeModel) (dst : XReg) (hunit : M.inUnit sym = true)
    (before : Code) [l : WellFormedLayout (before ++ (CodeModel.dataAddr cm false sym dst ++ rest))]
    (hplace : ∀ x,
      (before ++
          (CodeModel.dataAddr cm false sym dst ++ rest)).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) :
    RunsAt M.resolver before (CodeModel.dataAddr cm false sym dst) rest (fun _ => True)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) := by
  have hdef : (before ++
      (CodeModel.dataAddr cm false sym dst ++ rest)).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_inUnit sym hunit, hbind]
  intro s _
  exact pageAddr_at M.resolver sym dst _ before.length (getElem?_mid before _ 0)
    (getElem?_mid before _ 1) a hdef s

include hwf in
/-- **Copy relocations: data load.** Likewise, the direct loads of a copied name
(`adrp Xd, sym; ldr Xd, [Xd, :lo12:sym]`, or through the address when `aligned` is not
established) load the 64 bits at its binding, the copy. The scaled `:lo12:` of the aligned form
needs the copy 8-aligned, which the user's contract covers (`docs/ASM-aarch64.md`); Kraken does
not model alignment, so the theorem holds either way. -/
theorem dataLoad_copy_correct (cm : CodeModel) (dst : XReg) (aligned : Bool)
    (hunit : M.inUnit sym = true)
    (before : Code)
      [l : WellFormedLayout (before ++ (CodeModel.dataLoad cm false sym dst aligned ++ rest))]
    (hplace : ∀ x,
      (before ++
          (CodeModel.dataLoad cm false sym dst aligned ++ rest)).toExecutable.labels.label? x =
        M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) (v : UInt64) (Rest : DataMem → Prop) :
    RunsAt M.resolver before (CodeModel.dataLoad cm false sym dst aligned) rest
      (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst v.toBitVec }) := by
  have hdef : (before ++
      (CodeModel.dataLoad cm false sym dst aligned ++ rest)).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_inUnit sym hunit, hbind]
  cases aligned
  · intro s hs
    exact pageAddrLoad_at M.resolver sym dst _ before.length (getElem?_mid before _ 0)
      (getElem?_mid before _ 1) (getElem?_mid before _ 2) a hdef v Rest s hs
  · intro s hs
    exact pageLoad_at M.resolver sym dst _ before.length (getElem?_mid before _ 0)
      (getElem?_mid before _ 1) a hdef v Rest s hs

include hwf in
/-- **Canonical PLT entries: function address.** For a preemptible function bound to a definition in
the unit, a non-PIC executable (`M.inUnit sym`: a canonical PLT entry, or a definition from another
of its objects), the direct sequence leaves the address it binds to in `dst`, as the GOT access of
`funcAddr_correct` does. That is this model's binding: that other modules' GOT references see the
same address is the canonical-PLT lookup contract, not a consequence of `M.inUnit sym`, and it can
fail (a shared library's own reference to a protected function sees the body while the executable
sees its canonical PLT entry: `docs/ASM-aarch64.md`, "References `ld` links wrongly"). The sequences
are the data-address ones (`funcAddr_eq`), so this is `dataAddr_copy_correct`. -/
theorem funcAddr_plt_correct (cm : CodeModel) (dst : XReg) (hunit : M.inUnit sym = true)
    (before : Code) [l : WellFormedLayout (before ++ (CodeModel.funcAddr cm false sym dst ++ rest))]
    (hplace : ∀ x,
      (before ++
          (CodeModel.funcAddr cm false sym dst ++ rest)).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) :
    RunsAt M.resolver before (CodeModel.funcAddr cm false sym dst) rest (fun _ => True)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) :=
  dataAddr_copy_correct hwf cm dst hunit before (l := l) hplace a hbind

end AArch64Asm.Link
