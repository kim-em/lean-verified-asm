/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Interface
public import AArch64Asm.Program.Bti
public import AArch64Asm.Frame.Code

/-!
# The PAC check: `PacSpec` and `pacIssues`

Milestone 21, step 21.10a. Under `--pac-ret` the object's `GNU_PROPERTY_AARCH64_FEATURE_1_AND`
note may declare PAC only when, over the program's items, every callable entry the check
finds (`entryLabels`) in every executable section signs its return address (a path that first
ends at a trap, or at a `bl` to the plain label `__stack_chk_fail` when no item of the program
defines that label, need not) and every exit the check models (the returns and tail transfers, not
unwinding or other nonlocal exits) uses it only after authenticating it with the signing key and
the same modifier (PLAN.md, *ELF hygiene*). `pacIssues` checks this, conservatively,
by a syntactic trace of the incoming return address over each code section entry's directives, in
the style of x86-64's `shstkIssues`, which produces a **certificate**: an abstract state at every
point (`St`). `PacSpec` is the declarative rule system the certificate satisfies, and
`pacIssues_sound : pacIssues t p = [] → PacSpec t p` is the one-way guarantee: the check passes
only programs with one, and may refuse valid code. Step 21.12 sets the bit from it.

**The abstract state** (`St`), at a point of a function entered with `sp = E` and return address
`ra` in `x30`: `E − sp` and `E − x29` when known (`sp`, `fp`); what `x30` holds (`lr`: `ra` as it
came (`entry`), signed with key `k` and modifier `E` (`signed k`), as an authentication gave it
back (`authed`), or anything else (`other`)); the **save cell** `[E − s, E − s + 8)`, with its
key (`slot`); `x16` when a known constant (`c16`); a register other than `x30` holding the
authenticated value (`copy`); and the **phase** (`ph`: before the signing, signed, or after an
authentication), which only `paciasp`/`pacibsp` and `autiasp`/`autibsp` change, so no obligation
lapses when `x30` is overwritten. Every field is a flat lattice (known, or unknown: `none`,
`other`); `none : Option St` is an unreachable point.

**Provenance.** The save cell is the cell into which the function last stored a signed value,
where a signed value is the signing's result or one reloaded from a save cell. It names where
that value was put, not what the cell holds now: a store the trace cannot place leaves it, and
the exit then authenticates whatever the cell holds. Storing a reloaded signed value into a
second placed cell makes that cell the save cell (intended: the reload carries the provenance).

**The rules** (`DirRule`, `KindRule`, `EntryRules`, `PacSpec`):
* **no writable code** (`PacSpec.noWx`): no executable section is writable;
* **coverage**: a callable entry (`entryLabels`: a global, weak or function symbol's label; a
  `bl` target; a label any instruction but a direct branch refers to; a data word's label, but at
  a verified slot of a declared bounds-checked table (`slotSet`, `Bti.IsTableSlot`); a
  declared branch target) starts at `St.entry`. Every successor of a reachable point is covered
  (`le`); nothing reaches a section entry's first directive but through a label, and nothing
  falls off its end;
* **operand forms** (`PacSpec.refs`, `itemRefsOk`): no instruction but a direct branch forms a
  `.`-relative address or a code label plus an addend, no `adr`/`adrp` takes a literal
  displacement (`pcRelOk`), and no data word a code label plus an addend, table slots aside;
  every label an operand names is collected as a callable entry (`entryLabels`). `refs` checks
  these forms and collects these names; it does not show that every indirect target is an
  entry, which is P1's for any target the trace does not resolve;
* **`adrp` pairs** (`adrpPaired`): an `adrp` is completed by the next directive in the same
  register (`add :lo12:`, or a load from `:lo12:` or `:got_lo12:` of the same label), so the
  page base it leaves, no label's address, is never read;
* **signing before anything else**: before the signing (`Unsigned`), only straight-line code: no
  label, call, branch or loop (`Straight`); a trap or the protector's failure call may still end
  the path (`KindRule.stop`), unsigned. So every path from an entry that does not end so signs
  before it branches, and a function that only loops is refused;
* **the key**: `paciasp`/`pacibsp` need `x30 = ra` and `sp = E` (`SignOk`) and record their key;
  `autiasp`/`autibsp` and `retaa`/`retab` need the value signed with their own key and `sp = E`
  (`AuthOk`), so mixed keys are refused;
* **the transfer** (`next`): what an instruction writes is `Frame.Writes.ofInstr`'s (exhaustive
  over Kraken's operations, so a new operation must be classified there); `sp` and `x29` follow
  constant `add`/`sub` (of an immediate, or of `x16, uxtx` with `x16` known), writebacks and
  `add x29, sp, #k`/`add sp, x29, #k`; a store at an address the trace places (`[sp, #k]`,
  `[x29, #k]` with the register known) of the signed `x30` makes its cell the save cell, any other
  placed store over the save cell forgets it, and a reload from it is `signed` (provenance); a move
  `mov xN, x30` (`orr`, or `add #0`) of the authenticated value sets `copy`, lost when `xN` is
  written or at a call; a call clobbers `x30` and `x16`;
* **the probe loops** (`l: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1;
  cbnz x16, l`, `Frame.loopProg`'s and the dynamic descent's) are summarized (`counted`): the exit
  has `x16 = 0` and `sp` `q` pages lower when `x16 = q ≥ 1` was known at `l`, unknown otherwise.
  The states inside describe the first iteration; the loop's instructions carry no obligation
  that a later iteration's `sp` or `x16` could break;
* **exits, by successors, not opcode** (`kind`, `dest`): a `ret`, whatever register it names,
  branches through the authenticated value (`x30` holding it, or `copy`: `RetOk`); a
  `retaa`/`retab` finds the value signed with its key and `sp = E`; a tail call (a `b` or taken
  conditional branch to a callable entry or undefined name, a fallthrough into a callable entry,
  a `br` to an address formed just before it by `adr`, `adrp`/`add :lo12:` or a GOT load,
  `brTarget`) has the authenticated value in `x30` (`TailOk`). A `br` ending a declared
  bounds-checked table's whole dispatch goes to the table's cases; `bl` to a plain label and
  `blr` are calls, whose continuation is followed. Every other transfer, a `br` the trace cannot
  resolve, a `bl` to no plain label, a branch or resolved `br` to a label of no executable
  section or to a name the symbol table declares undefined weak (no callable binding), a branch
  to another section entry's label that is no entry or to no label, is refused where reachable
  (`Kind.bad`, `Dest.bad`);
* **after the authentication, an allowlist** (`windowOk`): from an authentication to the exit
  (the phase, whatever `x30` then holds), only register moves, the exit, and the target setup of
  a recognized tail call (`tailSetupAt`: the `adr`, `adrp`/`add` or GOT `adrp`/`ldr` that
  `brTarget` resolves for the `br` that follows); no label, call, conditional branch, branch
  inside the function, or alignment, whose padding runs as no-ops (`EntryRules.pads_ok`,
  `codePads`);
* **terminal**: `brk`, `udf`, and `bl __stack_chk_fail` when no item defines that label (A7);
* **no data in code** (`execData`), the PACM hint (`hint #39`, F2) getting its own reason: Kraken
  has no instruction for it and `AArch64Asm.Decode` decodes `0xd50324ff` as nothing
  (`tests/A64PacCheckTests.lean`), so a program can only hold it as data;
* **labels defined once** (`PacSpec.once`), which the probe loop's back edge relies on.

**The check** (`pacIssues`) computes the label states by passes that join each flow into its
label as they go (`growPass`, `solve`, within `fuelOf`'s bound), then the states before every
directive from them (`walk`), and reports every rule they break (`dirIssues`, `refIssues`).
Soundness needs nothing of the iteration: whatever states it computes, a program without issues
has them as a certificate (`entryRules_of_issues`).

**What a certificate says about hardware.** `PacSpec` is about the program's items; it is not
proved against Kraken runs (milestone 21's Q3 a). Read against hardware, as an instruction
sequence under the premises below: on every path from a callable entry that does not first end
at a trap or at `bl __stack_chk_fail` (A7), `paciasp`/`pacibsp` runs on `x30` at the entry `sp`
before any branch, and every exit returns through, or tail-calls with, the result of an
`autiasp`/`autibsp` or `retaa`/`retab` with the signing key at the entry `sp`, applied to the
signed value itself or to what the function reloaded from its save cell. "Every exit" means the
returns and tail transfers the check models; unwinding out of a call (past its continuation and
the function's epilogue) and other nonlocal exits are not covered. That these
instructions actually sign and authenticate needs more: FEAT_PAuth, and the key enabled
(the selected key's effective enable for the execution regime: SCTLR_EL1.EnIA or EnIB at EL1 or
a non-VHE EL0, SCTLR_EL2's at EL0 under a VHE host). Without FEAT_PAuth the separate forms are
`nop`s and `retaa`/`retab` is UNDEFINED; with the key disabled they sign and authenticate nothing
(`Frame.Pac`). A3 keeps the configuration; it does not say the key was enabled. The claim needs no
premise about stores the trace cannot place, as long as they do not change the code that runs (P0):
such a store may change the save cell, and then the authentication is applied to whatever it holds.
What an authentication of a changed value does is A6's, not this check's: Kraken faults at the
authenticating instruction (FEAT_FPAC, FEAT_FPACCOMBINE), other hardware returns a non-canonical
value that faults at the branch through it (after a tail call, possibly once the callee has run),
and a value validly signed with the same key and modifier elsewhere (a replay) authenticates. The
overlap test that forgets the save cell compares integer addresses derived from `E`; an aliasing it
misses (data top-byte-ignore) is such a store too, so it needs no address premise either. The
premises:
* **P0, code image**: the instructions that run are the checked items, as linked and loaded,
  for every fetch: the check refuses writable executable sections (`noWx`), but nothing it sees
  stops another link input, the loader or a later `mprotect` from changing the code;
* **P1, entry**: control enters the program's code only at callable entries, at the instruction
  after a call (its return), and at a recognized dispatch's cases from that dispatch's `br`; a
  callee returns with `sp` and `x29` as they were (AAPCS64). It is a premise for every
  indirect target the trace does not resolve (a `blr`'s, a function pointer's, any address
  formed by register arithmetic or loaded from memory): `refs` only checks operand forms and
  collects the labels they name as entries;
* **P3, checked dispatches**: `check`'s table check (`CheckedProgram.tables_ok`) establishes the
  program's items; its remaining premises are this check's too: P0, control enters a dispatch
  only at its first instruction (no other link input branches into it
  past that, as 21.9's BT4), and the table's loaded image is the assembled one, read-only at run
  time;
* **P4, no wrap**: `sp` moves by the amounts the trace computes;
* **P5, linked tail destinations**: the destination a recognized tail call actually reaches
  after linking and loading is a present, callable function that expects its return address in
  `x30`. That covers a name the program does not define, and also a replacement binding of a
  defined weak or preemptible symbol. The check refuses a target it can see is no function: a
  label of no executable section, or a name the symbol table declares undefined weak (possibly
  absent, address 0) or common (`.comm` data). It cannot see a binding made at link or load
  time. For a GOT tail call, the `adrp`/`ldr` pair must also be relocated to that symbol's slot
  (no silently wrapped `R_AARCH64_ADR_GOT_PAGE`, which GNU `ld` can produce out of range: the
  guide's "`ADR_GOT_PAGE`'s range is an unchecked hypothesis"), and the slot must hold the binding's
  address when the `ldr` reads it (`LinkModel.GotFilled`, as `Frame`'s call proofs assume);
* **A7** (`__stack_chk_fail` does not return), and `brk`/`udf` do not resume;
* **A8**: PSTATE.PACM is clear at every signing and authentication. The code never sets it (the
  check refuses the hint, its only setter in the instruction stream), and the platform does not
  inject it on exception return (SPSR bit 35; Linux does not). A3 and A6, and step 21.8b's
  hardware premises (no EL2/EL3 trap of the PAuth instructions, BTI-compatible entry to the
  authenticating instruction, FEAT_GCS off or its return check met), are as there.

Step 21.10b's `Pac.Gen.pacIssues_functionWith` (`AArch64Asm.Frame.Proof.PacSection`) proves the
check passes a program of code `Frame.functionWith` emits with `pacRet`, under any options, when
it meets `Pac.Gen.PacProgram`:
* each code section is a run of chunks (`Pac.Gen.PacChunk`): generated functions, and single
  labels `l` with `Ctx.entry l = false` anywhere among them (before, between or after; a size
  label `.Lend` is one);
* each function's body meets the body predicate `Pac.Gen.PacBody`, which `Frame.function` does
  not enforce: at every state of the body's typing before it (`Pac.Gen.Reach`), each instruction
  of a code or dispatch part signs and authenticates nothing, writes no `x29` (reads are free;
  a frameless body may not use it as scratch), writes `x30` only by a call, and stores, where
  the check places them, miss the record's `x30` cell and store no still-signed `x30`; each
  `adrp` is completed by the next directive and each instruction has the operand forms; a
  reached `br` ends a declared bounds-checked table's dispatch whose every case is among the
  part's declared targets; and no label the parts define is a callable entry (`Ctx.entry`) or
  names a symbol without a callable binding (`Ctx.uncallable`);
* each function's emitted frame labels are no callable entry: its probe loop's label if it has
  one, and its canary checks' labels if it has a stack protector, which also name no symbol
  without a callable binding;
* no code section is writable, and labels are defined once;
* the other sections' items, except at verified table slots (`Ctx.slot`), have the operand
  forms.
`tests/A64PacCheckTests.lean` instantiates it, and runs the check on every frame shape.
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac

/-! ## The abstract state -/

/-- What `x30` holds, of the incoming return address `ra`: `ra` before the signing, `ra` signed
with key `k` and the entry `sp`, `ra` as an authentication gave it back, or anything else. -/
inductive Val where
  | entry
  | signed (k : PACKey)
  | authed
  | other
  deriving DecidableEq, Repr, Inhabited

/-- **The phase** of a path, kept apart from what the registers hold, so no obligation lapses
when a register is overwritten: before the signing (`pre`), signed (`body`), after an
authentication (`post`, only moves up to the exit). -/
inductive Phase where
  | pre
  | body
  | post
  deriving DecidableEq, Repr, Inhabited

/-- **The abstract state** at a point of a function entered with `sp = E` (see the module
documentation): each field known, or unknown (`none`, `other`). -/
structure St where
  /-- `E − sp`. -/
  sp : Option Int
  /-- `E − x29`. -/
  fp : Option Int
  /-- What `x30` holds. -/
  lr : Val
  /-- The save cell `E − s` and key `k`: the cell into which the function last stored a value
  signed with `k` (the signing's result, or one reloaded from such a cell). Provenance, not
  contents: a store the trace cannot place leaves it (the module documentation). -/
  slot : Option (Int × PACKey)
  /-- The value of `x16`. -/
  c16 : Option Nat
  /-- A register other than `x30` known to hold the authenticated return address. -/
  copy : Option XReg
  /-- The phase (`none`: paths in different phases met). -/
  ph : Option Phase
  deriving DecidableEq, Repr, Inhabited

/-- The state at a callable entry: `sp = E` and `x30 = ra`, before the signing. -/
def St.entry : St :=
  { sp := some 0, fp := none, lr := .entry, slot := none, c16 := none, copy := none,
    ph := some .pre }

/-- The flat order on a known-or-unknown value: `a ≤ b` when `b` is unknown or `b = a`. -/
def flatLe {α : Type} [DecidableEq α] (a b : Option α) : Bool := b.isNone || decide (a = b)

/-- The flat join: the common value, or unknown. -/
def flatJoin {α : Type} [DecidableEq α] (a b : Option α) : Option α := if a = b then a else none

def Val.le (a b : Val) : Bool := decide (b = .other) || decide (a = b)

def Val.join (a b : Val) : Val := if a = b then a else .other

/-- The order on states, field by field. -/
def St.le (a b : St) : Bool :=
  flatLe a.sp b.sp && flatLe a.fp b.fp && a.lr.le b.lr && flatLe a.slot b.slot &&
    flatLe a.c16 b.c16 && flatLe a.copy b.copy && flatLe a.ph b.ph

/-- The join of states, field by field. -/
def St.join (a b : St) : St :=
  { sp := flatJoin a.sp b.sp, fp := flatJoin a.fp b.fp, lr := a.lr.join b.lr,
    slot := flatJoin a.slot b.slot, c16 := flatJoin a.c16 b.c16,
    copy := flatJoin a.copy b.copy, ph := flatJoin a.ph b.ph }

/-- The order on points: an unreachable point (`none`) is below everything. -/
def le : Option St → Option St → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => a.le b

/-- The join on points. -/
def join : Option St → Option St → Option St
  | none, b => b
  | some a, none => some a
  | some a, some b => some (a.join b)

/-! ## Operands -/

/-- The value of a constant operand the trace evaluates: an `int64` literal. -/
def cnst : ConstExpr → Option Int
  | .int64 i => some i.toInt
  | _ => none

/-- An `add`/`sub` immediate (shifted by 12 with `lsl #12`). -/
def immAmt (e : ImmExpr) : Option Int :=
  match e.shift with
  | .S0 => cnst e.imm
  | .S12 => (cnst e.imm).map (· * 4096)

/-- `x16, uxtx`: the whole of `x16`. -/
def isX16Ext (e : ExtRegExpr) : Bool :=
  decide (e = { reg := ⟨.W64, .low (.reg .X16) .W64⟩, ext := { type := .UXTX, amount := .E0 } })

/-- The amount of an `add`/`sub` operand: an immediate, or `x16, uxtx` when `x16` is known. -/
def amt (c16 : Option Nat) : ExtOrImmReg → Option Int
  | .imm e => immAmt e
  | .ext e => if isX16Ext e then c16.map Int.ofNat else none

/-- `x30` as a register operand. -/
def isX30 {w : RegWidth} : RegOrZr w → Bool
  | .low (.reg .X30) _ => true
  | _ => false

/-- `x16` as a register operand. -/
def isX16 {w : RegWidth} : RegOrZr w → Bool
  | .low (.reg .X16) _ => true
  | _ => false

/-- The base register and constant offset of an access through `[b, #k]` or `[b, #k]!` (at
`b + k`) or `[b], #k` (at `b`). -/
def addrAt (a : AddrExpr) : Option (XRegOrSp × Int) :=
  match a.base, a.off with
  | .low b _, .imm ⟨e, none⟩ => (cnst e).map (b, ·)
  | .low b _, .imm ⟨e, some .Pre⟩ => (cnst e).map (b, ·)
  | .low b _, .imm ⟨_, some .Post⟩ => some (b, 0)
  | _, _ => none

/-- The base and offset of an unscaled access `[b, #k]`. -/
def uAddrAt (a : UnscaledAddrExpr) : Option (XRegOrSp × Int) :=
  match a.base with
  | .low b _ => (cnst a.imm).map (b, ·)

/-- The base of an access `[b]`. -/
def bAddrAt (a : BaseAddrExpr) : Option (XRegOrSp × Int) :=
  match a.base with
  | .low b _ => some (b, 0)

/-- The writeback of a pre- or post-indexed access: the amount added to the base. -/
def wbAmt (a : AddrExpr) : Option Int :=
  match a.off with
  | .imm ⟨e, some _⟩ => cnst e
  | _ => none

/-- A register's bytes. -/
def wBytes : RegWidth → Nat
  | .W32 => 4
  | .W64 => 8

/-- A store: its address (base and offset, when constant), its size, and the offset in it of
`x30` stored whole. -/
structure Store where
  addr : Option (XRegOrSp × Int)
  bytes : Nat
  lr : Option Int := none

/-- The memory an instruction writes, if any. -/
def store : Instr → Option Store
  | ⟨.W64, .STR s a⟩ => some { addr := addrAt a, bytes := 8, lr := if isX30 s then some 0 else none }
  | ⟨.W32, .STR _ a⟩ => some { addr := addrAt a, bytes := 4 }
  | ⟨.W64, .STUR s a⟩ =>
    some { addr := uAddrAt a, bytes := 8, lr := if isX30 s then some 0 else none }
  | ⟨.W32, .STUR _ a⟩ => some { addr := uAddrAt a, bytes := 4 }
  | ⟨.W64, .STP s₁ s₂ a⟩ =>
    some { addr := addrAt a, bytes := 16,
           lr := if isX30 s₁ then some 0 else if isX30 s₂ then some 8 else none }
  | ⟨.W32, .STP _ _ a⟩ => some { addr := addrAt a, bytes := 8 }
  | ⟨_, .STRB _ a⟩ => some { addr := addrAt a, bytes := 1 }
  | ⟨_, .STURB _ a⟩ => some { addr := uAddrAt a, bytes := 1 }
  | ⟨_, .STRH _ a⟩ => some { addr := addrAt a, bytes := 2 }
  | ⟨_, .STURH _ a⟩ => some { addr := uAddrAt a, bytes := 2 }
  | ⟨w, .STLR _ a⟩ => some { addr := bAddrAt a, bytes := wBytes w }
  | ⟨_, .STLRB _ a⟩ => some { addr := bAddrAt a, bytes := 1 }
  | ⟨_, .STLRH _ a⟩ => some { addr := bAddrAt a, bytes := 2 }
  | ⟨w, .STXR _ _ a⟩ | ⟨w, .STLXR _ _ a⟩ => some { addr := bAddrAt a, bytes := wBytes w }
  | ⟨_, .STXRB _ _ a⟩ | ⟨_, .STLXRB _ _ a⟩ => some { addr := bAddrAt a, bytes := 1 }
  | ⟨_, .STXRH _ _ a⟩ | ⟨_, .STLXRH _ _ a⟩ => some { addr := bAddrAt a, bytes := 2 }
  | ⟨w, .STXP _ _ _ a⟩ | ⟨w, .STLXP _ _ _ a⟩ => some { addr := bAddrAt a, bytes := 2 * wBytes w }
  | ⟨w, .ATOMIC _ _ _ _ a⟩ => some { addr := bAddrAt a, bytes := wBytes w }
  | ⟨_, .ATOMICB _ _ _ _ a⟩ => some { addr := bAddrAt a, bytes := 1 }
  | ⟨_, .ATOMICH _ _ _ _ a⟩ => some { addr := bAddrAt a, bytes := 2 }
  | ⟨w, .CAS _ _ _ a⟩ => some { addr := bAddrAt a, bytes := wBytes w }
  | ⟨_, .CASB _ _ _ a⟩ => some { addr := bAddrAt a, bytes := 1 }
  | ⟨_, .CASH _ _ _ a⟩ => some { addr := bAddrAt a, bytes := 2 }
  | ⟨w, .CASP _ _ _ _ _ a⟩ => some { addr := bAddrAt a, bytes := 2 * wBytes w }
  | _ => none

/-- Where an instruction loads `x30` (a 64-bit `ldr`, `ldur` or `ldp`), if it does. -/
def lrLoad : Instr → Option (Option (XRegOrSp × Int))
  | ⟨.W64, .LDR d (.addr a)⟩ => if isX30 d then some (addrAt a) else none
  | ⟨.W64, .LDUR d a⟩ => if isX30 d then some (uAddrAt a) else none
  | ⟨.W64, .LDP d₁ d₂ a⟩ =>
    if isX30 d₂ then some ((addrAt a).map fun (b, k) => (b, k + 8))
    else if isX30 d₁ then some (addrAt a) else none
  | _ => none

/-- The address operand of an access that may write its base back. -/
def wbAddr : Instr → Option AddrExpr
  | ⟨_, .LDR _ (.addr a)⟩ | ⟨_, .STR _ a⟩ | ⟨_, .LDP _ _ a⟩ | ⟨_, .STP _ _ a⟩ | ⟨_, .LDRB _ a⟩
  | ⟨_, .STRB _ a⟩ | ⟨_, .LDRSB _ a⟩ | ⟨_, .LDRH _ a⟩ | ⟨_, .STRH _ a⟩ | ⟨_, .LDRSH _ a⟩
  | ⟨_, .LDRSW _ (.addr a)⟩ | ⟨_, .LDPSW _ _ a⟩ => some a
  | _ => none

/-! ## The transfer -/

/-- The depth below `E` of an address `b + k`: known for `b = sp` with `sp` known and for
`b = x29` with `x29` known. -/
def depthOf (σ : St) : Option (XRegOrSp × Int) → Option Int
  | some (.SP, k) => σ.sp.map (· - k)
  | some (.reg .X29, k) => σ.fp.map (· - k)
  | _ => none

/-- The `n` bytes at `E − a` overlap the 8 at `E − s`. -/
def overlaps (a : Int) (n : Nat) (s : Int) : Bool := decide (s - 8 < a ∧ a - n < s)

/-- **The save cell after a store** (see the module documentation): a store the trace places of
the signed `x30` makes its cell the save cell; any other placed store over it forgets it. A
store the trace cannot place leaves it: the save cell is where the function stored the signed
value, and what an exit authenticates is whatever it then holds (the module documentation's
"What a certificate says about hardware"). -/
def storeSlot (σ : St) (st : Store) : Option (Int × PACKey) :=
  match depthOf σ st.addr with
  | none => σ.slot
  | some a =>
    match st.lr, σ.lr with
    | some o, .signed k => some (a - o, k)
    | _, _ => match σ.slot with
      | some (s, k) => if overlaps a st.bytes s then none else some (s, k)
      | none => none

/-- `sp` after an instruction that writes it: moved by a constant from `sp` or `x29`, or by a
pre- or post-indexed writeback; unknown otherwise. -/
def spAfter (σ : St) (i : Instr) : Option Int :=
  match i with
  | ⟨.W64, .ADD_e (.low .SP _) (.low .SP _) op⟩ => do
    let d ← σ.sp; let k ← amt σ.c16 op; pure (d - k)
  | ⟨.W64, .SUB_e (.low .SP _) (.low .SP _) op⟩ => do
    let d ← σ.sp; let k ← amt σ.c16 op; pure (d + k)
  | ⟨.W64, .ADD_e (.low .SP _) (.low (.reg .X29) _) op⟩ => do
    let f ← σ.fp; let k ← amt σ.c16 op; pure (f - k)
  | ⟨.W64, .SUB_e (.low .SP _) (.low (.reg .X29) _) op⟩ => do
    let f ← σ.fp; let k ← amt σ.c16 op; pure (f + k)
  | _ => match wbAddr i with
    | some a => match a.base with
      | .low .SP _ => do let d ← σ.sp; let k ← wbAmt a; pure (d - k)
      | _ => none
    | none => none

/-- `x29` after an instruction that writes it: `add x29, sp, #k` or `sub x29, sp, #k` with `sp`
known; unknown otherwise. -/
def fpAfter (σ : St) (i : Instr) : Option Int :=
  match i with
  | ⟨.W64, .ADD_e (.low (.reg .X29) _) (.low .SP _) op⟩ => do
    let d ← σ.sp; let k ← amt σ.c16 op; pure (d - k)
  | ⟨.W64, .SUB_e (.low (.reg .X29) _) (.low .SP _) op⟩ => do
    let d ← σ.sp; let k ← amt σ.c16 op; pure (d + k)
  | _ => none

/-- A 16-bit halfword. -/
def half (e : ConstExpr) : Option Nat :=
  match cnst e with
  | some v => if 0 ≤ v ∧ v < 65536 then some v.toNat else none
  | none => none

/-- `x16` after an instruction that writes it: `movz x16, #v, lsl #s`, or `movk x16, #v, lsl #s`
with `x16` known; unknown otherwise. -/
def c16After (σ : St) (i : Instr) : Option Nat :=
  match i with
  | ⟨.W64, .MOVZ d e s⟩ =>
    if isX16 d then (half e).map (· * 2 ^ s.toNat) else none
  | ⟨.W64, .MOVK d e s⟩ =>
    if isX16 d then do
      let c ← σ.c16
      let v ← half e
      pure (c - c / 2 ^ s.toNat % 65536 * 2 ^ s.toNat + v * 2 ^ s.toNat)
    else none
  | _ => none

/-- A register move `mov xD, xS` (`orr xD, xzr, xS` or `add xD, xS, #0`): `(D, S)`. -/
def movOf : Instr → Option (XReg × XReg)
  | ⟨.W64, .ORR_s (.low (.reg d) _) (.low .XZR _) e⟩ =>
    match e.reg with
    | .low (.reg r) _ => if e.amount = 0 ∧ e.shift = .LSL then some (d, r) else none
    | _ => none
  | ⟨.W64, .ADD_e (.low (.reg d) _) (.low (.reg r) _) (.imm e)⟩ =>
    if immAmt e = some 0 then some (d, r) else none
  | _ => none

/-- `x30` after an instruction that writes it: signed by `paciasp`/`pacibsp` with its key,
authenticated by `autiasp`/`autibsp`, reloaded from the save cell (the value stored there,
signed with its key: provenance), moved
back from the register holding the authenticated value, anything else otherwise. -/
def lrAfter (σ : St) (i : Instr) : Val :=
  match i with
  | ⟨_, .PACISP k⟩ => .signed k
  | ⟨_, .AUTISP _⟩ => .authed
  | _ => match lrLoad i with
    | some ad => match depthOf σ ad, σ.slot with
      | some a, some (s, k) => if a = s then .signed k else .other
      | _, _ => .other
    | none => match movOf i, σ.copy with
      | some (.X30, r), some c => if r = c then .authed else .other
      | _, _ => .other

/-- A call: `bl` or `blr`. -/
def isCallI : Instr → Bool
  | ⟨_, .BL _⟩ | ⟨_, .BLR _⟩ => true
  | _ => false

/-- The register holding the authenticated value after an instruction: the destination of a
move from `x30` holding it, or the one before unless the instruction (or a call) writes it. -/
def copyAfter (σ : St) (i : Instr) (w : Frame.Writes) : Option XReg :=
  match movOf i with
  | some (d, .X30) => if σ.lr = .authed ∧ d ≠ .X30 then some d else kept
  | _ => kept
where
  kept : Option XReg := match σ.copy with
    | some r => if w.xregs.contains r || isCallI i then none else some r
    | none => none

/-- The phase after an instruction: a signing starts the body, an authentication (`autiasp`,
`autibsp`) the window up to the exit; nothing else changes it. -/
def phaseAfter (p : Option Phase) : Instr → Option Phase
  | ⟨_, .PACISP _⟩ => some .body
  | ⟨_, .AUTISP _⟩ => some .post
  | _ => p

/-- **The transfer of an instruction** (see the module documentation), along its fallthrough
and its branch edges alike. -/
def next (σ : St) (i : Instr) : St :=
  let w := Frame.Writes.ofInstr i
  { sp := if w.sp then spAfter σ i else σ.sp
    fp := if w.xregs.contains .X29 then fpAfter σ i else σ.fp
    lr := if w.xregs.contains .X30 then lrAfter σ i else σ.lr
    slot := match store i with
      | some st => storeSlot σ st
      | none => σ.slot
    c16 := if isCallI i then none
      else if w.xregs.contains .X16 then c16After σ i else σ.c16
    copy := copyAfter σ i w
    ph := phaseAfter σ.ph i }

/-- **The probe loop's exit**, from the state `h` at its head: `x16 = 0`, and `sp` `q` pages below
`h`'s when `h` has `x16 = q ≥ 1` and `sp` known (the loop runs exactly `q` times), unknown
otherwise. -/
def counted (h : St) : St :=
  { h with
    sp := match h.sp, h.c16 with
      | some d, some q => if 1 ≤ q then some (d + 4096 * q) else none
      | _, _ => none
    c16 := some 0 }

/-! ## The obligations -/

/-- `paciasp`/`pacibsp` may sign: `x30 = ra` and `sp = E`. -/
def SignOk (σ : St) : Bool := decide (σ.lr = .entry) && decide (σ.sp = some 0)

/-- `autiasp`/`autibsp` may authenticate, and `retaa`/`retab` return, with key `k`: `x30` signed
with `k` and `sp = E`. -/
def AuthOk (k : PACKey) (σ : St) : Bool := decide (σ.lr = .signed k) && decide (σ.sp = some 0)

/-- `ret r` returns through the authenticated value: `r` is `x30` holding it, or the register
holding it. -/
def RetOk (r : Option XReg) (σ : St) : Bool :=
  decide (r = some .X30 ∧ σ.lr = .authed) || (r.isSome && decide (σ.copy = r))

/-- A tail call (an exit other than a return) forwards the authenticated return address in
`x30`. -/
def TailOk : Option St → Bool
  | none => true
  | some σ => decide (σ.lr = .authed)

/-- After an authentication (the phase, not what `x30` holds): only the window's allowlist may
follow, up to the exit. -/
def Authed : Option St → Bool
  | some σ => σ.ph != some .body && σ.ph != some .pre
  | none => false

/-- Before the signing (the phase, not what `x30` holds). -/
def Unsigned : Option St → Bool
  | some σ => σ.ph != some .body && σ.ph != some .post
  | none => false

/-- Only straight-line code may follow: before the signing (a function signs before it
branches, calls, loops or reaches a label), or with the authenticated value live. -/
def Straight (σ : Option St) : Bool := Authed σ || Unsigned σ

/-! ## Classifying the directives -/

/-- What the check reads of the program, built once (`Ctx.of`). -/
structure Ctx where
  /-- Callable entries (`entryLabels`). -/
  entry : Kraken.Label → Bool
  /-- Labels defined in some section. -/
  defined : Kraken.Label → Bool
  /-- `__stack_chk_fail` is not defined here, so a `bl` to it does not return (A7). -/
  failExtern : Bool
  /-- The declared bounds-checked tables. -/
  tables : List JumpTableDecl
  /-- Labels defined in executable sections. -/
  code : Kraken.Label → Bool
  /-- The verified slots of the declared bounds-checked tables (`slotSet`). -/
  slot : Layout.ItemPos → Bool
  /-- Names with no callable binding the symbol table shows: declared undefined weak
  (`nullableName`: possibly absent, with address 0) or common (`.comm`: data with no label). -/
  uncallable : Kraken.Label → Bool

/-- A direct branch that is not a call: `b`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`. -/
def isJump : Instr → Bool
  | ⟨_, .B _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩ | ⟨_, .TBZ _ _ _⟩
  | ⟨_, .TBNZ _ _ _⟩ => true
  | _ => false

/-- **The verified table slots**: the positions of the declared bounds-checked tables' words
that `check`'s table check verifies, the BTI check's (`Bti.tableSlotList`, which
`Bti.mem_tableSlotList` characterizes as `Bti.IsTableSlot`). Only a word at one of these is no
escaping address; a word of the same spelling elsewhere is. -/
def slotSet (t : Target) (p : Program) : Std.HashSet Layout.ItemPos :=
  .ofList (Bti.tableSlotList t p)

theorem slotSet_contains {t : Target} {p : Program} {pos : Layout.ItemPos} :
    (slotSet t p).contains pos = true ↔ Bti.IsTableSlot t p pos := by
  simp [slotSet, Bti.mem_tableSlotList]

/-- **The callable entries** (see the module documentation), `S` the verified table slots. -/
def entryLabels (t : Target) (p : Program) (S : Std.HashSet Layout.ItemPos) :
    List Kraken.Label :=
  (p.symbols.filterMap fun s => match s.definition with
    | some (.atLabel ..) =>
      if s.binding != .local || s.type == .function then some s.name else none
    | _ => none) ++
  (p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.flatMap fun
    | (.kraken (.instr i), _) => if isJump i then [] else AArch64.instrRefs i
    | (.kraken (.word _ e), ii) => if S.contains (si, ii) then [] else AArch64.constRefs e
    | _ => []) ++
  t.branchTargets

/-- The labels defined in a list of items. -/
def itemLabels (items : List Item) : List Kraken.Label :=
  items.filterMap fun
    | .kraken (.label l) => some l
    | _ => none

/-- The labels the program defines, with repetitions. -/
def allLabels (p : Program) : List Kraken.Label := p.sections.flatMap (itemLabels ·.items)

/-- The labels the executable sections define. -/
def codeLabels (p : Program) : List Kraken.Label :=
  p.sections.flatMap fun s => if s.name.isCode then itemLabels s.items else []

/-- The context of a program. -/
def Ctx.of (t : Target) (p : Program) : Ctx :=
  let S := slotSet t p
  let E : Std.HashSet Kraken.Label := .ofList (entryLabels t p S)
  let D : Std.HashSet Kraken.Label := .ofList (allLabels p)
  let K : Std.HashSet Kraken.Label := .ofList (codeLabels p)
  { entry := E.contains, defined := D.contains,
    failExtern := !D.contains Frame.stackChkFail,
    tables := t.jumpTables.filter (·.dflt.isSome), code := K.contains, slot := S.contains,
    uncallable := fun l => nullableName p.symbols l ||
      p.symbols.any fun s => s.name == l && s.isCommon }

/-! ## Escaping code addresses -/

/-- A constant naming `.`, the instruction's own address. -/
def hasDot : ConstExpr → Bool
  | .before_current_instruction | .after_current_instruction => true
  | .add a b | .sub a b => hasDot a || hasDot b
  | .pg_hi21 e | .lo12 e => hasDot e
  | _ => false

/-- A constant whose address is exactly a label's (or its GOT entry's): `l`, `:lo12:l`, a GOT
operator of `l`. -/
def exactRef : ConstExpr → Bool
  | .label _ | .lo12 (.label _) | .pg_hi21 (.label _) | .got_entry .. | .got_entry_lo12 .. => true
  | _ => false

/-- A constant that forms no code address but a label's own: it names no code label, or names
one exactly (`exactRef`). -/
def constOk (code : Kraken.Label → Bool) (c : ConstExpr) : Bool :=
  exactRef c || (AArch64.constRefs c).all (!code ·)

/-- An `adr`/`adrp` forms the address of a label (or its GOT entry), not a literal displacement
from the instruction. -/
def pcRelOk : Instr → Bool
  | ⟨_, .ADR _ c⟩ | ⟨_, .ADRP _ c⟩ => exactRef c
  | _ => true

/-- **An `adrp` is used only through its pair**: the next directive completes it in the same
register, before anything can read the page base it leaves (an address that is no label's):
`add r, r, :lo12:l` or a load into `r` from `[r, :lo12:l]` after `adrp r, l`, and
`ldr r, [r, :got_lo12:l]` after `adrp r, :got:l`. Any other `adrp` is refused. -/
def adrpPaired (ds : Array Directive) (j : Nat) : Instr → Bool
  | ⟨_, .ADRP (.low (.reg r) _) c⟩ =>
    let nm : Option Kraken.Label := match c with
      | .label l | .pg_hi21 (.label l) => some l
      | _ => none
    match ds[j + 1]? with
    | some (.instr ⟨.W64, .ADD_e (.low (.reg d) _) (.low (.reg b) _)
        (.imm ⟨.lo12 (.label l), .S0⟩)⟩) => decide (d = r ∧ b = r ∧ nm = some l)
    | some (.instr ⟨_, .LDR (.low (.reg d) _) (.addr ⟨.low (.reg b) _, .imm ⟨e, none⟩⟩)⟩) =>
      decide (d = r ∧ b = r) && match e, c with
        | .lo12 (.label l), _ => decide (nm = some l)
        | .got_entry_lo12 k l, .got_entry k' l' => decide (k = k' ∧ l = l')
        | _, _ => false
    | _ => false
  | _ => true

/-- A bare `adrp`. -/
def adrpMsg : String :=
  "an adrp not completed by the next instruction (add :lo12: or a load from :lo12: or \
  :got_lo12: of the same label, into the same register): the page base it leaves is no label's \
  address"

/-- **The operand forms of an item**: an instruction other than a direct branch (whose target
`dest` classifies) has no `.`-relative operand, no code label plus addend and no literal
`adr`/`adrp` displacement, and a data word no code label plus addend. An operand naming a label
names it exactly, so the label is collected as an entry (`entryLabels`). This restricts forms
only: an address formed later by register arithmetic is P1's (the module documentation). -/
def itemRefsOk (code : Kraken.Label → Bool) : Item → Bool
  | .kraken (.instr i) =>
    isJump i || (pcRelOk i && (AArch64.instrConsts i).all fun (_, c) => !hasDot c && constOk code c)
  | .kraken (.word _ e) => constOk code e
  | _ => true

/-- The directives of a section entry's items. The other items occupy no bytes, or are data
(`execData`), which the check refuses in code. -/
def codeDirs (items : List Item) : Array Directive :=
  (items.filterMap fun
    | .kraken d => some d
    | _ => none).toArray

/-- The alignments among the items: for each, the index of the directive it precedes in
`codeDirs` (the state there is the one it pads in) and its own index. Padding emits no-ops, so
an alignment is code that runs. -/
def codePads (items : List Item) : List (Nat × Nat) := go 0 items.zipIdx
where
  go (n : Nat) : List (Item × Nat) → List (Nat × Nat)
    | [] => []
    | (.kraken _, _) :: r => go (n + 1) r
    | (.align .., k) :: r => (n, k) :: go n r
    | _ :: r => go n r

/-- The indices of `codeDirs`' directives among the items, for the issues' positions. -/
def codeIdx (items : List Item) : Array Nat :=
  (items.zipIdx.filterMap fun
    | (.kraken _, k) => some k
    | _ => none).toArray

/-- The labels a section entry defines. -/
def dirLabels (ds : Array Directive) : List Kraken.Label :=
  ds.toList.filterMap fun
    | .label l => some l
    | _ => none

/-- Whether a section entry defines a label. -/
def hereOf (ds : Array Directive) : Kraken.Label → Bool :=
  (Std.HashSet.ofList (dirLabels ds)).contains

/-- Where a direct branch (or a resolved `br`) goes, from a section entry defining the labels
`here`: to a label of no executable section, or a name the symbol table declares undefined weak
or common, nowhere callable (`bad`); to a callable entry or a name not defined in the program, it
leaves the function (`exit`); to another label of the entry, it is an edge; anything else the trace
cannot follow (`bad`). -/
inductive Dest where
  | edge (l : Kraken.Label)
  | exit
  | bad
  deriving DecidableEq, Repr

/-- A branch inside the function. -/
def Dest.isEdge : Dest → Bool
  | .edge _ => true
  | _ => false

def dest (cx : Ctx) (here : Kraken.Label → Bool) : ConstExpr → Dest
  | .label l =>
    if cx.uncallable l || (cx.defined l && !cx.code l) then .bad
    else if cx.entry l then .exit else if here l then .edge l else if cx.defined l then .bad
    else .exit
  | _ => .bad

/-- The directives `ds[j − 4, j)` are the probe loop's head `l` and body
(`l: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1`). -/
def loopAt (ds : Array Directive) (j : Nat) (l : Kraken.Label) : Bool :=
  decide (4 ≤ j) && decide (ds[j - 4]? = some (.label l)) &&
    decide (ds[j - 3]? = some (Frame.subImm Frame.spReg Frame.spReg 1 true)) &&
    decide (ds[j - 2]? = some Frame.probeInstr) &&
    decide (ds[j - 1]? = some (Frame.subImm (Frame.xs .X16) (Frame.xs .X16) 1))

/-- The directives up to `ds[j]` end with `c`. -/
def endsWith (ds : Array Directive) (j : Nat) (c : List Directive) : Bool :=
  decide (c.length ≤ j + 1) && decide (ds.extract (j + 1 - c.length) (j + 1) = c.toArray)

/-- The cases of the declared bounds-checked tables whose whole dispatch
(`JumpTableDecl.dispatch`) ends at `ds[j]`. -/
def dispatchCases (cx : Ctx) (ds : Array Directive) (j : Nat) : List Kraken.Label :=
  cx.tables.flatMap fun d => if endsWith ds j d.dispatch then d.cases else []

/-- **How an instruction transfers control**, by its successors. -/
inductive Kind where
  /-- Falls through to the next directive only. -/
  | plain
  /-- A call: falls through when it returns. -/
  | call
  /-- No successor: a trap, or the protector's failure call (A7). -/
  | stop
  /-- `ret r` (`none` for `xzr`). -/
  | ret (r : Option XReg)
  /-- `retaa` (key A) or `retab` (key B). -/
  | retaa (k : PACKey)
  /-- An unconditional transfer to `d`. -/
  | jump (d : Dest)
  /-- A conditional transfer to `d`, or the next directive. -/
  | cond (d : Dest)
  /-- The probe loop's `cbnz x16` back to its head (`loopAt`). -/
  | loop
  /-- A recognized dispatch, to the cases `cs`. -/
  | dispatch (cs : List Kraken.Label)
  /-- A transfer whose successors the trace cannot classify: refused where reachable. -/
  | bad (why : String)
  deriving DecidableEq, Repr

/-- The label whose address the directives just before a `br r` at `ds[j]` form in `r`:
`adr r, l`; `adrp r, l; add r, r, :lo12:l`; or the GOT load `adrp r, :got:l;
ldr r, [r, :got_lo12:l]`. -/
def brTarget (ds : Array Directive) (j : Nat) (r : XReg) : Option Kraken.Label :=
  let x : RegOrZr .W64 := .low (.reg r) .W64
  let xs : RegOrSp .W64 := .low (.reg r) .W64
  match ds[j - 1]?, ds[j - 2]? with
  | some (.instr ⟨.W64, .ADR d (.label l)⟩), _ => if 1 ≤ j ∧ d = x then some l else none
  | some (.instr ⟨.W64, .ADD_e d s (.imm ⟨.lo12 (.label l), .S0⟩)⟩),
    some (.instr ⟨.W64, .ADRP d' (.label l')⟩) =>
    if 2 ≤ j ∧ d = xs ∧ s = xs ∧ d' = x ∧ l' = l then some l else none
  | some (.instr ⟨.W64, .LDR d (.addr ⟨b, .imm ⟨.got_entry_lo12 .got l, none⟩⟩)⟩),
    some (.instr ⟨.W64, .ADRP d' (.got_entry .got l')⟩) =>
    if 2 ≤ j ∧ d = x ∧ b = xs ∧ d' = x ∧ l' = l then some l else none
  | _, _ => none

/-- An unresolved `br`. -/
def brMsg : String :=
  "a br whose target the trace cannot resolve (only a declared bounds-checked table's dispatch, \
  or an address formed just before by adr, adrp and add, or a GOT load)"

/-- A call to no plain label. -/
def blMsg : String := "a bl whose target is not a plain label (its callee would be no entry)"

/-- **The kind of the instruction `i` at `ds[j]`**. -/
def kind (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (j : Nat) (i : Instr) :
    Kind :=
  match i with
  | ⟨_, .RET r⟩ => .ret (match r with
    | .low (.reg x) _ => some x
    | _ => none)
  | ⟨_, .RETA k⟩ => .retaa k
  | ⟨_, .BR t⟩ =>
    match dispatchCases cx ds j with
    | [] => match t with
      | .low (.reg r) _ => match brTarget ds j r with
        | some l => .jump (dest cx here (.label l))
        | none => .bad brMsg
      | _ => .bad brMsg
    | cs => .dispatch cs
  | ⟨_, .B t⟩ => .jump (dest cx here t)
  | ⟨.W64, .CBNZ r (.label l)⟩ =>
    if isX16 r && loopAt ds j l && !cx.entry l then .loop else .cond (dest cx here (.label l))
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ | ⟨_, .TBZ _ _ t⟩ | ⟨_, .TBNZ _ _ t⟩ =>
    .cond (dest cx here t)
  | ⟨_, .BL t⟩ => match t with
    | .label l => if l = Frame.stackChkFail && cx.failExtern then .stop else .call
    | _ => .bad blMsg
  | ⟨_, .BLR _⟩ => .call
  | ⟨_, .BRK _⟩ | ⟨_, .UDF _⟩ => .stop
  | _ => .plain

/-- `paciasp` or `pacibsp`. -/
def isSign : Instr → Bool
  | ⟨_, .PACISP _⟩ => true
  | _ => false

/-- The key of `autiasp` (A) or `autibsp` (B). -/
def authKey : Instr → Option PACKey
  | ⟨_, .AUTISP k⟩ => some k
  | _ => none

/-- An instruction that reads memory (or prefetches). -/
def isLoad : Instr → Bool
  | ⟨_, .LDR _ _⟩ | ⟨_, .LDUR _ _⟩ | ⟨_, .LDP _ _ _⟩ | ⟨_, .LDRB _ _⟩ | ⟨_, .LDURB _ _⟩
  | ⟨_, .LDRSB _ _⟩ | ⟨_, .LDURSB _ _⟩ | ⟨_, .LDRH _ _⟩ | ⟨_, .LDURH _ _⟩ | ⟨_, .LDRSH _ _⟩
  | ⟨_, .LDURSH _ _⟩ | ⟨_, .LDRSW _ _⟩ | ⟨_, .LDURSW _ _⟩ | ⟨_, .LDPSW _ _ _⟩ | ⟨_, .LDAR _ _⟩
  | ⟨_, .LDARB _ _⟩ | ⟨_, .LDARH _ _⟩ | ⟨_, .LDAPR _ _⟩ | ⟨_, .LDAPRB _ _⟩ | ⟨_, .LDAPRH _ _⟩
  | ⟨_, .LDXR _ _⟩ | ⟨_, .LDXRB _ _⟩ | ⟨_, .LDXRH _ _⟩ | ⟨_, .LDAXR _ _⟩ | ⟨_, .LDAXRB _ _⟩
  | ⟨_, .LDAXRH _ _⟩ | ⟨_, .LDXP _ _ _⟩ | ⟨_, .LDAXP _ _ _⟩ | ⟨_, .PRFM _ _⟩ => true
  | _ => false

/-- An exit's instruction: `ret`, `retaa`/`retab`, `b`, `br`. -/
def isExitI : Instr → Bool
  | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ | ⟨_, .B _⟩ | ⟨_, .BR _⟩ => true
  | _ => false

/-- `ds[j]` is part of a recognized tail call's target setup: the next directive, or the one
after, is a `br` whose target `brTarget` resolves through it. -/
def tailSetupAt (ds : Array Directive) (j : Nat) : Bool :=
  let at_ := fun k => match ds[k]? with
    | some (.instr ⟨_, .BR (.low (.reg r) _)⟩) => (brTarget ds k r).isSome
    | _ => false
  at_ (j + 1) ||
    (at_ (j + 2) && match ds[j + 2]? with
      | some (.instr ⟨_, .BR (.low (.reg r) _)⟩) => match ds[j + 1]? with
        | some (.instr ⟨_, .ADR _ _⟩) => false
        | _ => decide (ds[j]? ≠ none) && (brTarget ds (j + 2) r).isSome
      | _ => false)

/-- **The window's allowlist**, all that may run between an authentication and the exit: a
register move (`movOf`), the exit's own instruction, and a recognized tail call's target setup
(`tailSetupAt`). -/
def windowOk (ds : Array Directive) (j : Nat) (i : Instr) : Bool :=
  (movOf i).isSome || isExitI i || tailSetupAt ds j

/-! ## The specification -/

/-- The obligations of an instruction at a reachable point `σ`, whatever its successors: the
signing's and the authentication's. -/
def InstrOk (i : Instr) (σ : St) : Prop :=
  (isSign i = true → SignOk σ = true) ∧ (∀ k, authKey i = some k → AuthOk k σ = true)

/-- **The rule of a transfer** to `d` from a point `σ` whose successor state is `s`: to a label of
the entry, covered by the label's state `H l`; out of the function, a tail call; untraceable,
unreachable. -/
def EdgeRule (H : Kraken.Label → Option St) (σ s : Option St) : Dest → Prop
  | .edge l => le s (H l) = true
  | .exit => TailOk σ = true
  | .bad => σ = none

/-- **The rule of an instruction's transfer** of kind `k`, from `σ` before it with successor
state `s` (`C (j + 1)` the state after it). -/
def KindRule (cx : Ctx) (here : Kraken.Label → Bool) (C : Nat → Option St)
    (H : Kraken.Label → Option St) (j : Nat) (σ s : Option St) : Kind → Prop
  | .plain => le s (C (j + 1)) = true
  | .call => Straight σ = false ∧ le s (C (j + 1)) = true
  | .stop => True
  | .ret r => ∀ x, σ = some x → RetOk r x = true
  | .retaa k => ∀ x, σ = some x → AuthOk k x = true
  | .jump d => (Straight σ = true → d.isEdge = false) ∧ EdgeRule H σ s d
  | .cond d => Straight σ = false ∧ EdgeRule H σ s d ∧ le s (C (j + 1)) = true
  | .loop => Straight σ = false ∧ le ((C (j - 3)).map counted) (C (j + 1)) = true
  | .dispatch cs => Straight σ = false ∧ ∀ c ∈ cs, EdgeRule H σ s (dest cx here (.label c))
  | .bad _ => σ = none

/-- **The rule of the directive `ds[j]`** with the certificate: `C j` the state before `ds[j]`,
`H l` the state at the label `l`; in the context `cx`, for an entry defining the labels `here`. -/
def DirRule (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (C : Nat → Option St)
    (H : Kraken.Label → Option St) (j : Nat) : Directive → Prop
  | .label l =>
    if cx.entry l = true then TailOk (C j) = true ∧ C (j + 1) = some St.entry
    else Straight (C j) = false ∧ le (C j) (H l) = true ∧ C (j + 1) = H l
  | .instr i =>
    (∀ x, C j = some x → InstrOk i x) ∧ (Authed (C j) = true → windowOk ds j i = true) ∧
      adrpPaired ds j i = true ∧
      KindRule cx here C H j (C j) ((C j).map (next · i)) (kind cx here ds j i)
  | .byteArray _ | .word .. => le (C j) (C (j + 1)) = true

/-- **The rules of a code section entry** with directives `ds`: nothing flows into its start,
every directive's rule holds, and nothing falls off its end. -/
structure EntryRules (cx : Ctx) (ds : Array Directive) (pads : List (Nat × Nat))
    (C : Nat → Option St) (H : Kraken.Label → Option St) : Prop where
  start : C 0 = none
  rules : ∀ j (h : j < ds.size), DirRule cx (hereOf ds) ds C H j ds[j]
  /-- No alignment padding runs after an authentication (only the window's allowlist does). -/
  pads_ok : ∀ jk ∈ pads, Authed (C jk.1) = false
  stops : C ds.size = none

/-- Data in a code section: raw bytes, a data word or nonzero zero fill. -/
def execData : Item → Bool
  | .kraken (.byteArray b) => b.size != 0
  | .kraken (.word ..) => true
  | .zero n => n != 0
  | _ => false

/-- **What `--pac-ret` needs of a program** (see the module documentation): no writable code, no
data in code, labels defined once, the operand forms (`itemRefsOk`, which also collects the
labels operands name as entries), and a certificate for every code section entry. -/
structure PacSpec (t : Target) (p : Program) : Prop where
  noWx : ∀ s ∈ p.sections, s.name.isCode = true → s.name.flags.write = false
  noData : ∀ s ∈ p.sections, s.name.isCode = true → ∀ it ∈ s.items, execData it = false
  once : (allLabels p).Nodup
  refs : ∀ si s, p.sections[si]? = some s → ∀ ii it, s.items[ii]? = some it →
    (Ctx.of t p).slot (si, ii) = false → itemRefsOk (Ctx.of t p).code it = true
  cert : ∀ s ∈ p.sections, s.name.isCode = true →
    ∃ C H, EntryRules (Ctx.of t p) (codeDirs s.items) (codePads s.items) C H

/-! ## The check -/

/-- The state after `ds[j]` along its fallthrough, from `σ` before it (`C` the states before
`ds[0..j]`). -/
def flowAt (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) (C : Array (Option St)) (j : Nat) (σ : Option St) :
    Directive → Option St
  | .label l => if cx.entry l then some St.entry else H l
  | .instr i =>
    match kind cx here ds j i with
    | .plain | .call | .cond _ => σ.map (next · i)
    | .loop => (C[j - 3]?.getD none).map counted
    | _ => none
  | .byteArray _ | .word .. => σ

/-- The flows of `ds[j]` into labels of the entry: its fallthrough into a label that is no
callable entry, and its edges. -/
def edgeFlows (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (j : Nat)
    (σ : Option St) : Directive → List (Kraken.Label × Option St)
  | .label l => if cx.entry l then [] else [(l, σ)]
  | .instr i =>
    let s := σ.map (next · i)
    match kind cx here ds j i with
    | .jump (.edge l) | .cond (.edge l) => [(l, s)]
    | .dispatch cs => cs.filterMap fun c => match dest cx here (.label c) with
      | .edge l => some (l, s)
      | _ => none
    | _ => []
  | _ => []

/-- The label states, absent for an unreachable label. -/
abbrev LabelMap := Std.HashMap Kraken.Label St

/-- Join `s` into the state at `l`. -/
def LabelMap.add (H : LabelMap) (l : Kraken.Label) (s : Option St) : LabelMap :=
  match join (H.get? l) s with
  | some x => H.insert l x
  | none => H

/-- One pass over the entry, joining each flow into its label as it goes (so a forward flow
reaches its label in the same pass). -/
def growPass (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (H₀ : LabelMap) :
    LabelMap :=
  ((List.range ds.size).foldl (init := (H₀, #[none])) fun (H, C) j =>
    let σ := C[j]?.getD none
    match ds[j]? with
    | some d =>
      let H := (edgeFlows cx here ds j σ d).foldl (fun H (l, s) => H.add l s) H
      (H, C.push (flowAt cx here ds (H.get? ·) C j σ d))
    | none => (H, C.push none)).1

/-- **The states**, before each directive, with the label states fixed. -/
def walk (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) : Array (Option St) :=
  (List.range ds.size).foldl (init := #[none]) fun C j =>
    C.push (match ds[j]? with
      | some d => flowAt cx here ds H C j (C[j]?.getD none) d
      | none => none)

/-- Iterate `growPass` until the label states do not change, at most `fuel` times; with whether
they converged. -/
def solve (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (labels : List Kraken.Label) : Nat → LabelMap → LabelMap × Bool
  | 0, H => (H, false)
  | n + 1, H =>
    let H' := growPass cx here ds H
    if labels.all fun l => H'.get? l == H.get? l then (H, true) else solve cx here ds labels n H'

/-- The passes `solve` is given: each label's state only grows, through at most 8 values
(unreachable, then each of a state's 7 known-or-unknown parts unknown in turn). -/
def fuelOf (labels : List Kraken.Label) : Nat := 8 * labels.length + 2

/-- An issue unless `b`. -/
def need (b : Bool) (msg : String) : List String := if b then [] else [msg]

/-- A branch to `Dest.bad`. -/
def destMsg : String :=
  "a branch the trace cannot follow (to another section's label that is no entry, to a label \
  of no executable section, to an undefined weak or common symbol, or not to a label)"

/-- The issues of a transfer (`EdgeRule`). -/
def edgeIssues (H : Kraken.Label → Option St) (σ s : Option St) : Dest → List String
  | .edge l => need (le s (H l)) s!"the trace's state at {l} does not cover a branch to it"
  | .exit => need (TailOk σ)
      "a tail call (a branch out of the function) without the authenticated return address in x30"
  | .bad => need σ.isNone destMsg

def signMsg : String :=
  "paciasp/pacibsp where x30 is not the incoming return address or sp is not the entry sp"

def authMsg : String :=
  "autiasp/autibsp where x30 is not the return address signed with that key or sp is not the \
  entry sp"

/-- The issues of the obligations `InstrOk`. -/
def instrIssues (i : Instr) (σ : St) : List String :=
  need (!isSign i || SignOk σ) signMsg ++
  match authKey i with
  | some k => need (AuthOk k σ) authMsg
  | none => []

/-- A branch between the authentication and the exit. -/
def windowMsg (what : String) : String :=
  s!"{what} between the authentication and the function's exit (only straight-line code may \
    follow it)"

/-- A branch between the authentication and the exit, or before the signing. -/
def windowMsgOf (σ : Option St) (what : String) : String :=
  if Unsigned σ then
    s!"{what} before the signing (a function signs before it branches, calls, loops or reaches \
    a label)"
  else windowMsg what

/-- The issues of an instruction's transfer (`KindRule`). -/
def kindIssues (cx : Ctx) (here : Kraken.Label → Bool) (C : Nat → Option St)
    (H : Kraken.Label → Option St) (j : Nat) (σ s : Option St) : Kind → List String
  | .plain => need (le s (C (j + 1))) "internal: the fallthrough state"
  | .call => need (!Straight σ) (windowMsgOf σ "a call") ++
      need (le s (C (j + 1))) "internal: the fallthrough state"
  | .stop => []
  | .ret r => match σ with
    | some x => need (RetOk r x) "ret through a register not holding the authenticated return \
        address"
    | none => []
  | .retaa k => match σ with
    | some x => need (AuthOk k x)
        "retaa/retab where x30 is not the return address signed with that key or sp is not the \
        entry sp"
    | none => []
  | .jump d => need (!Straight σ || !d.isEdge)
        (windowMsgOf σ "a branch inside the function") ++ edgeIssues H σ s d
  | .cond d => need (!Straight σ) (windowMsgOf σ "a conditional branch") ++
      edgeIssues H σ s d ++ need (le s (C (j + 1))) "internal: the fallthrough state"
  | .loop => need (!Straight σ) (windowMsgOf σ "a loop") ++
      need (le ((C (j - 3)).map counted) (C (j + 1))) "internal: the loop's exit state"
  | .dispatch cs => need (!Straight σ) (windowMsgOf σ "a dispatch") ++
      cs.flatMap fun c => edgeIssues H σ s (dest cx here (.label c))
  | .bad why => need σ.isNone why

/-- The issues of an instruction's obligations at a point. -/
def pointIssues (i : Instr) : Option St → List String
  | some x => instrIssues i x
  | none => []

/-- **The issues of `ds[j]`** (`DirRule`). -/
def dirIssues (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (C : Nat → Option St) (H : Kraken.Label → Option St) (j : Nat) : Directive → List String
  | .label l =>
    if cx.entry l then
      need (TailOk (C j)) s!"falls into the function entry {l} without the authenticated \
        return address in x30 (a tail call)" ++
      need (C (j + 1) == some St.entry) "internal: the entry state"
    else
      need (!Straight (C j)) (windowMsgOf (C j) s!"the label {l}") ++
      need (le (C j) (H l)) s!"the trace's state at {l} does not cover the fallthrough to it" ++
      need (C (j + 1) == H l) "internal: the label state"
  | .instr i =>
    pointIssues i (C j) ++
    need (!Authed (C j) || windowOk ds j i)
      (windowMsg "an instruction other than a register move, the exit or a tail call's target \
      setup") ++
    need (adrpPaired ds j i) adrpMsg ++
    kindIssues cx here C H j (C j) ((C j).map (next · i)) (kind cx here ds j i)
  | .byteArray _ | .word .. => need (le (C j) (C (j + 1))) "internal: the state across data"

/-- The PACM hint (`hint #39`), as a data word. -/
def pacmWord : Int := 0xd50324ff

/-- The PACM hint's bytes, little-endian. -/
def pacmBytes : List UInt8 := [0xff, 0x24, 0x03, 0xd5]

/-- A byte list holding the PACM hint at a multiple of 4. -/
def pacmIn : List UInt8 → Bool
  | a :: b :: c :: d :: rest => [a, b, c, d] == pacmBytes || pacmIn rest
  | _ => false

/-- Raw bytes holding the PACM hint at a word boundary, in one pass. -/
def hasPacm (b : ByteArray) : Bool := pacmIn b.toList

/-- The PACM hint's reason. -/
def pacmMsg : String :=
  "the PACM hint (hint #39, here as data) in a --pac-ret object: PSTATE.PACM must stay clear (A8)"

/-- The reason for data in code; the PACM hint gets its own. -/
def dataMsg : Item → String
  | .kraken (.word 4 (.int64 v)) =>
    if v.toInt = pacmWord ∨ v.toInt = pacmWord - 2 ^ 32 then pacmMsg
    else "data in an executable section: the trace cannot show it is never executed"
  | .kraken (.byteArray b) =>
    if hasPacm b then pacmMsg
    else "data in an executable section: the trace cannot show it is never executed"
  | _ => "data in an executable section: the trace cannot show it is never executed"

/-- The certificate the check computes for a code section entry: the label states `solve`
finds, the states `walk` computes from them, and whether `solve` converged. -/
structure Cert where
  C : Nat → Option St
  H : Kraken.Label → Option St
  ok : Bool

def certOf (cx : Ctx) (ds : Array Directive) : Cert :=
  let here := hereOf ds
  let labels := dirLabels ds
  let (Hm, ok) := solve cx here ds labels (fuelOf labels) {}
  let H := (Hm.get? ·)
  let Ca := walk cx here ds H
  { C := fun j => Ca[j]?.getD none, H, ok }

/-- **The issues of a code section entry.** -/
def entryIssues (cx : Ctx) (si : Nat) (s : Section) : List (Pos × String) :=
  let ds := codeDirs s.items
  let idx := codeIdx s.items
  let here := hereOf ds
  let c := certOf cx ds
  let at_ := fun j => Pos.item si (idx[j]?.getD 0)
  (if c.ok then [] else [(.section si, "internal: the trace did not converge")]) ++
  (s.items.zipIdx.filterMap fun (it, k) =>
    if execData it then some (Pos.item si k, dataMsg it) else none) ++
  ((List.range ds.size).flatMap fun j => match ds[j]? with
    | some d => (dirIssues cx here ds c.C c.H j d).map (at_ j, ·)
    | none => []) ++
  ((codePads s.items).flatMap fun (j, k) =>
    (need (!Authed (c.C j)) (windowMsg "alignment padding")).map (Pos.item si k, ·)) ++
  (need (c.C 0).isNone "internal: the start state").map (.section si, ·) ++
  (need (c.C ds.size).isNone "falls off the end of the section's code").map
    (Pos.item si (s.items.length - 1), ·)

/-- Labels defined twice, with a set of the ones seen. -/
def dupLabels (seen : Std.HashSet Kraken.Label) : List Kraken.Label → List Kraken.Label
  | [] => []
  | l :: ls => if seen.contains l then l :: dupLabels seen ls else dupLabels (seen.insert l) ls

/-- The reason for an item escaping a code address that is no label's. -/
def refMsg : String :=
  "a code address that is no label's (a code label plus an addend, or an address relative to \
  the instruction): it would be a callable entry the trace cannot start from"

/-- The items escaping a code address that is no label's (`itemRefsOk`), table slots aside. -/
def refIssues (cx : Ctx) (p : Program) : List (Pos × String) :=
  p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.filterMap fun (it, ii) =>
    if !cx.slot (si, ii) && !itemRefsOk cx.code it then some (Pos.item si ii, refMsg) else none

/-- A writable executable section: its code may change after the check. -/
def wxMsg : String :=
  "a writable executable section: the code that runs may not be the code checked"

/-- The writable executable sections. -/
def wxIssues (p : Program) : List (Pos × String) :=
  p.sections.zipIdx.filterMap fun (s, si) =>
    if s.name.isCode && s.name.flags.write then some (.section si, wxMsg) else none

/-- **The PAC check**, conservative: a program without issues has `PacSpec`
(`pacIssues_sound`); a program with some may still meet PLAN.md's policy. -/
def pacIssues (t : Target) (p : Program) : List (Pos × String) :=
  let cx := Ctx.of t p
  ((dupLabels {} (allLabels p)).map fun l => (.section 0, s!"the label {l} is defined twice")) ++
  refIssues cx p ++
  (p.sections.zipIdx.flatMap fun (s, si) => if s.name.isCode then entryIssues cx si s else []) ++
  wxIssues p

/-! ## The check is sound -/

theorem need_eq_nil {b : Bool} {m : String} : need b m = [] ↔ b = true := by
  cases b <;> simp [need]

theorem edgeRule_of_issues {H : Kraken.Label → Option St} {σ s : Option St} {d : Dest}
    (h : edgeIssues H σ s d = []) : EdgeRule H σ s d := by
  cases d <;> simp_all [edgeIssues, EdgeRule, need_eq_nil]

theorem instrOk_of_issues {i : Instr} {σ : St} (h : instrIssues i σ = []) : InstrOk i σ := by
  simp only [instrIssues, List.append_eq_nil_iff, need_eq_nil, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  constructor
  · intro hs; simpa [hs] using h.1
  · intro k hk
    have := h.2
    rw [hk] at this
    simpa [need_eq_nil] using this

theorem kindRule_of_issues {cx : Ctx} {here : Kraken.Label → Bool} {C : Nat → Option St}
    {H : Kraken.Label → Option St} {j : Nat} {σ s : Option St} {k : Kind}
    (h : kindIssues cx here C H j σ s k = []) : KindRule cx here C H j σ s k := by
  cases k with
  | plain => simpa [kindIssues, KindRule, need_eq_nil] using h
  | call =>
    simp only [kindIssues, List.append_eq_nil_iff, need_eq_nil, Bool.not_eq_true'] at h
    exact h
  | stop => trivial
  | ret r =>
    intro x hx
    subst hx
    simpa [kindIssues, need_eq_nil] using h
  | retaa k =>
    intro x hx
    subst hx
    simpa [kindIssues, need_eq_nil] using h
  | jump d =>
    simp only [kindIssues, List.append_eq_nil_iff, need_eq_nil, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    refine ⟨fun ha => ?_, edgeRule_of_issues h.2⟩
    rcases h.1 with h1 | h1
    · rw [ha] at h1; cases h1
    · exact h1
  | cond d =>
    simp only [kindIssues, List.append_eq_nil_iff, need_eq_nil, Bool.not_eq_true'] at h
    exact ⟨h.1.1, edgeRule_of_issues h.1.2, h.2⟩
  | loop =>
    simp only [kindIssues, List.append_eq_nil_iff, need_eq_nil, Bool.not_eq_true'] at h
    exact h
  | dispatch cs =>
    simp only [kindIssues, List.append_eq_nil_iff, need_eq_nil, Bool.not_eq_true',
      List.flatMap_eq_nil_iff] at h
    exact ⟨h.1, fun c hc => edgeRule_of_issues (h.2 c hc)⟩
  | bad why => simpa [kindIssues, KindRule, need_eq_nil] using h

/-- **A directive without issues satisfies its rule.** -/
theorem dirRule_of_issues {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive}
    {C : Nat → Option St} {H : Kraken.Label → Option St} {j : Nat} {d : Directive}
    (h : dirIssues cx here ds C H j d = []) : DirRule cx here ds C H j d := by
  cases d with
  | label l =>
    by_cases he : cx.entry l = true
    · simp only [dirIssues, DirRule, he, ite_true, List.append_eq_nil_iff, need_eq_nil,
        beq_iff_eq] at h ⊢
      exact h
    · simp only [dirIssues, DirRule, he, Bool.false_eq_true, ite_false, List.append_eq_nil_iff,
        need_eq_nil, beq_iff_eq, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩
  | instr i =>
    simp only [dirIssues, List.append_eq_nil_iff] at h
    obtain ⟨⟨⟨hσ, hw⟩, hp⟩, hk⟩ := h
    refine ⟨fun x hx => ?_, fun ha => ?_, by simpa [need_eq_nil] using hp, kindRule_of_issues hk⟩
    · rw [hx] at hσ
      exact instrOk_of_issues hσ
    · simpa [need_eq_nil, ha] using hw
  | byteArray _ => simpa [dirIssues, DirRule, need_eq_nil] using h
  | word _ _ => simpa [dirIssues, DirRule, need_eq_nil] using h

theorem nodup_of_dupLabels {seen : Std.HashSet Kraken.Label} {L : List Kraken.Label}
    (h : dupLabels seen L = []) : L.Nodup ∧ ∀ x ∈ L, seen.contains x = false := by
  induction L generalizing seen with
  | nil => simp
  | cons l ls ih =>
    unfold dupLabels at h
    split at h
    · cases h
    · rename_i hl
      obtain ⟨hn, hs⟩ := ih h
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩, ?_⟩
      · have := hs l hm
        simp [Std.HashSet.contains_insert] at this
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using hl
        · have := hs x hx
          simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2

/-- **A code section entry without issues has a certificate**: the states `walk` computes from
the label states `solve` found. -/
theorem entryRules_of_issues {cx : Ctx} {si : Nat} {s : Section} (h : entryIssues cx si s = []) :
    (∀ it ∈ s.items, execData it = false) ∧
      ∃ C H, EntryRules cx (codeDirs s.items) (codePads s.items) C H := by
  unfold entryIssues at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, need_eq_nil,
    Option.isNone_iff_eq_none, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨_, hdata⟩, hdirs⟩, hpads⟩, h0⟩, hend⟩ := h
  refine ⟨fun it hit => ?_, (certOf cx (codeDirs s.items)).C, (certOf cx (codeDirs s.items)).H,
    ⟨h0, fun j hj => ?_, fun jk hjk => ?_, hend⟩⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hit
    have := hdata (it, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk))
    simpa using this
  · have := hdirs j (List.mem_range.mpr hj)
    rw [Array.getElem?_eq_getElem hj] at this
    simp only [List.map_eq_nil_iff] at this
    exact dirRule_of_issues this
  · have := hpads jk hjk
    simpa using this

/-- **The PAC check is sound**: a program it passes has `PacSpec`. -/
theorem pacIssues_sound {t : Target} {p : Program} (h : pacIssues t p = []) : PacSpec t p := by
  unfold pacIssues at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨⟨hdup, hrefs⟩, hsec⟩, hwx⟩ := h
  have key : ∀ s ∈ p.sections, s.name.isCode = true →
      (∀ it ∈ s.items, execData it = false) ∧
        ∃ C H, EntryRules (Ctx.of t p) (codeDirs s.items) (codePads s.items) C H := by
    intro s hs hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have := hsec (s, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk))
    simp only [hc, ite_true] at this
    exact entryRules_of_issues this
  refine ⟨fun s hs hc => ?_, fun s hs hc => (key s hs hc).1, (nodup_of_dupLabels hdup).1, ?_,
    fun s hs hc => (key s hs hc).2⟩
  · unfold wxIssues at hwx
    simp only [List.filterMap_eq_nil_iff] at hwx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have := hwx (s, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk))
    simpa [hc] using this
  intro si s hs ii it hit hslot
  unfold refIssues at hrefs
  simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hrefs
  have := hrefs (s, si) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs)) (it, ii)
    (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit))
  simpa [hslot] using this

end AArch64Asm.Pac
