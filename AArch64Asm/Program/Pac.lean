/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Interface
public import AArch64Asm.Frame.Code

/-!
# The PAC check: `PacSpec` and `pacIssues`

Milestone 21, step 21.10a. Under `--pac-ret` the object's `GNU_PROPERTY_AARCH64_FEATURE_1_AND`
note may declare PAC only when every function in every executable section signs its return
address and every exit uses it only after authenticating it with the signing key and the same
modifier (PLAN.md, *ELF hygiene*). `pacIssues` establishes this by a syntactic trace of the
incoming return address over each code section entry's directives, in the style of x86-64's
`shstkIssues`, and produces a **certificate**: an abstract state at every point (`St`). `PacSpec`
is the declarative rule system the certificate must satisfy (`DirRule`), and
`pacIssues_sound : pacIssues t p = [] → PacSpec t p` says the check only passes programs that
have one. Step 21.12 sets the bit from it.

**The abstract state** (`St`), at a point of a function entered with `sp = E` and return address
`ra` in `x30`: the depth `E − sp` when known (`sp`), `E − x29` when known (`fp`), what `x30` holds
(`lr`: `ra` itself before the signing (`entry`), `ra` signed with key `k` and modifier `E`
(`signed k`), `ra` as an authentication gave it back (`authed`), or anything else (`other`)), the
stack cell `[E − s, E − s + 8)` known to hold the value signed with key `k` (`slot`), the value of
`x16` when it is a known constant (`c16`, for the frame code's `movz`/`movk x16` adjustments and
probe loop counts), and a register other than `x30` known to hold the authenticated value
(`copy`, set by a move `mov xN, x30`). Every field is a flat lattice: a known value, or unknown (`none`, `other`); `none :
Option St` is an unreachable point. The order is `le`, the join `join`.

**The rules** (`DirRule`, per directive; `EntryRules`, per code section entry):
* **coverage**: a callable entry (`entryLabels`: a symbol defined at a code label that is global,
  weak or a function; the target of a `bl`; a label referenced other than by a direct branch
  (`b`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`), so by `adr`, `adrp`, `add :lo12:`, a GOT form, a
  literal, or a data word other than a declared bounds-checked table's words; a declared
  indirect branch target) starts in `St.entry`: `sp = E`, `x30 = ra`, nothing else known. Every
  successor of a reachable point has a state that covers what flows there (`le`), so the
  certificate covers every entry and all its successors;
* **signing and the key**: `paciasp` (key A) or `pacibsp` (key B) signs `ra` with the entry `sp`:
  it needs `x30 = ra` and `sp = E` (`SignOk`). The state records the key, and `autiasp`/`autibsp`
  and `retaa`/`retab` need the value signed with their own key and `sp = E` (`AuthOk`), so a
  function authenticates with the key it signed with, and mixed keys are refused;
* **the transfer** of each instruction (`next`): what it writes, by `Frame.Writes.ofInstr`
  (destination registers and the base of a pre- or post-indexed access), with the effects the
  trace follows: `sp` and `x29` moved by constants (`add`/`sub` of an immediate, or of
  `x16, uxtx` with `x16` known), pre- and post-indexed writebacks of `sp`, `add x29, sp, #k`,
  `add sp, x29, #k`; `x30` signed by `paciasp`/`pacibsp`, authenticated by `autiasp`/`autibsp`,
  reloaded from the slot (then signed again), moved back from `copy`, and clobbered by a call or
  any other write; `copy` set by `mov xN, x30` (`orr xN, xzr, x30` or `add xN, x30, #0`) of the
  authenticated value and lost when `xN` is written or at a call; a **store whose
  address the trace knows** (`[sp, #k]` with `sp` known, `[x29, #k]` with `x29` known) of the
  signed `x30` makes its cell the slot, and any other such store over the slot invalidates it;
  a call clobbers `x16` and keeps the rest;
* **the probe loops**: a loop `l: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1;
  cbnz x16, l` (step 21.3's `loopProg`, and the dynamic descent's) is classified as a loop: its
  `cbnz` goes back only to `l`, and leaves it with `x16 = 0` and `sp` `q` pages below the state
  at `l` when that state has `x16 = q ≥ 1` known, unknown otherwise (`counted`). This is the
  symbolic depth of the generated loops: a dynamic allocation's descent leaves `sp` unknown,
  and `add sp, x29, #0` restores it;
* **the exits**, classified by their successors, not by opcode (`kind`, `dest`): a `ret`, whatever
  register it names, must branch through the authenticated value (`x30` holding it, or the
  register `copy` names: `RetOk`); a `retaa`/`retab` must find the value signed with its key in
  `x30` with `sp = E` (it authenticates itself); every other transfer that
  leaves the invocation (a `b` or a taken conditional branch to a callable entry or to a name
  not defined in the program, a fallthrough into a callable entry, a `br` that is not a
  recognized dispatch) is a tail call and must have the authenticated value in `x30`
  (`TailOk`). A `br` that ends a declared bounds-checked table's whole dispatch
  (`JumpTableDecl.dispatch`, `dispatchCases`) goes to the table's cases; a `bl`/`blr` is a
  call, whose continuation is followed. A branch whose target is none of these (a label of
  another section entry that is no entry, or not a plain label) is refused when reached;
* **between the authentication and the branch**, only straight-line code: with the
  authenticated value live in `x30` or `copy`, no label, no call and no conditional branch, and only an exit may branch;
* **terminal**: `brk`, `udf`, and `bl __stack_chk_fail` when the program does not define
  `__stack_chk_fail` (it does not return: assumption A7), have no successor;
* **no `PACM` hint** (`hint #39`, F2): Kraken has no instruction for it (`AArch64Asm.Decode`
  decodes `0xd50324ff` as nothing, `tests/A64PacCheckTests.lean`), so in a program it can only be
  data in code; no executable section may hold data (`execData`: raw bytes, a data word or
  nonzero zero fill), the hint word getting its own reason. So PSTATE.PACM is clear at every
  signing and authentication the trace accepts, as far as the code is concerned (A8);
* **nothing falls off** the end of a code section entry (`EntryRules.stops`), and nothing
  reaches its first directive but through a label (`EntryRules.start`);
* **labels are defined once** in the program (`PacSpec.once`), which the probe loop's back edge
  relies on.

**The check** (`pacIssues`) computes the label states by passes that join each flow into its
label as they go (`growPass`, `solve`, until nothing changes, within `fuelOf`'s bound), then the
states before every directive from them (`walk`), and reports every rule the certificate
breaks (`dirIssues`). Soundness needs nothing of the iteration: whatever states it computes, a
program without issues has them as a certificate (`entryRules_of_issues`).

**What it gives, and what it does not.** `PacSpec` is about the program's items; it is not proved
against Kraken runs (milestone 21's Q3 a). Read against hardware, a certificate says: on every
path from a callable entry, `x30` is signed by `paciasp` or `pacibsp` at the entry `sp` before any exit,
and every exit returns through, or tail-calls with, a value that `autiasp`/`autibsp` or
`retaa`/`retab` authenticated with the signing key at the entry `sp`, of the value the trace says
was signed, under these premises:
* **P1, entry**: control enters the program's code only at callable entries (calls, tail calls,
  escaped addresses), at the instruction after a call (its return), and at a recognized
  dispatch's cases from that dispatch. A callee returns with `sp` and `x29` as they were
  (AAPCS64);
* **P2, memory**: a store the trace cannot place (through a register other than `sp` and `x29`,
  or with an unknown `sp` or `x29`), and a callee, writes no cell the trace holds the signed
  value in. If one does, it is the corruption authentication detects (step 21.8b's
  `pacEpilogue_integrity`), not a value the trace accepts;
* **P3, tables**: a recognized dispatch's table words are as declared (`check`'s table check,
  `CheckedProgram.tables_ok`);
* **P4, no wrap**: `sp` moves by the amounts the trace computes, modulo nothing (the stack does
  not wrap the address space);
* **A7** (the handler does not return) and **traps are terminal**: `brk` and `udf` do not resume
  in the function;
* **A8**: PSTATE.PACM is clear at function entry and after every call; the code sets it only by
  the hint, which the check refuses. The PAuth environment's premises (A3, A6) and the
  hardware reading of step 21.8b (traps of PAuth to EL2/EL3, BTI-compatible entry to the
  authenticating instruction, GCS) are as there.

What an instruction writes is `Frame.Writes.ofInstr`, the frame code's own classification
(exhaustive over Kraken's operations), so a new operation must be classified there.

That the check passes every program `Frame.function` emits with `pacRet`
(`pacIssues_functionWith`) is not proved here: it is step 21.10b (STATUS.md);
`tests/A64PacCheckTests.lean` runs it on every frame shape.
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

/-- **The abstract state** at a point of a function entered with `sp = E` (see the module
documentation): each field known, or unknown (`none`, `other`). -/
structure St where
  /-- `E − sp`. -/
  sp : Option Int
  /-- `E − x29`. -/
  fp : Option Int
  /-- What `x30` holds. -/
  lr : Val
  /-- `s` and `k` such that the 8 bytes at `E − s` hold the return address signed with key `k`. -/
  slot : Option (Int × PACKey)
  /-- The value of `x16`. -/
  c16 : Option Nat
  /-- A register other than `x30` known to hold the authenticated return address. -/
  copy : Option XReg
  deriving DecidableEq, Repr, Inhabited

/-- The state at a callable entry: `sp = E` and `x30 = ra`. -/
def St.entry : St :=
  { sp := some 0, fp := none, lr := .entry, slot := none, c16 := none, copy := none }

/-- The flat order on a known-or-unknown value: `a ≤ b` when `b` is unknown or `b = a`. -/
def flatLe {α : Type} [DecidableEq α] (a b : Option α) : Bool := b.isNone || decide (a = b)

/-- The flat join: the common value, or unknown. -/
def flatJoin {α : Type} [DecidableEq α] (a b : Option α) : Option α := if a = b then a else none

def Val.le (a b : Val) : Bool := decide (b = .other) || decide (a = b)

def Val.join (a b : Val) : Val := if a = b then a else .other

/-- The order on states, field by field. -/
def St.le (a b : St) : Bool :=
  flatLe a.sp b.sp && flatLe a.fp b.fp && a.lr.le b.lr && flatLe a.slot b.slot &&
    flatLe a.c16 b.c16 && flatLe a.copy b.copy

/-- The join of states, field by field. -/
def St.join (a b : St) : St :=
  { sp := flatJoin a.sp b.sp, fp := flatJoin a.fp b.fp, lr := a.lr.join b.lr,
    slot := flatJoin a.slot b.slot, c16 := flatJoin a.c16 b.c16,
    copy := flatJoin a.copy b.copy }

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

/-- **The slot after a store** (see the module documentation): a store the trace places of the
signed `x30` makes its cell the slot; any other one over the slot invalidates it; a store it
cannot place changes nothing (P2). -/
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
authenticated by `autiasp`/`autibsp`, reloaded from the slot (signed with the slot's key), moved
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
    copy := copyAfter σ i w }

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

/-- The authenticated value is live: only straight-line code may follow, up to the exit. -/
def Authed : Option St → Bool
  | some σ => decide (σ.lr = .authed) || σ.copy.isSome
  | none => false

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

/-- A direct branch that is not a call: `b`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`. -/
def isJump : Instr → Bool
  | ⟨_, .B _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩ | ⟨_, .TBZ _ _ _⟩
  | ⟨_, .TBNZ _ _ _⟩ => true
  | _ => false

/-- The cases of the declared bounds-checked tables, whose table words do not make them
entries. -/
def checkedCases (t : Target) : List Kraken.Label :=
  t.jumpTables.flatMap fun d => if d.dflt.isSome then d.cases else []

/-- **The callable entries** (see the module documentation). -/
def entryLabels (t : Target) (p : Program) : List Kraken.Label :=
  let cases := checkedCases t
  (p.symbols.filterMap fun s => match s.definition with
    | some (.atLabel ..) =>
      if s.binding != .local || s.type == .function then some s.name else none
    | _ => none) ++
  (p.sections.flatMap fun s => s.items.flatMap fun
    | .kraken (.instr i) => if isJump i then [] else AArch64.instrRefs i
    | .kraken (.word _ e) => (AArch64.constRefs e).filter (!cases.contains ·)
    | _ => []) ++
  t.branchTargets

/-- The labels defined in a list of items. -/
def itemLabels (items : List Item) : List Kraken.Label :=
  items.filterMap fun
    | .kraken (.label l) => some l
    | _ => none

/-- The labels the program defines, with repetitions. -/
def allLabels (p : Program) : List Kraken.Label := p.sections.flatMap (itemLabels ·.items)

/-- The context of a program. -/
def Ctx.of (t : Target) (p : Program) : Ctx :=
  let E : Std.HashSet Kraken.Label := .ofList (entryLabels t p)
  let D : Std.HashSet Kraken.Label := .ofList (allLabels p)
  { entry := E.contains, defined := D.contains,
    failExtern := !D.contains Frame.stackChkFail,
    tables := t.jumpTables.filter (·.dflt.isSome) }

/-- The directives of a section entry's items. The other items occupy no bytes, or are data
(`execData`), which the check refuses in code. -/
def codeDirs (items : List Item) : Array Directive :=
  (items.filterMap fun
    | .kraken d => some d
    | _ => none).toArray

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

/-- Where a direct branch goes, from a section entry defining the labels `here`: to a callable
entry or a name not defined in the program, it leaves the function (`exit`); to another label of
the entry, it is an edge; anything else the trace cannot follow (`bad`). -/
inductive Dest where
  | edge (l : Kraken.Label)
  | exit
  | bad
  deriving DecidableEq, Repr

def dest (cx : Ctx) (here : Kraken.Label → Bool) : ConstExpr → Dest
  | .label l =>
    if cx.entry l then .exit else if here l then .edge l else if cx.defined l then .bad else .exit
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
  deriving DecidableEq, Repr

/-- **The kind of the instruction `i` at `ds[j]`**. -/
def kind (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (j : Nat) (i : Instr) :
    Kind :=
  match i with
  | ⟨_, .RET r⟩ => .ret (match r with
    | .low (.reg x) _ => some x
    | _ => none)
  | ⟨_, .RETA k⟩ => .retaa k
  | ⟨_, .BR _⟩ =>
    match dispatchCases cx ds j with
    | [] => .jump .exit
    | cs => .dispatch cs
  | ⟨_, .B t⟩ => .jump (dest cx here t)
  | ⟨.W64, .CBNZ r (.label l)⟩ =>
    if isX16 r && loopAt ds j l && !cx.entry l then .loop else .cond (dest cx here (.label l))
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ | ⟨_, .TBZ _ _ t⟩ | ⟨_, .TBNZ _ _ t⟩ =>
    .cond (dest cx here t)
  | ⟨_, .BL t⟩ => if t = .label Frame.stackChkFail && cx.failExtern then .stop else .call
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
  | .call => Authed σ = false ∧ le s (C (j + 1)) = true
  | .stop => True
  | .ret r => ∀ x, σ = some x → RetOk r x = true
  | .retaa k => ∀ x, σ = some x → AuthOk k x = true
  | .jump d => (Authed σ = true → d = .exit) ∧ EdgeRule H σ s d
  | .cond d => Authed σ = false ∧ EdgeRule H σ s d ∧ le s (C (j + 1)) = true
  | .loop => Authed σ = false ∧ le ((C (j - 3)).map counted) (C (j + 1)) = true
  | .dispatch cs => Authed σ = false ∧ ∀ c ∈ cs, EdgeRule H σ s (dest cx here (.label c))

/-- **The rule of the directive `ds[j]`** with the certificate: `C j` the state before `ds[j]`,
`H l` the state at the label `l`; in the context `cx`, for an entry defining the labels `here`. -/
def DirRule (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (C : Nat → Option St)
    (H : Kraken.Label → Option St) (j : Nat) : Directive → Prop
  | .label l =>
    if cx.entry l = true then TailOk (C j) = true ∧ C (j + 1) = some St.entry
    else Authed (C j) = false ∧ le (C j) (H l) = true ∧ C (j + 1) = H l
  | .instr i =>
    (∀ x, C j = some x → InstrOk i x) ∧
      KindRule cx here C H j (C j) ((C j).map (next · i)) (kind cx here ds j i)
  | .byteArray _ | .word .. => le (C j) (C (j + 1)) = true

/-- **The rules of a code section entry** with directives `ds`: nothing flows into its start,
every directive's rule holds, and nothing falls off its end. -/
structure EntryRules (cx : Ctx) (ds : Array Directive) (C : Nat → Option St)
    (H : Kraken.Label → Option St) : Prop where
  start : C 0 = none
  rules : ∀ j (h : j < ds.size), DirRule cx (hereOf ds) ds C H j ds[j]
  stops : C ds.size = none

/-- Data in a code section: raw bytes, a data word or nonzero zero fill. -/
def execData : Item → Bool
  | .kraken (.byteArray b) => b.size != 0
  | .kraken (.word ..) => true
  | .zero n => n != 0
  | _ => false

/-- **What `--pac-ret` needs of a program** (see the module documentation): no data in code,
labels defined once, and a certificate for every code section entry. -/
structure PacSpec (t : Target) (p : Program) : Prop where
  noData : ∀ s ∈ p.sections, s.name.isCode = true → ∀ it ∈ s.items, execData it = false
  once : (allLabels p).Nodup
  cert : ∀ s ∈ p.sections, s.name.isCode = true →
    ∃ C H, EntryRules (Ctx.of t p) (codeDirs s.items) C H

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

/-- The issues of a transfer (`EdgeRule`). -/
def edgeIssues (H : Kraken.Label → Option St) (σ s : Option St) : Dest → List String
  | .edge l => need (le s (H l)) s!"the trace's state at {l} does not cover a branch to it"
  | .exit => need (TailOk σ)
      "a tail call (a branch out of the function) without the authenticated return address in x30"
  | .bad => need σ.isNone
      "a branch the trace cannot follow (to another section's label that is no entry, or not \
      to a label)"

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

/-- The issues of an instruction's transfer (`KindRule`). -/
def kindIssues (cx : Ctx) (here : Kraken.Label → Bool) (C : Nat → Option St)
    (H : Kraken.Label → Option St) (j : Nat) (σ s : Option St) : Kind → List String
  | .plain => need (le s (C (j + 1))) "internal: the fallthrough state"
  | .call => need (!Authed σ) (windowMsg "a call") ++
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
  | .jump d => need (!Authed σ || d == .exit) (windowMsg "a branch inside the function") ++
      edgeIssues H σ s d
  | .cond d => need (!Authed σ) (windowMsg "a conditional branch") ++ edgeIssues H σ s d ++
      need (le s (C (j + 1))) "internal: the fallthrough state"
  | .loop => need (!Authed σ) (windowMsg "a loop") ++
      need (le ((C (j - 3)).map counted) (C (j + 1))) "internal: the loop's exit state"
  | .dispatch cs => need (!Authed σ) (windowMsg "a dispatch") ++
      cs.flatMap fun c => edgeIssues H σ s (dest cx here (.label c))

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
      need (!Authed (C j)) (windowMsg s!"the label {l}") ++
      need (le (C j) (H l)) s!"the trace's state at {l} does not cover the fallthrough to it" ++
      need (C (j + 1) == H l) "internal: the label state"
  | .instr i =>
    pointIssues i (C j) ++
    kindIssues cx here C H j (C j) ((C j).map (next · i)) (kind cx here ds j i)
  | .byteArray _ | .word .. => need (le (C j) (C (j + 1))) "internal: the state across data"

/-- The PACM hint (`hint #39`), as a data word. -/
def pacmWord : Int := 0xd50324ff

/-- The PACM hint's bytes, little-endian. -/
def pacmBytes : List UInt8 := [0xff, 0x24, 0x03, 0xd5]

/-- Raw bytes holding the PACM hint at a word boundary. -/
def hasPacm (b : ByteArray) : Bool :=
  (List.range (b.size / 4)).any fun k => (b.toList.drop (4 * k)).take 4 == pacmBytes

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
  (need (c.C 0).isNone "internal: the start state").map (.section si, ·) ++
  (need (c.C ds.size).isNone "falls off the end of the section's code").map
    (Pos.item si (s.items.length - 1), ·)

/-- Labels defined twice, with a set of the ones seen. -/
def dupLabels (seen : Std.HashSet Kraken.Label) : List Kraken.Label → List Kraken.Label
  | [] => []
  | l :: ls => if seen.contains l then l :: dupLabels seen ls else dupLabels (seen.insert l) ls

/-- **The PAC check**: no issue iff the program has `PacSpec` (`pacIssues_sound`). -/
def pacIssues (t : Target) (p : Program) : List (Pos × String) :=
  let cx := Ctx.of t p
  ((dupLabels {} (allLabels p)).map fun l => (.section 0, s!"the label {l} is defined twice")) ++
  (p.sections.zipIdx.flatMap fun (s, si) => if s.name.isCode then entryIssues cx si s else [])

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
      Bool.not_eq_true', beq_iff_eq] at h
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
    obtain ⟨hσ, hk⟩ := h
    refine ⟨fun x hx => ?_, kindRule_of_issues hk⟩
    rw [hx] at hσ
    exact instrOk_of_issues hσ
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
    (∀ it ∈ s.items, execData it = false) ∧ ∃ C H, EntryRules cx (codeDirs s.items) C H := by
  unfold entryIssues at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, need_eq_nil,
    Option.isNone_iff_eq_none, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨_, hdata⟩, hdirs⟩, h0⟩, hend⟩ := h
  refine ⟨fun it hit => ?_, (certOf cx (codeDirs s.items)).C, (certOf cx (codeDirs s.items)).H,
    ⟨h0, fun j hj => ?_, hend⟩⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hit
    have := hdata (it, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk))
    simpa using this
  · have := hdirs j (List.mem_range.mpr hj)
    rw [Array.getElem?_eq_getElem hj] at this
    simp only [List.map_eq_nil_iff] at this
    exact dirRule_of_issues this

/-- **The PAC check is sound**: a program it passes has `PacSpec`. -/
theorem pacIssues_sound {t : Target} {p : Program} (h : pacIssues t p = []) : PacSpec t p := by
  unfold pacIssues at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨hdup, hsec⟩ := h
  have key : ∀ s ∈ p.sections, s.name.isCode = true →
      (∀ it ∈ s.items, execData it = false) ∧
        ∃ C H, EntryRules (Ctx.of t p) (codeDirs s.items) C H := by
    intro s hs hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have := hsec (s, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk))
    simp only [hc, ite_true] at this
    exact entryRules_of_issues this
  exact ⟨fun s hs hc => (key s hs hc).1, (nodup_of_dupLabels hdup).1,
    fun s hs hc => (key s hs hc).2⟩

end AArch64Asm.Pac
