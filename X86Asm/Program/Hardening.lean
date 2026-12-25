/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.LandingPads
public import X86Asm.Program.CodeModel
public import X86Asm.Program.FootprintSound

/-!
# Hardening checks: shadow-stack compatibility and the stack-protector shape

**Shadow stacks** (CET SHSTK). With a shadow stack, every `call` also pushes its return address
on a second stack the program cannot write, and every `ret` faults unless the return address it
pops from `%rsp` equals the shadow stack's. The `.note.gnu.property` note declares SHSTK only
when every function in the object is *shadow-stack compatible*: it returns only to the address
its caller pushed. `shstkIssues` decides whether the bit may be set, so it is sound and
conservative: whenever it cannot establish compatibility it reports an issue. It is kept small:
a form it cannot justify simply turns the bit off (SHSTK is an opt-in optimisation). It is an
abstract interpretation of `%rsp` (`St`: the depth `d = CFA - %rsp` or a lower bound `lo`, the
frame pointer, the intact stack marks, the canary slot, a bounded register, the frame addresses
derived from `%rsp` and the frame pointer in registers and frame cells, and whether the
direction flag is clear) over each code
section (its entries concatenated in program order, as `as` does), from every function entry at
`d = 8`, with a fixed point at labels. The rules, all of them refusals when they do not hold,
are listed in `docs/ASM-x86_64.md` ("Hardening"): only the frame's own moves of `%rsp`
(`stackEffect`); `ret` and direct tail calls at `d = 8`; no store of the footprint (explicit,
`push`/`call`, `stos`/`movs`) that may overlap the return-address slot through an address the
check follows (`slotIssues`, `St.addrView`, `St.locMisses`), and no `pop` to memory, register-offset bit-string
store or store at a narrow address size (`unmodelledStore`); no write of `%rsp` at a narrow
address size; marks only from fully modelled stores; no `lea` or other derivation of a frame
address that may point into the slot and no copy of `%rsp` while it may point at it; no calls to local code labels that are not function
entries; no indirect calls (a call through a name's GOT slot, `call *f@GOTPCREL(%rip)`, counts as
a direct call to `f`) and no indirect jumps at all (so no switch tables); no reference to
a code label other than by a direct branch or call, `leaq f(%rip)`, `movq $f` (non-PIC) or
`.quad f` of a function entry `f` (`codeRefIssues`); every call forgets every mark (the callee
may write the caller's outgoing arguments); fall-through into an entry marker only at `d = 8`;
and no executed bytes, words or zeros other than the TLS general-dynamic padding. Reachability
(`Scan.live`) is tracked apart from the state: a reachable point whose facts are lost is not
treated as unreachable.

A store through an address the check does not follow (a pointer not derived from `%rsp` or the
frame pointer by a constant offset, or one plus a runtime index) and the bytes of a string store
with a runtime count past its first element are trusted: one that hits the return address is a
memory-safety bug (an overflow), which the shadow stack catches at run time by faulting at the
`ret`. `X86Asm.Program.HardeningSound` proves what the slot rules give in an accepted program
(`shstkIssues_nil_slotSafe`).

**The stack protector** (`protectorIssues`, for `--stack-protector`). The prologue must save
the guard in a frame slot (`movq %fs:0x28, %r; movq %r, m`, tracked like the depth: forgotten
when a store may hit it), and every `ret` in a code section must be preceded, after the last
label before it, by the check against that slot: `movq m, %r; xorq %fs:0x28, %r; jne L` (or
`cmpq %fs:0x28, %r`) followed only by the epilogue (`pop`, `addq $imm, %rsp`,
`leaq k(%rbp), %rsp`, `movq %rbp, %rsp`, `leave`), where `L` is a label of the same section
entry whose next instruction is `call __stack_chk_fail` (direct, through the PLT, or through the
GOT: `call *__stack_chk_fail@GOTPCREL(%rip)`, as `CodeModel.call` emits it).
`Frame.functionWith` emits exactly this for a protected frame. Jumps out of a function (tail
calls) are not checked; the frame layer emits none. The protector scan is the same scan, except
that a call keeps the marks at or above `%rsp` (it trusts the callee to write only its own stack
arguments); bytes it cannot interpret are an issue when reached and forget the guard register
and the saved canary, an unmodelled store forgets the canary, and a code label
`__stack_chk_fail` defined in the program is an ordinary function, not the failure call. It also
follows `Jump.tableChecked`'s exact dispatch (`dispatch`, `tableIndex`) into its cases, reports
every other reachable indirect jump (an indirect tail call is made as `call` + `ret`), and losing the
stack facts on a reachable path is an issue. The shadow-stack refusals that do not depend on
the state (indirect jumps and calls, unnamed or local-label call targets, unmodelled stores)
are syntactic (`syntaxIssues`), over every instruction of every code section.
-/

@[expose] public section

open VerifiedAsm
namespace X86Asm.Hardening

open Kraken.X64

/-! ## Registers and memory an instruction writes -/

/-- Every general-purpose register the instruction may write: the general-purpose registers of
its footprint (`Footprint.effects`; an 8-, 16- or 32-bit register names its whole register,
`%ah`–`%dh` name `%rax`–`%rdx`). -/
def writes (i : Instr) : List Reg64 := (Footprint.effects i).gprs

/-- `writes` is sound against Kraken's semantics (`Footprint.effects_gprs`): every state the
instruction passes on, to the next instruction or a jump target, agrees with the state before it
on every general-purpose register outside `writes i`. -/
theorem writes_sound [Kraken.Labels] [SymbolResolver] (i : Instr) (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → _root_.Effects)
    (jmp : Int64 → MachineData → _root_.Effects) (post : _root_.MachineState → Prop)
    (hn : ∀ s', Footprint.Agree (writes i) s.regs s'.regs → Footprint.Every post (next s'))
    (hj : ∀ a s', Footprint.Agree (writes i) s.regs s'.regs → Footprint.Every post (jmp a s')) :
    Footprint.Every post (i.interp s p next jmp) :=
  Footprint.effects_gprs i s p next jmp post hn hj

/-- The memory operands the instruction writes explicitly, with their sizes: the explicit
stores of its footprint (`Footprint.effects`). String stores write through `%rdi` and
`push`/`call` below `%rsp`; neither is listed (see `slotIssues`). Nor are the footprint's
dynamically addressed stores, whose operand is not the address written (`pop` to an address from
`%rsp`, and the bit-string stores with a register bit offset): `unmodelledStore` refuses every
one of them, and every `pop` to memory, wherever it is. -/
def memWrites (i : Instr) : List (AddrExpr × Nat) :=
  (Footprint.effects i).mems.filterMap fun
    | .addr _ a n => some (a, n)
    | .dynamic .. | .implicit _ => none

/-! ## The abstract state -/

/-- A stack mark: `%rsp` saved in a frame slot (`movq %rsp, m(%rbp)`), with what was known of
it. -/
structure Mark where
  /-- The slot's offset from the CFA. -/
  slot : Int
  d : Option Nat
  lo : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Where a frame cell is: at an offset from the CFA, or (at an unknown depth, after a
realignment) at an offset from the current `%rsp`. -/
inductive Loc where
  | cfa (c : Int)
  | sp (o : Int)
  deriving DecidableEq, Repr, Inhabited

/-- The location `k` bytes further. -/
def Loc.add : Loc → Int → Loc
  | .cfa c, k => .cfa (c + k)
  | .sp o, k => .sp (o + k)

/-- A value the check knows a register to hold: a frame address (at a `Loc`), or a constant (its
64-bit value, below `2 ^ 64`). -/
inductive Val where
  | frame (l : Loc)
  | const (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What the check knows of a memory operand's address (`St.addrView`): its frame location
(`loc`); that it is computed from `%rsp` or the frame pointer but not known exactly (`inexact`: an
index register, a segment or a non-constant displacement); or that the check does not follow it
(`other`: its base is neither `%rsp` nor the frame pointer, and is not a register known to hold a
frame address with the address an exact offset from it). -/
inductive View where
  | loc (l : Loc)
  | inexact
  | other
  deriving DecidableEq, Repr, Inhabited

/-- What is known of the stack at a program point (see the module documentation). -/
structure St where
  /-- `CFA - %rsp`, when known. -/
  d : Option Nat
  /-- A lower bound on `CFA - %rsp` (equal to `d` when `d` is known), when one is known. -/
  lo : Option Nat
  /-- `%rbp = CFA - 16`, with the caller's `%rbp` saved at `CFA - 16`. -/
  fp : Bool := false
  /-- The caller's `%rbp` is saved at `CFA - 16` (`pushq %rbp` at `d = 8`). -/
  rbpSaved : Bool := false
  /-- The marks known to be intact. -/
  marks : List Mark := []
  /-- A frame slot known to hold the stack-protector guard. -/
  canary : Option Loc := none
  /-- A register known to hold an unsigned value below a bound (the taken side of
  `cmpq $N, %r; jb`). -/
  bound : Option (Reg64 × Nat) := none
  /-- The registers other than `%rsp` (and `%rbp` while it is the frame pointer) known to hold a
  value: a frame address derived from `%rsp` or the frame pointer, or a constant
  (`St.derive`). -/
  vals : List (Reg64 × Val) := []
  /-- The 8-byte frame cells `CFA + c` known to hold the frame address `CFA + c'`, as `(c, c')`
  (a spilled pointer into the frame). -/
  cells : List (Int × Int) := []
  /-- The direction flag is known clear (as at a function entry and after a call, by the
  System V ABI, and after `cld`). -/
  dfClear : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- The state at a function entry. -/
def St.entry : St := { d := some 8, lo := some 8 }

/-- A known depth. -/
def St.atD (st : St) (k : Nat) : St := { st with d := some k, lo := some k }

/-- An unknown depth with lower bound `lo`. -/
def St.unknownD (st : St) (lo : Option Nat) : St := { st with d := none, lo := lo }

/-- The 8-byte cell at `CFA + c` is known to be at or above `%rsp`. -/
def St.atOrAboveSp (st : St) (c : Int) : Bool :=
  match st.d, st.lo with
  | some k, _ => -(k : Int) ≤ c
  | none, some l => -(l : Int) ≤ c
  | none, none => false

/-- The constant value of an expression. -/
def constNat (e : ConstExpr) : Option Int := (X86.constValue e).map (·.toInt)

/-- `a` is `base + k` for a constant `k`, with no index and no segment. -/
def baseDisp (a : AddrExpr) (base : Reg64) : Option Int :=
  if a.base == some (.reg base) && a.idx.isNone && a.seg.isNone then constNat a.disp else none

/-- `a` uses `base` as its base register (in any form). -/
def usesBase (a : AddrExpr) (base : Reg64) : Bool := a.base == some (.reg base)

/-- The bytes `[off, off + n)` overlap `[lo, lo + 8)`. -/
def overlaps8 (off : Int) (n : Nat) (lo : Int) : Bool := off < lo + 8 && lo < off + n

/-- The CFA offset of a frame address `a` (from `%rsp` at a known depth, or from the frame
pointer). -/
def slotCfa (st : St) (a : AddrExpr) : Option Int :=
  match st.d, baseDisp a .rsp with
  | some k, some off => some (off - k)
  | _, _ => if st.fp then (baseDisp a .rbp).map (· - 16) else none

/-- The location of a frame address: `slotCfa`, else from `%rsp` at an unknown depth. -/
def slotLoc (st : St) (a : AddrExpr) : Option Loc :=
  match slotCfa st a with
  | some c => some (.cfa c)
  | none => if st.d.isNone then (baseDisp a .rsp).map .sp else none

/-- Where `%rsp` points: `CFA - d` at a known depth, else `%rsp + 0`. -/
def St.spLoc (st : St) : Loc :=
  match st.d with
  | some k => .cfa (-(k : Int))
  | none => .sp 0

/-- What the check knows `r` holds: `%rsp` its own location, the frame pointer `CFA - 16`, any
other register its entry in `vals`. -/
def St.regVal (st : St) (r : Reg64) : Option Val :=
  if r == .rsp then some (.frame st.spLoc)
  else if r == .rbp && st.fp then some (.frame (.cfa (-16)))
  else st.vals.lookup r

/-- The frame address `r` is known to hold, if any. -/
def St.regFrame (st : St) (r : Reg64) : Option Loc :=
  match st.regVal r with
  | some (.frame l) => some l
  | _ => none

/-- `r` is `%rsp` or the frame pointer. -/
def St.isFrameReg (st : St) (r : Reg64) : Bool := r == .rsp || (r == .rbp && st.fp)

/-- What the check knows of the address `a` (see `View`). A base holding a known frame address,
with no index, no segment and a constant displacement, is located exactly. Any other form with
`%rsp` or the frame pointer as base is inexact (it may reach any frame cell). Any other form with
another base is not followed, a derived frame address included: its offset depends on data the
check does not know (an index, or a displacement it cannot evaluate), so it is an object pointer
plus a runtime offset, like an argument pointer. -/
def St.addrView (st : St) (a : AddrExpr) : View :=
  match a.base with
  | some (.reg b) =>
    let exact := a.idx.isNone && a.seg.isNone
    match st.regFrame b, constNat a.disp with
    | some l, some k => if exact then .loc (l.add k) else if st.isFrameReg b then .inexact else .other
    | some _, none => if st.isFrameReg b then .inexact else .other
    | none, _ => .other
  | _ => .other

/-- The bound on the frame offsets and sizes the check compares (`2 ^ 62`): within it, the
comparison of integers is the comparison of 64-bit addresses (nothing wraps around). -/
def offBound : Int := 2 ^ 62

/-- **The `n` bytes at `l` miss the return-address slot** `[CFA - 8, CFA)`, for every depth the
state allows: at `CFA + c` when they do not overlap it; at `%rsp + o` at a known depth `k` as at
`CFA + (o - k)`; at an unknown depth when they lie wholly below the slot for every depth at least
the lower bound (with no lower bound, never). Offsets and the size must be within `offBound`. -/
def St.locMisses (st : St) (l : Loc) (n : Nat) : Bool :=
  (n : Int) < offBound &&
  match l with
  | .cfa c => -offBound < c && c < offBound && !overlaps8 c n (-8)
  | .sp o => match st.d, st.lo with
    | some k, _ => -offBound < o - k && o - k < offBound && !overlaps8 (o - k) n (-8)
    | none, some lo => -offBound < o && o + n + 8 ≤ (lo : Int)
    | none, none => false

/-- A store of `n` bytes at `a` misses the return-address slot: located exactly and missing it
(`locMisses`), or through no frame address at all (`View.other`, the pointers the check does not
follow: see the module documentation). An inexact frame address may hit it. -/
def St.storeMisses (st : St) (a : AddrExpr) (n : Nat) : Bool :=
  match st.addrView a with
  | .loc l => st.locMisses l n
  | .inexact => false
  | .other => true

/-- A write of `n` bytes at `l` may hit the 8-byte frame cell at `cell`: two cells at the CFA
when they overlap; a write at an unknown depth unless it lies wholly below the cell for every
depth the lower bound allows (with no bound, always); two cells relative to `%rsp` when they
overlap; a cell relative to `%rsp` and one relative to the CFA always. -/
def St.locMayHit (st : St) (l : Loc) (n : Nat) : Loc → Bool
  | .cfa c => match l with
    | .cfa c' => overlaps8 c' n c
    | .sp o => match st.d, st.lo with
      | some k, _ => overlaps8 (o - k) n c
      | none, some lo => !(o + n ≤ (lo : Int) + c)
      | none, none => true
  | .sp o => match l with
    | .sp o' => overlaps8 o' n o
    | .cfa _ => true

/-- The write of `n` bytes at `a` may hit the 8-byte frame cell at `cell`: at a known location by
`locMayHit`, at an inexact frame address always. Writes through other pointers are not followed. -/
def mayHitLoc (st : St) (a : AddrExpr) (n : Nat) (cell : Loc) : Bool :=
  match st.addrView a with
  | .loc l => st.locMayHit l n cell
  | .inexact => true
  | .other => false

/-- `mayHitLoc` for the cell at `CFA + c`. -/
def mayHit (st : St) (a : AddrExpr) (n : Nat) (c : Int) : Bool := mayHitLoc st a n (.cfa c)

/-- How an instruction moves `%rsp` for the code after it: not at all (`some 0`, a `call`
included), by a known amount (the depth grows by it), or unknown (`none`). -/
def rspDelta (i : Instr) : Option Int :=
  match i with
  | .regular _ .W64 (.push _) _ => some 8
  | .regular _ .W64 (.pop _) _ => some (-8)
  | .regular _ .W64 (.sub (.reg r) (.imm e)) _ =>
    if r.base == .rsp then constNat e else if (writes i).contains .rsp then none else some 0
  | .regular _ .W64 (.add (.reg r) (.imm e)) _ =>
    if r.base == .rsp then (constNat e).map (- ·) else if (writes i).contains .rsp then none else some 0
  | .regular _ _ (.call ..) _ => some 0
  | _ => if (writes i).contains .rsp then none else some 0

/-- `%r` as a 64-bit register operand. -/
def isReg64 {w : Width} (r : Reg w) (x : Reg64) : Bool := w == .W64 && r.base == x

/-- The marks intact after a write of `n` bytes at `a`. -/
def St.dropMarks (st : St) (a : AddrExpr) (n : Nat) : List Mark :=
  st.marks.filter fun m => !mayHit st a n m.slot

/-- The cells intact after a write of `n` bytes at `a`. -/
def St.dropCells (st : St) (a : AddrExpr) (n : Nat) : List (Int × Int) :=
  st.cells.filter fun (c, _) => !mayHit st a n c

/-- The 64-bit value of `k` (below `2 ^ 64`). -/
def wrap64 (k : Int) : Nat := (k % 2 ^ 64).toNat

/-- A 64-bit value as a signed offset. -/
def toSigned (k : Nat) : Int := if k < 2 ^ 63 then k else (k : Int) - 2 ^ 64

/-- `v + w`, when the check can follow it (not two frame addresses). -/
def Val.add : Val → Val → Option Val
  | .frame l, .const k | .const k, .frame l => some (.frame (l.add (toSigned k)))
  | .const a, .const b => some (.const (wrap64 (a + b)))
  | .frame _, .frame _ => none

/-- `v - w`, when the check can follow it (a frame address minus a constant, or constants). -/
def Val.sub : Val → Val → Option Val
  | .frame l, .const k => some (.frame (l.add (-toSigned k)))
  | .const a, .const b => some (.const (wrap64 ((a : Int) - b)))
  | _, _ => none

/-- The value of a 64-bit source operand, when the check knows it. -/
def St.srcVal (st : St) : Operand .W64 → Option Val
  | .imm e => (constNat e).map (.const ∘ wrap64)
  | .regOrMem (.reg q) => st.regVal q.base
  | .regOrMem (.mem _) => none

/-- **The value an instruction leaves in the one register it writes**, when the check can follow
it (computed from the state before it): a 64-bit `lea` at a frame address located exactly
(`addrView`), a 64-bit register copy, a constant (`movq $k`, `movl $k`, `xor` of a register with
itself), a 64-bit `add` or `sub` of known values (`Val.add`, `Val.sub`), and a 64-bit load from a
frame cell known to hold a frame address (`cells`). The register written is never `%rsp` (its
moves are `frameEffect`'s). -/
def St.derive (st : St) (i : Instr) : Option (Reg64 × Val) :=
  let res : Option (Reg64 × Val) := match i with
    | .regular as .W64 (.lea r a) _ =>
      if as == Width.W64 then match st.addrView a with
        | .loc l => some (r.base, Val.frame l)
        | _ => none
      else none
    | .regular _ .W64 (.mov (.reg r) (.regOrMem (.reg q))) _ => (st.regVal q.base).map (r.base, ·)
    | .regular .W64 .W64 (.mov (.reg r) (.regOrMem (.mem a))) _ =>
      match st.addrView a with
      | .loc (.cfa c) => (st.cells.lookup c).map fun c' => (r.base, .frame (.cfa c'))
      | _ => none
    | .regular _ .W64 (.mov (.reg r) (.imm e)) _ => (constNat e).map fun k => (r.base, .const (wrap64 k))
    | .regular _ .W32 (.mov (.reg r) (.imm e)) _ =>
      (constNat e).map fun k => (r.base, .const (wrap64 k % 2 ^ 32))
    | .regular _ .W64 (.xor (.reg r) (.regOrMem (.reg q))) _
    | .regular _ .W32 (.xor (.reg r) (.regOrMem (.reg q))) _ =>
      if r == q then some (r.base, .const 0) else none
    | .regular _ .W64 (.add (.reg r) o) _ => do
      let v ← st.regVal r.base
      return (r.base, ← v.add (← st.srcVal o))
    | .regular _ .W64 (.sub (.reg r) o) _ => do
      let v ← st.regVal r.base
      return (r.base, ← v.sub (← st.srcVal o))
    | _ => none
  match res with
  | some (r, v) => if r == Reg64.rsp then none else some (r, v)
  | none => none

/-- **The bytes a string store (`stos`, `movs`) through a known frame address in `%rdi` is
checked over**: with a known count `k` (one without `rep`, the constant in `%rcx` with it), its
whole sweep, `[%rdi, %rdi + e k)` with the direction flag known clear, else the sweeps in both
directions; with an unknown count, the first element `[%rdi, %rdi + e)`, where `e` is the element
size. The rest of an unknown-count sweep is the memory-safety premise (see the module
documentation). `none` when `%rdi` holds no frame address the check knows. -/
def St.stringRange (st : St) (i : Instr) : Option (Loc × Nat) :=
  match i with
  | .regular _ w (.stos rep) _ | .regular _ w (.movs rep) _ =>
    match st.regFrame .rdi with
    | none => none
    | some l =>
      let e := w.bytes
      let count : Option Nat :=
        if rep then (match st.regVal .rcx with | some (.const k) => some k | _ => none) else some 1
      match count with
      | some k =>
        if k == 0 then some (l, e)
        else if st.dfClear then some (l, e * k)
        else some (l.add (-((e * (k - 1) : Nat) : Int)), e * (2 * k - 1))
      | none => some (l, e)
  | _ => none

/-- The effect of an instruction that writes `%rsp` (or `%rbp`) on the state: the new state, or
why it is not a frame operation. Instructions that write neither keep the depth. -/
def frameEffect (st : St) (i : Instr) : Except String St :=
  match i with
  | .regular _ .W64 op _ =>
    match op with
    | .push s =>
      let saved := st.d == some 8 && (match s with | .regOrMem (.reg r) => isReg64 r .rbp | _ => false)
      .ok { st with d := st.d.map (· + 8), lo := st.lo.map (· + 8),
                    rbpSaved := st.rbpSaved || saved }
    | .pop d =>
      let isRbp := match d with | .reg r => isReg64 r .rbp | .mem _ => false
      if (match d with | .reg r => isReg64 r .rsp | .mem _ => false) then
        .error "pop %rsp (stack switching)" else
      match st.d, st.lo with
      | some k, _ =>
        if k < 16 then .error "pops the return address" else
        let s := st.atD (k - 8)
        .ok { s with
          fp := (if isRbp then false else st.fp)
          rbpSaved := (if isRbp || k == 16 then false else st.rbpSaved) }
      | none, some l =>
        if l < 16 then .error "pops at an unknown depth that may be the return address" else
        .ok { (st.unknownD (some (l - 8))) with fp := (if isRbp then false else st.fp) }
      | none, none => .error "pops at an unknown stack depth"
    | .leave =>
      -- (The other registers, the frame cells and the direction flag are unchanged.)
      if st.fp then
        .ok { St.entry with canary := none, vals := st.vals, cells := st.cells, dfClear := st.dfClear }
      else .error "leave without a frame pointer"
    | .sub (.reg r) src =>
      if !isReg64 r .rsp then generic st i else
      match src with
      | .imm e => match constNat e with
        | some k =>
          if k ≥ 0 then .ok { st with d := st.d.map (· + k.toNat), lo := st.lo.map (· + k.toNat) }
          else addRsp st (-k).toNat
        | none => .error "subtracts a non-constant immediate from %rsp"
      | .regOrMem (.reg q) =>
        if !st.fp then .error "subtracts a register from %rsp without a frame pointer" else
        -- With `%q` known below a bound (`cmpq $N, %q; jb`), `%rsp` moves down by less than
        -- `N`; otherwise it may move anywhere.
        match st.bound with
        | some (b, _) => if isReg64 q b then .ok (st.unknownD st.lo) else .ok (st.unknownD none)
        | none => .ok (st.unknownD none)
      | .regOrMem (.mem _) => .error "subtracts memory from %rsp"
    | .add (.reg r) (.imm e) =>
      if !isReg64 r .rsp then generic st i else
      match constNat e with
      | some k => if k ≥ 0 then addRsp st k.toNat
        else .ok { st with d := st.d.map (· + (-k).toNat), lo := st.lo.map (· + (-k).toNat) }
      | none => .error "adds a non-constant immediate to %rsp"
    | .and (.reg r) (.imm _) =>
      if !isReg64 r .rsp then generic st i else
      -- `%rsp & k ≤ %rsp`: the depth grows by an unknown amount.
      if st.fp then .ok (st.unknownD st.lo) else .error "realigns %rsp without a frame pointer"
    | .lea r a =>
      if !isReg64 r .rsp then generic st i else
      match baseDisp a .rbp with
      | some k =>
        if !st.fp then .error "sets %rsp from %rbp without a frame pointer"
        else if 16 - k < 8 then .error "sets %rsp above the return address"
        else .ok (st.atD (16 - k).toNat)
      | none => .error "sets %rsp by lea other than from the frame pointer (stack switching)"
    | .mov (.reg r) src =>
      if isReg64 r .rsp then
        match src with
        | .regOrMem (.reg q) =>
          if isReg64 q .rbp && st.fp then .ok (st.atD 16)
          else .error "moves a register into %rsp (stack switching)"
        | .regOrMem (.mem a) =>
          -- A release: back to the mark saved in that slot, if it is known.
          if st.fp && (baseDisp a .rbp).isSome then
            match slotCfa st a with
            | some c => match st.marks.find? (·.slot == c) with
              | some m => .ok { st with d := m.d, lo := m.lo }
              | none => .ok (st.unknownD none)
            | none => .ok (st.unknownD none)
          else .error "loads %rsp from memory other than a frame slot (longjmp-like)"
        | .imm _ => .error "moves a constant into %rsp"
      else if isReg64 r .rbp then
        match src with
        | .regOrMem (.reg q) =>
          if isReg64 q .rsp && st.d == some 16 && st.rbpSaved then .ok { st with fp := true }
          else .ok { st with fp := false }
        | _ => .ok { st with fp := false }
      else generic st i
    | _ => generic st i
  | _ => generic st i
where
  addRsp (st : St) (k : Nat) : Except String St :=
    match st.d, st.lo with
    | some d, _ => if d < k + 8 then .error "moves %rsp above the return address"
      else .ok { (st.atD (d - k)) with rbpSaved := st.rbpSaved && d - k ≥ 16 }
    | none, some l => if l < k + 8 then .error "moves %rsp up at an unknown depth"
      else .ok { (st.unknownD (some (l - k))) with rbpSaved := st.rbpSaved && l - k ≥ 16 }
    | none, none => .error "moves %rsp up at an unknown stack depth"
  generic (st : St) (i : Instr) : Except String St :=
    let w := writes i
    if w.contains .rsp then .error "writes %rsp other than by a frame operation (stack switching)"
    else if w.contains .rbp then .ok { st with fp := false }
    else .ok st

/-- `frameEffect`, refusing every write of `%rsp` at a 32- or 16-bit address size (a `lea` or a
load whose address is truncated). -/
def stackEffect (st : St) (i : Instr) : Except String St :=
  match i with
  | .regular as _ _ _ =>
    if as != .W64 && (writes i).contains .rsp then
      .error "writes %rsp at a 32- or 16-bit address size"
    else frameEffect st i
  | _ => frameEffect st i

/-! ## Program facts -/

/-- The labels that start a function: labels of function, global or weak symbols defined at a
label. -/
def entryLabels (p : Program) : Std.HashSet Kraken.Label :=
  p.symbols.foldl (init := {}) fun m s =>
    if s.definition matches some (.atLabel ..) && (s.type == .function || s.binding != .local)
    then m.insert s.name else m

/-- The labels defined in a list of items. -/
def itemDefs (items : Array (Pos × Item)) : Std.HashSet Kraken.Label :=
  items.foldl (init := {}) fun m (_, it) => match it with
    | .kraken (.label l) => m.insert l
    | _ => m

/-- The labels defined in code sections. -/
def codeLabelSet (p : Program) : Std.HashSet Kraken.Label :=
  p.sections.foldl (init := {}) fun m s =>
    if s.name.isCode then s.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => m.insert l
      | _ => m
    else m

/-- The code sections as `as` assembles them: the entries with one name concatenated in program
order (each item with its original position), in the order the names first appear. -/
def codeGroups (p : Program) : List (Array (Pos × Item)) :=
  -- Each name's entries as a reversed list of section indices, flattened once at the end (no
  -- array is copied while another reference to it is live).
  let (order, groups) := p.sections.zipIdx.foldl
    (init := ((#[] : Array String), ({} : Std.HashMap String (List Nat))))
    fun (order, groups) (s, si) =>
      if !s.name.isCode then (order, groups) else
      let n := s.name.name
      match groups.get? n with
      | some l => (order, groups.insert n (si :: l))
      | none => (order.push n, groups.insert n [si])
  let secs := p.sections.toArray
  order.toList.map fun n =>
    (groups.getD n []).reverse.foldl (init := #[]) fun acc si =>
      match secs[si]? with
      | some s => s.items.zipIdx.foldl (init := acc) fun acc (it, ii) =>
          acc.push (Pos.item si ii, it)
      | none => acc

/-! ## Jump tables

The shadow-stack scan follows no indirect jump. The protector scan follows exactly
`Jump.tableChecked`'s dispatch, instruction for instruction: the bounds check `cmpq $n, %idx; jae dflt`, then `jmp *T(,%idx,8)` (absolute form)
or `leaq T(%rip), %tmp; movslq (%tmp,%idx,4), %idx; leaq (%tmp,%idx), %idx; jmp *%idx`
(relative form), consecutive, with `n` entries of the matching form right after the label `T`
in `.rodata` (comments, which add no bytes, may come between them), and `T` defined once in the program. The bounds check makes the `n` entries the
only ones read, and `.rodata` is not writable, so the cases are exactly the targets. -/

/-- `cmpq $n, %idx`. -/
def tcCmp (idx : Reg64) (n : Nat) : Instr :=
  .regular .W64 .W64 (.cmp (.reg (.low idx .W64)) (.imm (.int64 (.ofNat n)))) false

/-- `jae dflt`. -/
def tcJae (dflt : Kraken.Label) : Instr := .regular .W64 .W64 (.jcc .nc dflt) false

/-- `jmp *T(,%idx,8)`, with or without `notrack`. -/
def tcAbsJmp (jt : Kraken.Label) (idx : Reg64) (nt : Bool) : Instr :=
  .regular .W64 .W64 (.jmp (.mem ⟨none, some ⟨idx, .W64⟩, .label jt, none⟩) nt) false

/-- `leaq T(%rip), %tmp`. -/
def tcRipLea (jt : Kraken.Label) (tmp : Reg64) : Instr :=
  .regular .W64 .W64 (.lea (.low tmp .W64)
    ⟨some .rip, none, .sub (.label jt) .after_current_instruction, none⟩) false

/-- `movslq (%tmp,%idx,4), %idx`. -/
def tcLoad (idx tmp : Reg64) : Instr :=
  .regular .W64 .W64 (.movsx (w' := .W32) (.reg (.low idx .W64))
    (.mem ⟨some (.reg tmp), some ⟨idx, .W32⟩, .int64 0, none⟩)) false

/-- `leaq (%tmp,%idx), %idx`. -/
def tcAdd (idx tmp : Reg64) : Instr :=
  .regular .W64 .W64 (.lea (.low idx .W64) ⟨some (.reg tmp), some ⟨idx, .W8⟩, .int64 0, none⟩) false

/-- `jmp *%idx`, with or without `notrack`. -/
def tcRegJmp (idx : Reg64) (nt : Bool) : Instr :=
  .regular .W64 .W64 (.jmp (.reg (.low idx .W64)) nt) false

/-- The bounds check `cmpq $n, %idx; jae dflt` (`c`, `j`) for the index `idx`: `n`. -/
def boundsCheck (idx : Reg64) (j c : Instr) : Option Nat :=
  match j, c with
  | .regular _ _ (.jcc .nc dflt) _, .regular _ _ (.cmp _ (.imm e)) _ =>
    match constNat e with
    | some n => if n ≥ 0 && j == tcJae dflt && c == tcCmp idx n.toNat then some n.toNat else none
    | none => none
  | _, _ => none

/-- The dispatch ending in the indirect jump `i`, with `recent` the instructions right before
it (nearest first, no other item in between): the table label, whether the form is absolute,
and the bound `n`. -/
def dispatch (i : Instr) (recent : List Instr) : Option (Kraken.Label × Bool × Nat) :=
  match i, recent with
  | .regular _ _ (.jmp (.mem a) nt) _, j :: c :: _ =>
    match a.idx, a.disp with
    | some ⟨idx, _⟩, .label jt =>
      if idx != .rsp && i == tcAbsJmp jt idx nt then
        (boundsCheck idx j c).map (jt, true, ·)
      else none
    | _, _ => none
  | .regular _ _ (.jmp (.reg r) nt) _, a :: l :: e :: j :: c :: _ =>
    match r.base, e with
    | idx, .regular _ _ (.lea t ea) _ =>
      match t.base, ea.disp with
      | tmp, .sub (.label jt) _ =>
        if idx != .rsp && tmp != .rsp && tmp != idx && i == tcRegJmp idx nt &&
          a == tcAdd idx tmp && l == tcLoad idx tmp && e == tcRipLea jt tmp then
          (boundsCheck idx j c).map (jt, false, ·)
        else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- The case label of entry `k` of a table: `.quad c` (absolute) or `.long c + 4k - .`
(relative), exactly as `Jump.table` emits them. -/
def tableEntry (abs : Bool) (k : Nat) : Item → Option Kraken.Label
  | .kraken (.word 8 (.label c)) => if abs then some c else none
  | .kraken (.word 4 e@(.sub (.add (.label c) _) .before_current_instruction)) =>
    if !abs && (show ConstExpr from e) == .sub (.add (.label c) (.int64 (.ofNat (4 * k))))
        .before_current_instruction
    then some c else none
  | _ => none

/-- The tables: for each label defined exactly once in the program, in `.rodata`, the entries
of each form right after it (possibly none; comments in between are skipped). One pass over
the program. -/
def tableIndex (p : Program) : Std.HashMap Kraken.Label (List Kraken.Label × List Kraken.Label) :=
  let count : Std.HashMap Kraken.Label Nat := p.sections.foldl (init := {}) fun m s =>
    s.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => m.insert l (m.getD l 0 + 1)
      | _ => m
  p.sections.foldl (init := {}) fun m s =>
    if s.name != .rodata then m else
    let rec go (m : Std.HashMap Kraken.Label (List Kraken.Label × List Kraken.Label)) :
        List Item → Std.HashMap Kraken.Label (List Kraken.Label × List Kraken.Label)
      | [] => m
      | .kraken (.label l) :: rest =>
        let m := if count.getD l 0 == 1 then m.insert l (run true 0 rest, run false 0 rest) else m
        go m rest
      | _ :: rest => go m rest
    go m s.items
where
  /-- The entries of one form from entry `k` on; comments between them are skipped (they add no
  bytes, so the next entry is still at `T + 4k` or `T + 8k`). -/
  run (abs : Bool) (k : Nat) : List Item → List Kraken.Label
    | .comment _ :: rest => run abs k rest
    | it :: rest => match tableEntry abs k it with
      | some c => c :: run abs (k + 1) rest
      | none => []
    | [] => []

/-- **Comments do not change a table's entries**: reading them with every comment removed gives
the same cases. -/
theorem tableIndex.run_filter_not_isComment (abs : Bool) (k : Nat) (items : List Item) :
    tableIndex.run abs k (items.filter (!·.isComment)) = tableIndex.run abs k items := by
  induction items generalizing k with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | comment t =>
      rw [List.filter_cons_of_neg (by simp [Item.isComment]), ih]
      simp only [tableIndex.run]
    | _ =>
      rw [List.filter_cons_of_pos (by simp [Item.isComment])]
      simp only [tableIndex.run]
      split <;> simp [ih]

/-! ## Calls -/

/-- The label of a direct call or jump target (`l`, `l@PLT`). -/
def relTarget : ConstExpr → Option Kraken.Label
  | .sub (.label l) .after_current_instruction | .label l
  | .sub (.sym .plt l) .after_current_instruction | .sym .plt l => some l
  | _ => none

/-- The function a call through its GOT slot names: `call *l@GOTPCREL(%rip)` at the 64-bit
address size `as` (the form `CodeModel.call` emits for a preemptible or nullable name in every
code model). Its target is `l`'s binding, as for `call l@PLT` (whose PLT entry jumps through
the same slot), so the checks treat it as a direct call to `l`. At a 32-bit address size
(`call *l@GOTPCREL(%eip)`, the same `.rip` base in Kraken) the slot's address is truncated, so
the call need not reach `l`: it is an unknown indirect call. -/
def gotCallTarget (as : Width) : AddrExpr → Option Kraken.Label
  | { base := some .rip, idx := none, seg := none,
      disp := .sub (.sym .got l) .after_current_instruction } => if as == .W64 then some l else none
  | _ => none

/-- The function a call at address size `as` names: direct (`l`, `l@PLT`, `relTarget`) or
through the GOT (`gotCallTarget`). `none` for an indirect call or an unnamed address. -/
def callTarget (as : Width) : RelRegOrMem → Option Kraken.Label
  | .rel e => relTarget e
  | .mem a => gotCallTarget as a
  | _ => none

/-- The direct branch target of an instruction: `(label, conditional)`. -/
def branchTarget : Instr → Option (Kraken.Label × Bool)
  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => some (l, true)
  | .regular _ _ (.jmp (.rel e) _) _ => (relTarget e).map (·, false)
  | _ => none

/-- The stack-protector failure handler, the runtime's `__stack_chk_fail`, which does not
return. -/
def stackChkFail : Kraken.Label := "__stack_chk_fail"

/-- The join of two states reaching the same point, field by field (the facts both have); `none`
when they conflict (a different frame-pointer state, or different depths without a frame
pointer). A value relative to `%rsp` that both have holds after the join, whatever `%rsp` is. -/
def join (a b : St) : Option St :=
  if a.fp != b.fp || a.rbpSaved != b.rbpSaved then none
  else if a.d != b.d && !a.fp then none
  else some {
    d := if a.d == b.d then a.d else none
    lo := match a.lo, b.lo with | some x, some y => some (min x y) | _, _ => none
    fp := a.fp, rbpSaved := a.rbpSaved
    marks := a.marks.filter (b.marks.contains ·)
    canary := if a.canary == b.canary then a.canary else none
    bound := if a.bound == b.bound then a.bound else none
    vals := a.vals.filter (b.vals.contains ·)
    cells := a.cells.filter (b.cells.contains ·)
    dfClear := a.dfClear && b.dfClear }

/-- A label's incoming state: `none` while nothing is known, `some none` on a conflict. -/
abbrev In := Option (Option St)

def joinIn (x : In) (s : St) : In :=
  match x with
  | none => some (some s)
  | some none => some none
  | some (some t) => some (join t s)

/-! ## The stack-protector shape -/

/-- An epilogue instruction between the canary check and `ret`. -/
def epilogueInstr : Instr → Bool
  | .regular _ .W64 (.pop (.reg _)) _ | .regular _ .W64 .leave _ => true
  | .regular _ .W64 (.add (.reg r) (.imm _)) _ => isReg64 r .rsp
  | .regular _ .W64 (.lea r a) _ => isReg64 r .rsp && (baseDisp a .rbp).isSome
  | .regular _ .W64 (.mov (.reg r) (.regOrMem (.reg q))) _ => isReg64 r .rsp && isReg64 q .rbp
  | _ => false

/-- `a` is the guard, `%fs:0x28`. -/
def isGuard (a : AddrExpr) : Bool :=
  a.seg == some .fs && a.base.isNone && a.idx.isNone && constNat a.disp == some 0x28

/-- The comparison with the guard: `xorq %fs:0x28, %r` or `cmpq %fs:0x28, %r`, giving `r`. -/
def guardCompare : Instr → Option Reg64
  | .regular .W64 .W64 (.xor (.reg r) (.regOrMem (.mem a))) _ => if isGuard a then some r.base else none
  | .regular .W64 .W64 (.cmp (.reg r) (.regOrMem (.mem a))) _ => if isGuard a then some r.base else none
  | _ => none

/-- A call to the runtime's `__stack_chk_fail`, direct, through the PLT or through the GOT
(`localFail`: the program defines a code label of that name, which is then an ordinary
function). -/
def isFailCall (localFail : Bool) : Instr → Bool
  | .regular as _ (.call t _) _ => !localFail && callTarget as t == some stackChkFail
  | _ => false

/-- The labels of a code section whose next instruction is a call to `__stack_chk_fail`. -/
def failLabels (localFail : Bool) (items : Array (Pos × Item)) :
    Std.HashSet Kraken.Label :=
  let (_, out) := items.foldr (init := (false, ({} : Std.HashSet Kraken.Label)))
    fun (_, it) (nextFail, out) => match it with
      | .kraken (.label l) => (nextFail, if nextFail then out.insert l else out)
      | .kraken (.instr i) => (isFailCall localFail i, out)
      | it => if it.zeroSize then (nextFail, out) else (false, out)
  out

/-! ## The scan -/

/-- The facts about the whole program a section scan uses. -/
structure Ctx where
  entries : Std.HashSet Kraken.Label
  code : Std.HashSet Kraken.Label
  tables : Std.HashMap Kraken.Label (List Kraken.Label × List Kraken.Label)
  /-- The program defines a code label `__stack_chk_fail` (so calls to it may return). -/
  localFail : Bool
  /-- The protector scan: marks survive calls (it trusts a callee to write only its own stack
  arguments, never a mark), and `Jump.tableChecked`'s dispatches are followed into their cases.
  The shadow-stack scan trusts neither. -/
  prot : Bool := false

/-- Where the canary check before a `ret` has got to (after the last label). -/
inductive Chk where
  | none
  | loaded (r : Reg64)
  | compared
  | checked
  deriving DecidableEq, Inhabited

/-- One pass's state over a code section. -/
structure Scan where
  cur : Option St := none
  /-- The joined states of the jumps to each label (this pass). -/
  jumps : Std.HashMap Kraken.Label In := {}
  /-- The instructions right before this one, nearest first (at most five; cleared by every
  item that is not an instruction). -/
  recent : List Instr := []
  /-- `movq %fs:0x28, %r` was the previous instruction. -/
  guardReg : Option Reg64 := none
  /-- The previous instruction was `cmpq $N, %r` (`r`, `N`). -/
  cmp : Option (Reg64 × Nat) := none
  chk : Chk := .none
  /-- This point may be reached: by falling through from reachable code, from a function entry,
  or by a jump the scan follows. Independent of `cur`: on a reachable path, `cur = none` means
  the scan lost the stack facts (an issue), not that the point is unreachable. -/
  live : Bool := false
  issues : Array (Pos × String) := #[]
  prot : Array (Pos × String) := #[]

/-- Record a jump with state `st` to `l`. -/
def Scan.jumpTo (sc : Scan) (l : Kraken.Label) (st : St) : Scan :=
  { sc with jumps := sc.jumps.insert l (joinIn (sc.jumps.getD l none) st) }

/-- Record a jump to `l` from a reachable point whose stack facts are lost: `l` is reachable,
with no state (`some none`, like a conflict). -/
def Scan.jumpLost (sc : Scan) (l : Kraken.Label) : Scan :=
  { sc with jumps := sc.jumps.insert l (some none) }

/-- `%rsp` may point at the return-address slot (`d = 8`, or an unknown depth not known to be
above 8). -/
def St.mayBeAtSlot (st : St) : Bool :=
  st.d == some 8 || (st.d.isNone && !(st.lo.any (· > 8)))

/-- The instruction reads `%rsp` as a value (other than as an address base): `mov %rsp, x`,
`push %rsp`, `xchg`/`xadd` with `%rsp` as the source, and the vector operations with a
general-register source: `movq %rsp, %xmm` (`movIn`, `vmovIn`) and `cvtsi2sdq`/`cvtsi2ssq
%rsp, %xmm` (a stack address is exact in a double). A memory source based on `%rsp` is a load,
not a copy. Every other vector operation reads only vector registers and memory (listed in
full, so that a new Kraken operation must be classified here). -/
def copiesRsp : Instr → Bool
  | .regular _ .W64 (.mov _ (.regOrMem (.reg q))) _ | .regular _ .W64 (.push (.regOrMem (.reg q))) _
  | .regular _ .W64 (.xchg _ q) _ | .regular _ .W64 (.xadd _ q) _ => isReg64 q .rsp
  | .regular .. => false
  | .avx _ _ op => match op with
    | .movIn _ _ (.reg q) | .vmovIn _ _ (.reg q) | .cvtsi2ss _ _ (.reg q)
    | .cvtsi2sd _ _ (.reg q) => isReg64 q .rsp
    | .movIn .. | .vmovIn .. | .cvtsi2ss .. | .cvtsi2sd .. => false
    | .movups .. | .vmovups .. | .movaps .. | .vmovaps .. | .movapd .. | .vmovdqa .. | .subps ..
    | .addps .. | .andps .. | .andpd .. | .andnps .. | .andnpd .. | .orps .. | .orpd ..
    | .xorps .. | .xorpd .. | .movdqu .. | .movdqa .. | .paddd .. | .pand .. | .pandn ..
    | .por .. | .pxor .. | .pshufb .. | .pshufd .. | .palignr .. | .pblendw .. | .movOut ..
    | .vmovOut .. | .movq .. | .movss .. | .movsd .. | .addss .. | .addsd .. | .subss ..
    | .subsd .. | .mulss .. | .mulsd .. | .divss .. | .divsd .. | .sqrtss .. | .sqrtsd ..
    | .minss .. | .minsd .. | .maxss .. | .maxsd .. | .cvtss2sd .. | .cvtsd2ss .. | .ucomiss ..
    | .ucomisd .. | .comiss .. | .comisd .. | .cvttss2si .. | .cvttsd2si .. | .vmovdqu ..
    | .vmovq .. | .vzeroupper .. | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 ..
    | .vmovdqu32 .. | .vmovdqa32 .. | .vpaddd .. | .vprord .. | .vpsrld .. | .vpternlogd ..
    | .vfmadd132ss .. | .vfmadd132sd .. | .vfmadd213ss .. | .vfmadd213sd ..
    | .vfmadd231ss .. | .vfmadd231sd .. | .vfmsub132ss .. | .vfmsub132sd ..
    | .vfmsub213ss .. | .vfmsub213sd .. | .vfmsub231ss .. | .vfmsub231sd ..
    | .vfnmadd132ss .. | .vfnmadd132sd .. | .vfnmadd213ss .. | .vfnmadd213sd ..
    | .vfnmadd231ss .. | .vfnmadd231sd .. | .vfnmsub132ss .. | .vfnmsub132sd ..
    | .vfnmsub213ss .. | .vfnmsub213sd .. | .vfnmsub231ss .. | .vfnmsub231sd ..
    | .vpshufb .. | .vshufps .. | .vpermi2q .. | .vpermi2d .. | .vinserti64x4 .. => false

/-- A store the scan does not model: `pop` to memory, every dynamically addressed store of the
footprint (`Footprint.MemWrite.dynamic`: the bit-string stores, `bts`, `btr` and `btc`, to
memory with a register bit offset, which may reach any address), or a store at a 32- or 16-bit
address size (an explicit destination, or the implicit one of `stos` and `movs`). -/
def unmodelledStore (i : Instr) : Option String :=
  let dynamic := (Footprint.effects i).mems.findSome? fun
    | .dynamic _ _ what => some what
    | .addr .. | .implicit _ => none
  match i, dynamic with
  | .regular _ _ (.pop (.mem _)) _, _ => some "pops to memory"
  | _, some what => some s!"a dynamically addressed store ({what}): it may write any address"
  | .regular as _ (.stos _) _, _ | .regular as _ (.movs _) _, _ =>
    -- The implicit destination `(%edi)` (`memWrites` lists only explicit ones), `rep` or not.
    if as != .W64 then some "a string store at a 32- or 16-bit address size" else none
  | .regular as _ _ _, _ | .avx as _ _, _ =>
    if as != .W64 && !(memWrites i).isEmpty then some "a store at a 32- or 16-bit address size"
    else none

/-- Every explicit store of the footprint is in `memWrites`. -/
theorem mem_memWrites {i : Instr} {aw : Width} {a : AddrExpr} {n : Nat}
    (h : Footprint.MemWrite.addr aw a n ∈ (Footprint.effects i).mems) : (a, n) ∈ memWrites i := by
  simp only [memWrites, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-- Every dynamically addressed store of the footprint is refused (`unmodelledStore`): with
`mem_memWrites`, every store of the footprint but the implicit ones (`push`, `call`, `movs`,
`stos`, which `slotIssues` treats itself) is seen by the check. -/
theorem unmodelledStore_of_dynamic {i : Instr} {aw : Width} {a : AddrExpr} {what : String}
    (h : Footprint.MemWrite.dynamic aw a what ∈ (Footprint.effects i).mems) :
    (unmodelledStore i).isSome := by
  obtain ⟨w, hw⟩ : ∃ w, (Footprint.effects i).mems.findSome? (fun
      | .dynamic _ _ what => some what
      | .addr .. | .implicit _ => none) = some w := by
    rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
    exact ⟨_, h, rfl⟩
  unfold unmodelledStore
  simp only [hw]
  split <;> simp_all

/-- The protector issue of a jump whose targets the scan does not follow. -/
def untrackedJump (w : String) : String :=
  s!"{w}: the stack-protector check does not follow it (make an indirect tail call an \
    ordinary call, then the canary check, the epilogue and ret)"

/-- A jump the scan follows only as a recognised dispatch, if any: an indirect jump, or a
relative jump to an unnamed address. -/
def untrackedJumpKind : Instr → Option String
  | .regular _ _ (.jmp (.rel e) _) _ =>
    if (relTarget e).isSome then none else some "a relative jump to an unnamed address"
  | .regular _ _ (.jmp _ _) _ => some "an indirect jump"
  | _ => none

/-- An instruction that pushes (`push`, `call`): an implicit 8-byte store just below `%rsp`. -/
def pushes (i : Instr) : Bool :=
  (i matches .regular _ _ (.push _) _) || (i matches .regular _ _ (.call ..) _)

/-- The issue of an address that may be in the return-address slot. -/
def takesSlot : String := "takes an address that may be in the return-address slot"

/-- **The refusals about the return-address slot** of the instruction `i` at the state `st`
(`docs/ASM-x86_64.md`, "Hardening", rules 3 and 5), every store first:
* a `push` or `call` whose 8 bytes below `%rsp` may hit the slot (at no known lower bound on the
  depth);
* an explicit store (`memWrites`) that may hit it (`St.storeMisses`: located exactly and
  overlapping it, or at an inexact frame address);
* a string store whose checked bytes (`St.stringRange`) may hit it;
* a copy of `%rsp` while it may point at the slot (`copiesRsp`);
* a 64-bit `lea` from a frame address that may be in the slot, inexact or at a narrow address
  size, and any other value the check derives (`St.derive`) that may be in the slot: so no
  address of the slot is ever taken, by any route the check follows.

The scan reports them (`scanPass`, with the stores the footprint reports:
`slotIssues_nil_slotSafe`). -/
def slotIssues (st : St) (i : Instr) : List String :=
  let push := if pushes i && !st.locMisses (st.spLoc.add (-8)) 8 then
      ["pushes at an unknown stack depth"] else []
  let store := if (memWrites i).any (fun (a, n) => !st.storeMisses a n) then
      ["writes the return-address slot, or may (a frame address at an unknown depth)"] else []
  let str := match st.stringRange i with
    | some (l, n) => if st.locMisses l n then []
      else ["a string store through %rdi may write the return-address slot"]
    | none => []
  let copy := if copiesRsp i && st.mayBeAtSlot then
      ["copies %rsp while it may point at the return address"] else []
  let lea := match i with
    | .regular as .W64 (.lea r a) _ =>
      if isReg64 r .rsp then [] else
      match st.addrView a with
      | .other => []
      | .loc l => if as == .W64 && st.locMisses l 1 then [] else [takesSlot]
      | .inexact => [takesSlot]
    | _ => []
  let derived := if copiesRsp i || (i matches .regular _ _ (.lea ..) _) then [] else
    match st.derive i with
    | some (_, .frame l) => if st.locMisses l 1 then []
      else ["derives a pointer that may be into the return-address slot"]
    | _ => []
  push ++ store ++ str ++ copy ++ lea ++ derived

/-- The caller-saved general-purpose registers (System V ABI): a call may leave anything in
them. -/
def callerSaved : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- One instruction at a known state `st` (shadow-stack part; the protector automaton is
`protStep`). The refusals about the return-address slot are `slotIssues`, which `scanPass`
reports. -/
def shstkStep (cx : Ctx) (defs : Std.HashSet Kraken.Label) (pos : Pos) (sc : Scan) (st : St)
    (i : Instr) : Scan :=
  let err (sc : Scan) (w : String) : Scan := { sc with issues := sc.issues.push (pos, w) }
  -- An issue of both scans (the protector scan loses track of a reachable edge).
  let lost (sc : Scan) (w : String) : Scan :=
    { (err sc w) with prot := sc.prot.push (pos, w) }
  -- A jump whose targets the scan does not follow: a protector issue, with no exception (an
  -- indirect tail call is made as `call` + `ret`). The shadow-stack issue is syntactic
  -- (`syntaxIssues`).
  let untracked (sc : Scan) (w : String) : Scan :=
    if cx.prot then { sc with prot := sc.prot.push (pos, untrackedJump w) } else sc
  let local_ (l : Kraken.Label) := defs.contains l && !cx.entries.contains l
  let isCall := i matches .regular _ _ (.call ..) _
  let pushes := pushes i
  -- (Unmodelled stores are refused syntactically: `syntaxIssues`.)
  -- An unmodelled store may have hit any mark, cell or the canary.
  let st := if (unmodelledStore i).isSome then { st with marks := [], cells := [], canary := none }
    else st
  -- A string store through a frame address forgets the cells it may hit: with an unknown count,
  -- every cell (the marks and the canary are kept: see the module documentation).
  let st := match st.stringRange i with
    | some (l, n) =>
      let known := match i with
        | .regular _ _ (.stos true) _ | .regular _ _ (.movs true) _ =>
          match st.regVal .rcx with
          | some (.const _) => true
          | _ => false
        | _ => true
      if known then { st with cells := st.cells.filter fun (c, _) => !st.locMayHit l n (.cfa c) }
      else { st with cells := [] }
    | none => st
  -- Explicit stores: the marks, cells and canary they may hit are forgotten.
  let ws := memWrites i
  let st := ws.foldl (init := st) fun st (a, n) =>
    { st with marks := st.dropMarks a n, cells := st.dropCells a n,
              canary := match st.canary with
                | some c => if mayHitLoc st a n c then none else some c
                | none => none }
  -- A push writes below `%rsp`: only cells known to be at or above `%rsp` survive. A call may
  -- also write the caller's outgoing stack arguments, at and above `%rsp`, so it forgets every
  -- mark and cell (the canary slot is kept: an overwrite is what the canary check detects).
  let keepCanary (st : St) := match st.canary with
    | some (.cfa c) => if st.atOrAboveSp c then some (.cfa c) else none
    | some (.sp o) => if 0 ≤ o then some (.sp o) else none
    | none => none
  let st := if isCall && !cx.prot then { st with marks := [], cells := [], canary := keepCanary st }
    else if isCall then { st with cells := [], canary := keepCanary st }
    else if pushes then
      { st with marks := st.marks.filter (st.atOrAboveSp ·.slot),
                cells := st.cells.filter (st.atOrAboveSp ·.1), canary := keepCanary st }
    else st
  match i with
  | .regular _ _ .ret _ =>
    let sc := if st.d == some 8 then sc else err sc "ret with the return address not at %rsp"
    { sc with cur := none }
  | .regular as _ (.call t _) _ =>
    -- The callee may leave anything in the caller-saved registers, and returns with the
    -- direction flag clear (System V ABI).
    let st := { st with bound := none, dfClear := true,
                        vals := st.vals.filter (!callerSaved.contains ·.1) }
    -- (Calls to unnamed addresses, to local non-entry labels and indirect calls are refused
    -- syntactically for the shadow stack: `syntaxIssues`.) The protector scan does not follow
    -- a call into local code that is not a function entry, which would run the code there at
    -- another stack state (and may reach a `ret` whose check this scan credits): an issue,
    -- like a call to an unnamed address (which may be such a call).
    let callee := callTarget as t
    let intoLocal := match callee with
      | some l => cx.code.contains l && !cx.entries.contains l
      | none => t matches .rel _
    let sc := if cx.prot && intoLocal then
        { sc with prot := sc.prot.push (pos, "a call into local code that is not a function \
          entry, or to an unnamed address (the protector scan does not follow it)") }
      else sc
    match callee with
    | some l =>
      if l == stackChkFail && !cx.localFail then { sc with cur := none }
      else { sc with cur := some st }
    | none => { sc with cur := some st }
  | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.jcc ..) _ | .regular _ _ (.jrcxz _) _ =>
    match branchTarget i with
    | some (l, cond) =>
      let stJ := match i, sc.cmp with
        | .regular _ _ (.jcc .c _) _, some (r, n) => { st with bound := some (r, n) }
        | _, _ => st
      let sc :=
        if local_ l then sc.jumpTo l stJ
        else if cx.entries.contains l || !cx.code.contains l then
          if st.d == some 8 then sc
          else err sc s!"jumps to {repr l} (a tail call) with the return address not at %rsp"
        else err sc s!"jumps to {repr l}, a label of another section"
      if cond then { sc with cur := some st } else { sc with cur := none }
    | none => untracked { sc with cur := none } "a relative jump to an unnamed address"
  | .regular _ _ (.jmp _ _) _ =>
    -- The shadow-stack scan follows no indirect jump: a switch table turns SHSTK off. The
    -- protector scan follows `Jump.tableChecked`'s dispatch into its cases with this state.
    -- (The shadow-stack refusal of every indirect jump is syntactic: `syntaxIssues`.)
    if !cx.prot then { sc with cur := none } else
    match dispatch i sc.recent with
    | some (jt, abs, n) =>
      match cx.tables.get? jt with
      | some (ca, cr) =>
        let cases := if abs then ca else cr
        if cases.length < n || n == 0 then
          lost { sc with cur := none } s!"a jump-table dispatch through {repr jt} with fewer \
            than {n} entries of its form"
        else
          let sc := (cases.take n).foldl (init := sc) fun sc c =>
            if local_ c then sc.jumpTo c st
            else lost sc s!"a jump-table case {repr c} outside this section or at a function \
              entry"
          { sc with cur := none }
      | none => lost { sc with cur := none } s!"a jump-table dispatch through {repr jt}, which \
          is not a label defined once in .rodata"
    | none => untracked { sc with cur := none } "an indirect jump other than a \
        Jump.tableChecked dispatch"
  | _ =>
    match stackEffect st i with
    | .error w => err { sc with cur := none } w
    | .ok st' =>
      -- A mark or cell whose slot the move of `%rsp` left below `%rsp` is dropped: the slot is
      -- no longer in the live frame (a signal frame may overwrite it), so a release from it
      -- would restore a stale depth.
      let st' := { st' with marks := st'.marks.filter (st'.atOrAboveSp ·.slot),
                            cells := st'.cells.filter (st'.atOrAboveSp ·.1) }
      -- Marks and cells; facts about registers the instruction writes are dropped.
      let st' := match i with
        | .regular .W64 .W64 (.mov (.mem a) (.regOrMem (.reg r))) _ =>
          -- Only a fully modelled store: 64-bit address size, base `%rsp` at a known depth or
          -- the frame pointer, no index, no segment (`slotCfa`), into a slot known to be at or
          -- above `%rsp` (one below it is outside the live frame: a signal frame may overwrite
          -- it before the release).
          let st' := if isReg64 r .rsp then match slotCfa st a with
            | some c =>
              if st'.atOrAboveSp c then
                { st' with marks := ⟨c, st.d, st.lo⟩ :: st'.marks.filter (·.slot != c) }
              else { st' with marks := st'.marks.filter (·.slot != c) }
            | none => st'
          else st'
          -- A frame address stored in a frame cell located from the CFA, at or above `%rsp`.
          match st.addrView a, st.regFrame r.base with
          | .loc (.cfa c), some (.cfa c') =>
            if st'.atOrAboveSp c then { st' with cells := (c, c') :: st'.cells } else st'
          | _, _ => st'
        | _ => st'
      -- A canary located from `%rsp` follows `%rsp`, and so does a value relative to it; with a
      -- known depth they are located from the CFA.
      let follow (l : Loc) : Option Loc := match l with
        | .sp o => match rspDelta i, st'.d with
          | some δ, some k => some (.cfa (o + δ - k))
          | some δ, none => some (.sp (o + δ))
          | none, _ => none
        | .cfa c => some (.cfa c)
      let st' := match st'.canary with
        | some (.sp o) => { st' with canary := follow (.sp o) }
        | _ => st'
      let w := writes i
      let st' := match st'.bound with
        | some (r, _) => if w.contains r then { st' with bound := none } else st'
        | none => st'
      -- Values: those relative to `%rsp` follow it; those of written registers are dropped, and
      -- the derived one (`St.derive`, from the state before the instruction) is added. The
      -- frame pointer is never in `vals`.
      let vals := st'.vals.filterMap fun (r, v) =>
        if w.contains r then none
        else match v with
          | .frame l => (follow l).map fun l => (r, .frame l)
          | .const k => some (r, .const k)
      let vals := match st.derive i with
        | some (r, v) => (r, v) :: vals
        | none => vals
      let vals := if st'.fp then vals.filter (·.1 != .rbp) else vals
      -- The direction flag: `cld` clears it, `std` sets it.
      let dfClear := match (Footprint.effects i).df with
        | some b => !b
        | none => st'.dfClear
      { sc with cur := some { st' with vals, dfClear } }

/-- One instruction of the protector automaton, at state `st` (if known). -/
def protStep (fails : Std.HashSet Kraken.Label) (pos : Pos) (sc : Scan) (st : Option St)
    (i : Instr) : Scan :=
  let chk : Chk := match i, sc.chk with
    | .regular .W64 .W64 (.mov (.reg r) (.regOrMem (.mem a))) _, _ =>
      match st with
      | some st =>
        if st.canary.isSome && slotLoc st a == st.canary then .loaded r.base else .none
      | none => .none
    | _, .loaded x => if guardCompare i == some x then .compared else .none
    | .regular _ _ (.jcc .nz l) _, .compared => if fails.contains l then .checked else .none
    | _, .checked => if epilogueInstr i then .checked else .none
    | _, _ => .none
  match i with
  | .regular _ _ .ret _ =>
    let sc := if sc.chk == .checked then sc
      else { sc with prot := sc.prot.push (pos, "ret without a stack-protector canary check \
        (the canary saved in the frame, compared with %fs:0x28, jne to __stack_chk_fail) \
        before it") }
    { sc with chk := .none }
  | _ => { sc with chk := chk }

/-- The guard store `movq %r, m` right after `movq %fs:0x28, %r`: the slot's location, if it is a
frame slot below the return address. -/
def guardStore (sc : Scan) (st : St) (i : Instr) : Option Loc :=
  match i, sc.guardReg with
  | .regular .W64 .W64 (.mov (.mem a) (.regOrMem (.reg r))) _, some g =>
    if isReg64 r g then match slotLoc st a with
      | some (.cfa c) => if c + 8 ≤ -8 then some (.cfa c) else none
      | some (.sp o) => match st.lo with
        | some l => if 0 ≤ o && o + 16 ≤ (l : Int) then some (.sp o) else none
        | none => none
      | none => none
    else none
  | _, _ => none

/-- The TLS general-dynamic padding bytes (`X86.tlsSequenceAt`), the only bytes the scan
accepts in executed code. The `leaq` is the next (prefix) or previous (infix) item that is not a
comment. -/
def tlsPadding (items : Array Item) (ii : Nat) (b : ByteArray) : Bool :=
  (b == Emit.gdPrefix &&
    (X86.nextNonComment items (ii + 1)).any (X86.tlsSequenceAt items · .tlsgd)) ||
  (b == Emit.gdInfix && (X86.prevNonComment items ii).any (X86.tlsSequenceAt items · .tlsgd))

/-- The issues about the return-address slot (`slotIssues`) of the item `it` at `pos`, with `sc`
the scan before it: those of an instruction at a known state. -/
def slotIssuesAt (sc : Scan) (pos : Pos) (it : Item) : List (Pos × String) :=
  match it, sc.cur with
  | .kraken (.instr i), some st => (slotIssues st i).map (pos, ·)
  | _, _ => []

/-- One pass over a code section (`items`, its entries concatenated), with `labelIn`, the joined
states of the jumps to each label found by the previous pass. The issues about the return-address
slot (`slotIssuesAt`, at the state before each instruction) are collected beside the scan and
appended to its issues. -/
def scanPass (cx : Ctx) (items : Array (Pos × Item)) (defs : Std.HashSet Kraken.Label)
    (fails : Std.HashSet Kraken.Label) (labelIn : Std.HashMap Kraken.Label In) : Scan :=
  let (sc, slot) := items.zipIdx.foldl (init := (({} : Scan), (#[] : Array (Pos × String))))
    (pairStep cx defs fails labelIn (items.map (·.2)))
  { sc with issues := sc.issues ++ slot }
where
  /-- One item: the scan's step, and the slot issues at the state before it. -/
  pairStep (cx : Ctx) (defs fails : Std.HashSet Kraken.Label)
      (labelIn : Std.HashMap Kraken.Label In) (plain : Array Item) :
      Scan × Array (Pos × String) → (Pos × Item) × Nat → Scan × Array (Pos × String)
    | (sc, slot), ((pos, it), ii) =>
      (step cx defs fails labelIn plain sc pos it ii,
        slot ++ (slotIssuesAt sc pos it).toArray)
  step (cx : Ctx) (defs fails : Std.HashSet Kraken.Label) (labelIn : Std.HashMap Kraken.Label In)
      (plain : Array Item) (sc : Scan) (pos : Pos) (it : Item) (ii : Nat) : Scan :=
    let sc' := item cx defs fails labelIn sc pos it ii plain
    -- Stack facts lost on a reachable path (an unsupported move of `%rsp`, a conflicting join):
    -- a protector issue too, with the shadow-stack issue's reason when there is one here.
    if sc'.live && sc'.cur.isNone && !(sc.live && sc.cur.isNone) then
      let w := match sc'.issues.back? with
        | some (p', w) => if sc'.issues.size > sc.issues.size && p' == pos then w
            else "the stack facts are lost here"
        | none => "the stack facts are lost here"
      { sc' with prot := sc'.prot.push (pos, s!"the check cannot follow the stack ({w})") }
    else sc'
  item (cx : Ctx) (defs fails : Std.HashSet Kraken.Label) (labelIn : Std.HashMap Kraken.Label In)
      (sc : Scan) (pos : Pos) (it : Item) (ii : Nat) (plain : Array Item) : Scan :=
    let err (sc : Scan) (w : String) : Scan := { sc with issues := sc.issues.push (pos, w) }
    -- Bytes the scan does not interpret: the protector facts are forgotten.
    let forget (sc : Scan) : Scan :=
      { sc with chk := .none, guardReg := none, cmp := none, recent := [],
                cur := sc.cur.map ({ · with canary := none }) }
    -- Reached bytes: an issue for both checks, and nothing is known of the stack after them.
    let reached (sc : Scan) (w : String) : Scan :=
      { (forget sc) with issues := sc.issues.push (pos, w), prot := sc.prot.push (pos, w),
                         cur := some { d := none, lo := none, dfClear := false } }
    let entry (sc : Scan) : Scan :=
      let sc := match sc.cur, sc.live with
        | some s, true => if s.d == some 8 then sc
          else err sc "falls through into a function entry with the return address not at %rsp"
        | none, true => err sc "falls through into a function entry with the stack facts lost"
        | _, false => sc
      { sc with cur := some St.entry, live := true, recent := [], guardReg := none, cmp := none,
                chk := .none }
    match it with
    | .cfi .startproc => entry sc
    | .kraken (.label l) =>
      if cx.entries.contains l then entry sc else
      -- The fall-through state (if reachable; `some none` when its facts are lost) joined with
      -- the jumps' (from the previous pass).
      let fallLost := sc.live && sc.cur.isNone
      let x : In := if sc.live then some sc.cur else none
      let x : In := match labelIn.getD l none with
        | none => x
        | some none => some none
        | some (some s) => joinIn x s
      let sc := { sc with recent := [], guardReg := none, cmp := none, chk := .none,
                          live := sc.live || (labelIn.getD l none).isSome }
      match x with
      | none => { sc with cur := none }
      | some none =>
        if fallLost then { sc with cur := none }
        else err { sc with cur := none } s!"different stack states, or a path with lost stack \
          facts, reach the label {repr l}"
      | some (some s) => { sc with cur := some s }
    | .kraken (.instr i) =>
      let sc' := protStep fails pos sc sc.cur i
      let sc' := match sc.cur with
        | none =>
          -- Unreachable, or the stack facts are lost: no `ret`, no change of `%rsp`; and for the
          -- protector, at a reachable point, no jump it does not follow (with the facts lost it
          -- follows none but a direct one).
          -- A direct branch from a reachable point carries the lost facts to its local target.
          let sc' := match branchTarget i with
            | some (l, _) => if sc.live && defs.contains l && !cx.entries.contains l then
                sc'.jumpLost l else sc'
            | none => sc'
          let sc' := match untrackedJumpKind i with
            | some w => if cx.prot && sc.live then
                { sc' with prot := sc'.prot.push (pos, untrackedJump s!"{w} after the stack \
                  facts were lost") }
              else sc'
            | none => sc'
          if i matches .regular _ _ .ret _ then err sc' "ret at an unknown stack depth"
          else if (writes i).contains .rsp && !(i matches .regular _ _ (.call ..) _) then
            err sc' "moves %rsp at an unknown stack depth"
          else sc'
        | some st =>
          let sc' := shstkStep cx defs pos sc' st i
          match guardStore sc st i, sc'.cur with
          | some c, some st' => { sc' with cur := some { st' with canary := some c } }
          | _, _ => sc'
      -- The next point is reached by falling through unless this is a `ret`, a `jmp` or the
      -- runtime's `__stack_chk_fail` call.
      let stops := (i matches .regular _ _ .ret _) || (i matches .regular _ _ (.jmp ..) _) ||
        isFailCall cx.localFail i
      let guardReg := match i with
        | .regular .W64 .W64 (.mov (.reg r) (.regOrMem (.mem a))) _ =>
          if isGuard a then some r.base else none
        | _ => none
      let cmp := match i with
        | .regular _ .W64 (.cmp (.reg r) (.imm e)) _ =>
          match constNat e with
          | some n => if n ≥ 0 then some (r.base, n.toNat) else none
          | none => none
        | _ => none
      { sc' with recent := (i :: sc.recent).take 5, guardReg, cmp, live := sc.live && !stops }
    | .kraken (.byteArray b) =>
      if b.size == 0 then sc
      else if tlsPadding plain ii b then { sc with recent := [] }
      else if !sc.live then forget sc
      else reached sc "executes bytes the check cannot interpret"
    | .kraken (.word ..) =>
      if !sc.live then forget sc else reached sc "executes a data word"
    | .zero n =>
      if n == 0 then sc
      else if !sc.live then forget sc else reached sc "executes zero bytes"
    -- A comment is only text: the scan goes on as if it were not there.
    | .comment _ => sc
    | _ => { sc with recent := [] }

/-- Where `sectionScan` reports a non-convergence: the first item of the section that is not a
comment (so that inserting comments changes nothing, `tests/CommentProbe.lean`), else its first
item. -/
def firstPos (items : Array (Pos × Item)) : Pos :=
  match items.find? (!·.2.isComment) <|> items[0]? with
  | some (pos, _) => pos
  | none => .item 0 0

/-- The final pass over one code section: passes until the jumps' states are stable, or an
issue if they do not stabilise within the fuel. -/
def sectionScan (cx : Ctx) (items : Array (Pos × Item)) : Scan :=
  let defs := itemDefs items
  let fails := failLabels cx.localFail items
  let first := firstPos items
  go defs fails first (8 * defs.size + 8) {}
where
  go (defs fails : Std.HashSet Kraken.Label) (first : Pos) :
      Nat → Std.HashMap Kraken.Label In → Scan
    | 0, labelIn =>
      let r := scanPass cx items defs fails labelIn
      { r with issues := r.issues.push (first, "the stack analysis did not converge") }
    | fuel + 1, labelIn =>
      let r := scanPass cx items defs fails labelIn
      let next := r.jumps.fold (init := labelIn) fun m l x =>
        match x with
        | none => m
        | some none => m.insert l (some none)
        | some (some s) => m.insert l (joinIn (m.getD l none) s)
      let same := next.size == labelIn.size &&
        next.toList.all fun (l, x) => labelIn.getD l none == x
      if same then r else go defs fails first fuel next

/-- The program facts. -/
def Ctx.of (p : Program) (prot : Bool) : Ctx :=
  let code := codeLabelSet p
  { entries := entryLabels p, code, tables := tableIndex p, localFail := code.contains stackChkFail,
    prot }

/-- The accepted reference to a code address other than a direct branch or call: `leaq f(%rip),
%r` (no index, no segment, 64-bit address size, no addend), `movq $f, %r` or `movl $f, %r`
(addend 0) under `nonPic`, and the data word `.quad f`; `f` is the referenced label. -/
def entryRef (cm : CodeModel) : Item → Option Kraken.Label
  | .kraken (.instr (.regular .W64 .W64 (.lea _ a) false)) =>
    match a.base, a.idx, a.seg, a.disp with
    | some .rip, none, none, .sub (.label f) .after_current_instruction => some f
    | _, _, _, _ => none
  | .kraken (.instr (.regular .W64 .W64 (.mov (.reg _) (.imm (.label f))) false))
  | .kraken (.instr (.regular .W64 .W32 (.mov (.reg _) (.imm (.label f))) false)) =>
    if cm == .nonPic then some f else none
  | .kraken (.word 8 (.label f)) => some f
  | _ => none

/-- The constants of an item that may denote addresses: an instruction's other than a direct
branch or call's plain target (`relTarget`), and a data word's. In a code section (`code`), a
direct branch or call to anything but a plain name is refused by `syntaxIssues` instead, so its
target is left out here (one issue each); elsewhere it is kept. A call through the GOT
(`gotCallTarget`) in a code section is likewise left to `syntaxIssues`, which treats it as a
direct call; elsewhere its `@GOTPCREL` reference is kept. -/
def itemAddrConsts (code : Bool) : Item → List ConstExpr
  | .kraken (.instr i) => match i with
    | .regular _ _ (.call (.rel e) _) _ | .regular _ _ (.jmp (.rel e) _) _ =>
      if code || (relTarget e).isSome then [] else [e]
    | .regular as _ (.call (.mem a) _) _ =>
      if code && (gotCallTarget as a).isSome then [] else (X86.instrConsts i).map (·.2)
    | .regular _ _ (.jcc ..) _ | .regular _ _ (.jrcxz _) _ => []
    | _ => (X86.instrConsts i).map (·.2)
  | .kraken (.word _ e) => [e]
  | _ => []

/-- **Escaping code addresses.** Every reference to a code label in the program (any section)
other than a direct branch or call is an issue unless it is one of the forms of `entryRef`, with
the label a function entry: code it escapes to could enter a code address with any stack state.
So label differences, offsets, indexed or based operands, `@GOTPCREL` and every reference to a
local label that is not a function entry (switch tables included) turn SHSTK off. -/
def codeRefIssues (p : Program) (cx : Ctx) (cm : CodeModel) : List (Pos × String) :=
  let out := p.sections.zipIdx.foldl (init := (#[] : Array (Pos × String))) fun out (s, si) =>
    s.items.zipIdx.foldl (init := out) fun out (it, ii) =>
      let code := (itemAddrConsts s.name.isCode it).flatMap X86.constRefs |>.filter cx.code.contains
      match code with
      | [] => out
      | l :: _ =>
        let ok := match entryRef cm it with
          | some f => cx.entries.contains f && code.all (· == f)
          | none => false
        if ok then out
        else out.push (Pos.item si ii, s!"refers to the code address {repr l} other than as a \
          direct branch, call, leaq f(%rip), movq $f (non-PIC) or .quad f of a function entry \
          f (code it escapes to could enter it with any stack state)")
  out.toList

/-- **The syntactic refusals**, wherever the instruction is in a code section, reached by the
scan or not: every indirect jump (switch tables included) and every indirect call other than a
call through a name's GOT slot (`gotCallTarget`, treated as a direct call to the name), a direct
call or jump to an address that is not a plain name, a call to a code label that is not a
function entry, and every store the scan does not model (`unmodelledStore`). -/
def syntaxIssue (cx : Ctx) (i : Instr) : Option String :=
  match i with
  | .regular _ _ (.jmp (.rel e) _) _ =>
    if (relTarget e).isSome then none else some "a relative jump to an unnamed address"
  | .regular _ _ (.jmp _ _) _ =>
    some "an indirect jump (a switch table included): its targets are not known to be entered \
      with the return address in place"
  | .regular as _ (.call t _) _ =>
    match callTarget as t with
    | some l =>
      if cx.code.contains l && !cx.entries.contains l then
        some s!"calls {repr l}, a code label that is not a function entry (its return is not \
          known to be balanced)"
      else none
    | none =>
      if t matches .rel _ then some "a call to an unnamed address"
      else some "an indirect call (its target is not known to be a function entry)"
  | _ => unmodelledStore i

/-- The syntactic refusals of the instructions of a code section (its entries concatenated). -/
def groupSyntaxIssues (cx : Ctx) (items : Array (Pos × Item)) : List (Pos × String) :=
  items.toList.filterMap fun (pos, it) => match it with
    | .kraken (.instr i) => (syntaxIssue cx i).map (pos, ·)
    | _ => none

/-- `syntaxIssue` over every instruction of every code section, read as the scan reads them
(`codeGroups`). -/
def syntaxIssues (p : Program) (cx : Ctx) : List (Pos × String) :=
  (codeGroups p).flatMap (groupSyntaxIssues cx)

/-- The final scans of the code sections. -/
def scans (p : Program) (prot : Bool) : List Scan :=
  let cx := Ctx.of p prot
  (codeGroups p).map (sectionScan cx)

/-- **Shadow-stack issues** of a program under the code model `cm` (see the module
documentation): empty exactly when the check finds every function shadow-stack compatible. The
default, `pic`, accepts no absolute code address. -/
def shstkIssues (p : Program) (cm : CodeModel := .pic) : List (Pos × String) :=
  let cx := Ctx.of p false
  syntaxIssues p cx ++ (scans p false).flatMap (·.issues.toList) ++ codeRefIssues p cx cm

/-- The object may declare SHSTK. -/
def shstkCompatible (p : Program) (cm : CodeModel := .pic) : Bool :=
  (shstkIssues p cm).isEmpty

/-- **Stack-protector issues**: the `ret`s of code sections not guarded by a canary check (see
the module documentation). -/
def protectorIssues (p : Program) : List (Pos × String) :=
  (scans p true).flatMap (·.prot.toList)

end X86Asm.Hardening
