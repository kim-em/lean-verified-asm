/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Spec
import AArch64Asm.Select.Spec
import AArch64Asm.Const.MovImm
import AArch64Asm.Block.Spec
import CfiRows
import A64AgreeParts

/-!
# Block invariants of the AArch64 frame code (property test of step 17.5's contracts)

The frame code of `AArch64Asm.Frame.Code` (the prologue `Frame.enter`, the epilogues
`Frame.epilogue` with `last` true and false, and `Geometry.gpSaveProg` on its own) and
`Frame.vaStart` (`Varargs.start` with a frame's operands) are run in Kraken's AArch64
executable semantics (`Executable.step` at the synthetic layout `Program.fakeLayout`, one
instruction at a time) from many pseudo-random states and configurations of every shape
(`LXA_BLOCK_STATES` configurations, default 300, nightly 3000, with a seed varied by
`LXA_BLOCK_SEED`; and a fixed configuration of each shape). Kraken faults on a load or store with
base `sp` when `sp` is misaligned, and on any access to memory the state does not hold: only the 1 KiB below
the entry `sp` `E` (and 64 bytes above it), the 8-byte cells the prologue's stack probes read
(`probeCells`, from the prologue's steps, each inside the frame `[B, E)`) and the `va_list`
destinations are filled, with random bytes, so a run touching anything else fails. For every
run, what `AArch64Asm.Frame.Spec` states:

1. **the clobbers**: every register outside the fragment's clobbers, NZCV, the exclusive monitor
   (random at entry: Open or marked), the UNKNOWN bytes (a few at random addresses outside every
   window), `tpidr_el0` and the pointer-authentication state are unchanged (`Clobbers.Agree`); for the epilogues, outside
   both `leaveClobbers` and the fragment's own declaration;
2. **no write outside the region**: every store's span (Kraken's `require_write_access`
   effects, collected while stepping) lies inside the fragment's region (the prologue: the
   record, the saved registers and the general-purpose save area; the epilogues: none,
   `LeavePreservesMem`; `va_start`: its 32 bytes), so a store of a byte's old value, or one later
   undone, is caught too; and in the final memory no byte outside the region has changed and no
   byte has appeared;
3. **the saved values**: after the prologue, `FrameInv`'s registers (`sp = B`,
   `x29 = E − fpToCfa`, `x30 = ra` and `x29` the caller's without a record, the other
   callee-saved registers unchanged) and its memory: the record holds the caller's `x29` and the
   return address, each saved register its entry value, the general-purpose save area the entry
   `x_NGRN`–`x7`; after `va_start`, the `va_list`'s fields are `StartContract`'s;
4. **alignment**: `sp % 16 = 0` at every instruction boundary of every run, adjustments with no
   `sp` access included, and in its final state (`aligned_run_all`);
5. **the epilogues**: from a body state in which the body changed every register it may
   (`FnPart.mayWrite`, the caller-saved ones, NZCV) and the body area, the epilogue returns to
   `ra` with `sp = E`, `x19`–`x29` and `x30` equal to their entry values, and memory
   byte-identical to its state before the epilogue (`AfterLeave`, `leaveClobbers`);
6. **the live unwind registers**: in a recordless frame, at every instruction boundary of every
   run (prologue, epilogues, general-purpose save, `va_start`), live `x30` is the entry LR and
   live `x29` the caller's, checked directly, independently of the CFI (`lrProblems`; a fragment
   that spills LR, changes `x30` and reloads it is a negative);
7. **the CFI**: the fragments' `.cfi_*` directives are interpreted alongside the run
   (`CfiRows.interp`, from the AArch64 CIE `sp + 0`), and at every instruction boundary (of
   `va_start` too, with the body's row) the CFA the row computes (`sp`/`x29` + offset) is `E`,
   each of `x19`–`x30` with a rule has its entry value at `CFA + off` (at or above `sp`), and
   each without one holds its entry value.

The `va_start` destinations include the frame's own local slots (`Frame.slotAddr`), `sp + 0`,
`sp + 16352` and `sp + 16360` (both sides of the immediate cutoff), `sp + 32776` (beyond 32760),
with a frame pointer negative `x29` displacements (one past 2^12, one past 2^24, through `T`),
and a buffer outside the stack whose address is in `x0`. A destination runs only when its 32
bytes lie in a valid home, the frame's body area or that buffer: below `sp` (AArch64 has no red
zone), over the frame's own data, or in the caller's frame is not a valid use. Fixed frames are
large enough for every displacement. Every destination run must be accepted by `Frame.vaOps`
(a refusal is a failure), may store only inside its home, each kind must run somewhere, and
`va_start` must run in every shape (`empty` with NGRN 8 through the buffer). The general-purpose
save area's expected registers come from NGRN alone (`x_NGRN`, …, `x7` in AAPCS64's order), not
from the list the emitter uses.

The block copy and set of `AArch64Asm.Block.Code` (milestone 19, step 19.5) are run the same
way (section "Block copy and block set"), checking `CopyArgs.spec` and `SetArgs.spec`: `2 ·
LXA_BLOCK_STATES` random requests (sizes up to 2000 bytes, every alignment 1–16, with and
without misaligned accesses, the loop and the unrolled form, bases in registers or `sp` with
displacements of every addressing class, shared bases, destinations crossing `2 ^ 64`, every
fill), the refused ones skipped, from random registers, flags, `tpidr_el0` and
pointer-authentication state, with only the source and destination (and 64 guard bytes around
each) in memory, with UNKNOWN bytes elsewhere: the clobbers (every register outside the declared
ones kept; `sp`, NZCV, the exclusive monitor and the UNKNOWN bytes compared unconditionally, and
never declared clobbered, each a separate check; `tpidr_el0` and the authentication state kept;
all the parts of `Clobbers.Agree`, from `A64AgreeParts.parts`), every store's span inside the destination's `n` bytes (split where they wrap) and no
other byte changed, `sp` aligned throughout, and the destination holding the source's bytes (or
`n` copies of the fill byte). A quarter of each kind must be accepted, and among the nonempty
runs the loop, the unrolled form, a direct `sp`-based access, a set-up operand and each fill
(zero, a nonzero immediate, a register) must occur. Broken variants (an undeclared data
register; NZCV changed, also when declared clobbered; the exclusive monitor opened, also when
declared clobbered; `sp` moved and declared clobbered; an UNKNOWN byte stored to; the UNKNOWN
bytes declared clobbered; the
guard byte past the destination stored with its own value; a wrong fill byte from a register
that is not the destination base) run on the same input as a clean baseline, which must pass,
and must each be reported by the check it targets. Fixed cases evaluate the decidable part of the
contracts' preconditions (`copyPreCond`, `setPreCond`: with the separation the fixed state builds,
`CopyArgs.pre` and `SetArgs.pre`, by `copy_pre_of` and `set_pre_of`) from a misaligned entry `sp`
with the memory mapped: the loads and stores with base `sp` are excluded and stop at Kraken's
`sp` alignment check (`.unaligned_sp`, nothing else); the set-up, loop and empty forms are
admitted and run with `sp` unchanged. `emptyRegSet_pre` and `setupSpCopy_pre` prove `pre` for two
of them at a misaligned `sp`, the first with its fill register holding no replicated byte. Two
more run a multi-byte store crossing `2 ^ 64`.

Deliberately broken fragments (a wrong `.cfi_offset`, a wrong `.cfi_def_cfa_offset`, a prologue
with undeclared clobbers, an epilogue missing a reload, an epilogue not declaring a register it
reloads, an adjustment that leaves `sp` misaligned without accessing memory, a `va_start` storing
the wrong `va_list`, a store outside the region, a store of the old value outside the region, a
`va_start` moving `x29` and putting it back, and a destination `Frame.vaOps` refuses) must each
be reported by these checks, while the unbroken `va_start` in the same frame passes.

**The register-result blocks of step 19.2** (`Builtin.bswap`, `clz` and `ctz` at every width,
`Select.gpr` and `Select.csel` at every condition and both widths, and `Const.movImm`) are run
the same way from `LXA_BLOCK_STATES` random states each (random registers, among them `src = dst`
and aliased `csel` operands, random NZCV and values, memory filled around `sp` and a random
register): every register but `dst`, `sp`, NZCV, `tpidr_el0` and the pointer-authentication state
are unchanged, each fragment declares exactly `dst` clobbered, no store is executed at all and
memory is unchanged, and `sp` stays aligned. A broken block (a `bswap` that also writes another register, a `csel` that sets the
flags, a `movImm` followed by a store of the value already in memory, a `Select.gpr` declaring
NZCV clobbered) must be reported, the last three by exactly their own diagnostic. The clobbers
checked are the ones the public `Verified` fragments declare, against `dst` alone written out.
-/

namespace A64BlockInvariantsTests

open Kraken.AArch64 VerifiedAsm VerifiedAsm.Frame AArch64Asm AArch64Asm.Frame AArch64Asm.Varargs
open CfiRows

/-! ## Pseudo-random numbers (xorshift64) -/

abbrev G := StateM UInt64

def rand : G UInt64 := modifyGet fun (x : UInt64) =>
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, x)

def below (n : Nat) : G Nat := return (← rand).toNat % n

def coin : G Bool := return (← below 2) == 0

/-- A random exclusive monitor: Open, or marked by a load-exclusive of a random address, size,
number of registers and TagChecked property (half each). The fragments leave it alone, which the
clobber check reports otherwise (a `clrex` opens a marked one: the negative tests). -/
def randMonitor : G Monitor := do
  if ← coin then return .openAccess
  let bytes := [1, 2, 4, 8, 16][← below 5]!
  return .exclusiveAccess { addr := (← rand).toBitVec, bytes, pair := ← coin, tagChecked := ← coin }

def pick {α : Type} [Inhabited α] (l : List α) : G α := return l[← below l.length]!

/-! ## Machine states -/

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

/-- `x_n`. -/
def xreg (n : Nat) : XReg := xregs.getD n .X0

def gpr (s : MachineData) (r : XReg) : UInt64 := s.regs.getXReg r

def setGpr (s : MachineData) (r : XReg) (v : UInt64) : MachineData :=
  { s with regs := s.regs.setXReg r v }

def sp (s : MachineData) : UInt64 := s.regs.SP

def toU64 (i : Int) : UInt64 := UInt64.ofBitVec (BitVec.ofInt 64 i)

def load8 (m : DataMem) (a : UInt64) : Option UInt64 :=
  (Mem.loadInt m a.toBitVec 8).map toU64

def load4 (m : DataMem) (a : UInt64) : Option UInt64 :=
  (Mem.loadInt m a.toBitVec 4).map fun v => toU64 v &&& 0xffffffff

/-- Fill `[lo, lo + n)` with random bytes. -/
def fill (m : DataMem) (lo : UInt64) (n : Nat) : G DataMem := do
  let mut m := m
  let mut w : UInt64 := 0
  for i in [0:n] do
    if i % 8 == 0 then w ← rand
    m := m.insert (lo + i.toUInt64).toBitVec (w >>> (8 * (i % 8)).toUInt64).toUInt8
  return m

/-- An address of the UNKNOWN bytes (`randUnknown`), for the negative tests to store to. -/
def unknownProbe : UInt64 := 0x1000_0000_0000

/-- A few UNKNOWN bytes, as a mismatched store-exclusive leaves them: `unknownProbe` and random
addresses that are not known bytes of `m` (no byte is both), outside every window. The fragments
leave them alone, which the clobber check reports otherwise. -/
def randUnknown (m : DataMem) : G DataMem := do
  let mut u : DataMem := {}
  if !m.contains unknownProbe.toBitVec then u := u.insert unknownProbe.toBitVec (← rand).toUInt8
  for _ in [0:(← below 4)] do
    let a := ((← rand) &&& 0x0000_0fff_ffff_ffff) ||| 0x1000_0000_0000
    if !m.contains a.toBitVec then u := u.insert a.toBitVec (← rand).toUInt8
  return u

def randFlags : G StatusFlags := do
  let x ← rand
  return ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0⟩

/-- A byte range `[lo, lo + n)`. -/
abbrev Window := UInt64 × Nat

def inWin (a : UInt64) (w : Window) : Bool := (a - w.1).toNat < w.2

/-! ## Running -/

/-- The PAC algorithm of the runs: a hash of its arguments, so that a signature depends on the
pointer, the modifier and the key, as with QARMA. -/
local instance : PACFunction :=
  ⟨fun d m k => BitVec.ofNat 64 (hash (d.toNat, m.toNat, k.toNat)).toNat⟩

attribute [local instance] SymbolResolver.empty

/-- A byte span `[lo, hi)` a store asked write access to. -/
abbrev Span := Nat × Nat

/-- `Effects.run`, also collecting the spans of every `require_write_access` on the way: the
bytes each store of the step writes, whatever their old and new values. -/
def runEffects (h : UInt64) : Effects → Except String (MachineState × List Span)
  | .require_write_access p ok => do
    let (s, ws) ← runEffects h (ok ())
    return (s, (p.lower.val, p.upper.val) :: ws)
  | .require_read_access _ ok | .require_exec_access _ ok => runEffects h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => runEffects h (cont (t.from_hash h))
  -- A store-exclusive's labelled outcome: the store, as `Effects.run` takes it.
  | .exclusive_pass cont => runEffects h (cont true)
  | e => (e.run h).map (·, [])

def stepOnce (e : Executable) (s : MachineState) : Except String (MachineState × List Span) :=
  runEffects (hash s.data.regs) (e.step s .done)

/-- The states of a run from `s` until `stop` holds (both included), one per instruction, and
every span written. -/
def trace (e : Executable) (s : MachineState) (stop : Int64 → Bool) (fuel : Nat := 100000) :
    Except String (Array MachineState × List Span) := do
  let mut st := s
  let mut acc := #[s]
  let mut ws : List Span := []
  for _ in [0:fuel] do
    if stop st.pc then return (acc, ws)
    let (st', w) ← stepOnce e st
    st := st'
    ws := ws ++ w
    acc := acc.push st
  throw "out of fuel"

structure Run where
  exe : Executable
  states : Array MachineState
  first : MachineData
  final : MachineState
  /-- Every span the run's stores wrote. -/
  writes : List Span

/-- Run `p` from `s` until `stop e pc`. -/
def runP (p : Code) (s : MachineData) (stop : Executable → Int64 → Bool) : Except String Run := do
  let e := Program.fakeLayout p
  let (tr, ws) ← trace e { data := s, pc := e.startAddr } (stop e)
  return { exe := e, states := tr, first := s, final := tr[tr.size - 1]?.getD ⟨s, 0⟩,
           writes := ws }

def atIndex (n : Nat) : Executable → Int64 → Bool := fun e pc => pc == e.addrOf n

/-! ## The checks -/

def need (b : Bool) (msg : String) : List String := if b then [] else [msg]

/-- Property 1: everything outside the clobbers is unchanged (`Clobbers.Agree`, part by part:
`A64AgreeParts.problems`). -/
def regProblems (cl : Clobbers) (s s' : MachineData) : List String :=
  (A64AgreeParts.problems cl s s').map (·.2)

/-- Property 2: no byte of the windows outside `allowed` changes, and no byte appears. -/
def memProblems (wins allowed : List Window) (s s' : MachineData) : List String := Id.run do
  let mut out : Array String := #[]
  if s.dmem.size != s'.dmem.size then out := out.push "memory gained bytes"
  for (lo, n) in wins do
    for i in [0:n] do
      let a := lo + i.toUInt64
      unless allowed.any (inWin a) do
        if s.dmem.get? a.toBitVec != s'.dmem.get? a.toBitVec then
          if out.size < 3 then out := out.push s!"byte at {a} changed outside the write region"
  return out.toList

/-- Property 2, as executed: every span a store of the run wrote lies inside one of the
`allowed` windows. This catches what comparing memory cannot: a store of a byte's old value, or
a store later undone. -/
def writeProblems (allowed : List Window) (r : Run) : List String :=
  (r.writes.filter fun (lo, hi) =>
    !allowed.any fun (wlo, n) => wlo.toNat ≤ lo && hi ≤ wlo.toNat + n).take 3 |>.map
    fun (lo, hi) => s!"a store wrote [{lo}, {hi}) outside the write region"

/-- Property 4: `sp % 16 = 0` in every state of the run, the last included. -/
def alignProblems (r : Run) : List String :=
  match r.states.toList.find? (fun st => sp st.data % 16 != 0) with
  | some st => [s!"sp = {sp st.data} is not 16-byte aligned at pc {st.pc}"]
  | none => []

/-- In a recordless frame, live `x30` is the entry LR and live `x29` the caller's at **every**
boundary of the run, checked directly rather than through the CFI (a rule that recovers LR from a
spill slot would otherwise pass a fragment that changes `x30` in between). -/
def lrProblems (g : Geometry) (ra x29 : UInt64) (r : Run) : List String :=
  if g.record then [] else
  (match r.states.toList.find? (fun st => gpr st.data .X30 != ra) with
    | some st => [s!"x30 is not the entry LR at pc {st.pc} in a recordless frame"]
    | none => []) ++
  (match r.states.toList.find? (fun st => gpr st.data .X29 != x29) with
    | some st => [s!"x29 is not the caller's at pc {st.pc} in a recordless frame"]
    | none => [])

/-! ### CFI -/

/-- The AArch64 CIE row: CFA = `sp + 0`, every register unchanged. -/
def cie : Row := { cfaReg := dwarfSp, cfaOff := 0 }

/-- The function's entry: `E`, the return address and the entry state. -/
structure Ctx where
  E : UInt64
  ra : UInt64
  entry : MachineData

/-- Property 6 at one boundary. -/
def rowProblems (ctx : Ctx) (row : Row) (s : MachineData) : List String :=
  let base := if row.cfaReg == dwarfSp then some (sp s)
    else if row.cfaReg == dwarfFp then some (gpr s .X29) else none
  match base with
  | none => [s!"CFA register {row.cfaReg} is neither sp nor x29"]
  | some b =>
    let cfa := b + toU64 row.cfaOff
    need (cfa == ctx.E) s!"CFA {cfa} is not the entry sp {ctx.E}" ++
    (row.saved.filterMap fun (r, _) =>
      if 19 ≤ r && r ≤ 30 then none else some s!"a rule for x{r}") ++
    ((List.range 12).map (· + 19)).filterMap fun r =>
      let v := gpr ctx.entry (xreg r)
      match row.saved.lookup r with
      | some off =>
        if load8 s.dmem (cfa + toU64 off) != some v then some s!"x{r}'s entry value is not at CFA{off}"
        else if (cfa + toU64 off).toNat < (sp s).toNat then some s!"x{r}'s rule CFA{off} is below sp"
        else none
      | none => if gpr s (xreg r) == v then none
        else some s!"x{r} (no rule) does not hold its entry value"

/-- The directive index (`≤ n`) whose row applies at `pc`: the instruction at `pc`, or `n` at
the end. -/
def indexOf (p : Code) (addrs : Array Int64) (n : Nat) (pc : Int64) : Option Nat :=
  (List.range (n + 1)).find? fun j => addrs[j]! == pc &&
    (j == n || match p[j]? with | some (.instr _) => true | _ => false)

/-- Property 6 along a run of `f.prog`: every state whose `pc` is inside the fragment or at its
end. -/
def cfiProblems (ctx : Ctx) (init : Row) (f : AArch64Asm.Fragment) (r : Run) : List String :=
  let n := f.prog.length
  match CfiRows.interp cie init f.cfi n with
  | .error e => [e]
  | .ok rows =>
    let addrs := ((List.range (n + 1)).map r.exe.addrOf).toArray
    let ps := r.states.toList.flatMap fun st =>
      match indexOf f.prog addrs n st.pc with
      | some j => (rowProblems ctx rows[j]! st.data).map (s!"CFI before directive {j}: " ++ ·)
      | none => []
    ps.take 3

/-- The row at the end of a fragment, from `init`. -/
def endRow (init : Row) (f : AArch64Asm.Fragment) : Row :=
  match CfiRows.interp cie init f.cfi f.prog.length with
  | .ok rows => rows[rows.size - 1]!
  | .error _ => init

/-! ## Scenarios -/

/-- The pointer-authentication state of the entries that enable it: FEAT_FPAC (signing XORs the
PAC into the field, and a failed authentication faults), both keys enabled, and in both address
ranges top-byte-ignore with the bottom PAC bit 48, so that the PAC field is bits 54 to 48. Without
FEAT_FPAC a failed `autiasp` only writes an error code into `x30`, which an epilogue that then
reloads `x30` from its frame record overwrites: that accident would be harmless, and invisible. -/
def pauthWith (keyA keyB : BitVec 128) : PAuth :=
  let r : PAuthRange := { tbi := true, bottomPACBit := 48 }
  { level := .FPAC, constPACField := false, keyA, keyB, enableA := true, enableB := true,
    lower := r, upper := r }

/-- A function entry: random registers and flags, `sp = E` 16-aligned, `x30 = ra`, and the 1 KiB
below `E` (and 64 bytes above it) filled. With `pauth` (half the entries, at random, unless
given), pointer authentication is enabled and `ra` has a nonzero PAC field: the fragments must
leave `x30` and the authentication state alone, and an accidental `paciasp` (signing a pointer
whose field is set gives an arbitrary value) or `autiasp` (whose authentication of `ra` fails)
then changes `x30` or faults, which the clobber and `x30` checks report. Without it, both are
`nop`s. -/
def entry (pauth : Option Bool := none) : G (Ctx × MachineData × List Window) := do
  let E : UInt64 := 0x7ff000000000 + 16 * (← below (2 ^ 24)).toUInt64
  let pa ← match pauth with | some b => pure b | none => coin
  let f ← below 127
  let field : UInt64 := if pa then (f.toUInt64 + 1) <<< 48 else 0
  let ra : UInt64 := 0x400000 + 4 * (← below (2 ^ 20)).toUInt64 ||| field
  let lo := E - 1024
  let d ← fill ∅ lo (1024 + 64)
  let mut regs : Reg64s := {}
  for r in xregs do regs := regs.setXReg r (← rand)
  regs := { regs.setXReg .X30 ra with SP := E }
  let key : G (BitVec 128) := return ((← rand).toNat * 2 ^ 64 + (← rand).toNat : Nat)
  let pauthState : Option PAuth ←
    if pa then pure (some (pauthWith (← key) (← key)))
    else pure none
  let s : MachineData :=
    { regs, status := ← randFlags, tpidrEL0 := ← rand, pauth := pauthState, excl := ← randMonitor,
      dmem := d, unknownMem := (← randUnknown d) }
  return ({ E, ra, entry := s }, s, [(lo, 1024 + 64)])

/-- The general-purpose save area's expected registers and their slots: `x_NGRN`, …, `x7` in
AAPCS64's order (`x_NGRN` lowest, where `__gr_top + __gr_offs` points), derived from NGRN
alone, not from the list `gpSaveProg` emits from (`Geometry.gpRegs`); only the slot offsets
(`E − gpSlot i`) come from the geometry. -/
def gpExpected (g : Geometry) : List (XReg × Nat) :=
  match g.start with
  | none => []
  | some st => (List.range (8 - st.ngrn)).map fun i => (xreg (st.ngrn + i), g.gpSlot i)

/-- The 8-byte cells `FrameInv`'s memory fixes after the prologue (`FrameParts`): each as
`(address, value, what)`. -/
def frameCells (g : Geometry) (ctx : Ctx) : List (UInt64 × UInt64 × String) :=
  let E := ctx.E
  ((gpExpected g).map fun (r, k) =>
    (E - k.toUInt64, gpr ctx.entry r, s!"{reprStr r} in the save area")) ++
  (g.saveSlots.map fun (r, k) => (E - k.toUInt64, gpr ctx.entry r.xreg, s!"{r.name}'s slot")) ++
  (match g.recordFromE with
    | some k => [(E - k.toUInt64, gpr ctx.entry .X29, "the record's x29"),
        (E - k.toUInt64 + 8, ctx.ra, "the record's x30")]
    | none => [])

/-- `SameArgs`, decided. -/
def sameArgs (t s : MachineData) : Bool :=
  [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8].all fun r => gpr t r == gpr s r

/-- The prologue from the entry state: properties 1–4 and 6, and `FrameInv`'s registers and
cells (property 3). -/
def checkEnter (c : CheckedFrameConfig) (ctx : Ctx) (wins : List Window) (s0 : MachineData)
    (f : AArch64Asm.Fragment) : List String × Option MachineData :=
  let g := geometry c.cfg
  match runP f.prog s0 (atIndex f.prog.length) with
  | .error e => ([s!"enter: run failed: {e}"], none)
  | .ok r =>
    let s := r.final.data
    let cells := frameCells g ctx
    let B := (g.bodyFromE ctx.E.toNat).toUInt64
    (regProblems f.clobbers r.first s ++
      memProblems wins (cells.map fun (a, _, _) => (a, 8)) r.first s ++
      writeProblems (cells.map fun (a, _, _) => (a, 8)) r ++
      alignProblems r ++ cfiProblems ctx cie f r ++
      lrProblems g ctx.ra (gpr ctx.entry .X29) r ++
      need (sp s == B) s!"sp in the body is {sp s}, not B = {B}" ++
      (match g.fpToCfa with
        | some k => need (gpr s .X29 == ctx.E - k.toUInt64) "x29 is not E - fpToCfa"
        | none => []) ++
      (if g.record then [] else
        need (gpr s .X30 == ctx.ra) "x30 is not ra in a recordless frame" ++
        need (gpr s .X29 == gpr ctx.entry .X29) "x29 changed in a recordless frame") ++
      (CalleeSaved.all.filterMap fun q =>
        if g.saved.contains q || gpr s q.xreg == gpr ctx.entry q.xreg then none
        else some s!"{q.name}, not saved, changed") ++
      (cells.filterMap fun (a, v, what) =>
        if load8 s.dmem a == some v then none else some s!"{what} at {a} does not hold its entry value") ++
      need (sameArgs ctx.entry s) "the arguments x0-x8 changed",
     some s)

/-- What a body may do: change every register it may (`FnPart.mayWrite`, `x0`–`x18`), NZCV, and
the body area's bytes in the filled windows. -/
def bodyRandomise (g : Geometry) (ctx : Ctx) (wins : List Window) (s : MachineData) :
    G MachineData := do
  let may := FnPart.mayWrite g ++ (xregs.take 19)
  let mut s := s
  for r in xregs do
    if may.contains r then s := setGpr s r (← rand)
  let lo := (g.bodyFromE ctx.E.toNat + g.bodyBase).toUInt64
  let n := g.A_b
  let mut m := s.dmem
  for (wlo, wn) in wins do
    for i in [0:wn] do
      let a := wlo + i.toUInt64
      if (a - lo).toNat < n then m := m.insert a.toBitVec (← rand).toUInt8
  return { s with status := ← randFlags, dmem := m }

/-- An epilogue (with `ret`) from a body state: properties 1 (both `leaveClobbers` and the
fragment's own declaration `f.clobbers`, which consumers receive), 2 (no write at all), 4, 5 and
6. -/
def checkEpi (c : CheckedFrameConfig) (ctx : Ctx) (wins : List Window) (row : Row) (s : MachineData)
    (f : AArch64Asm.Fragment) : List String :=
  let g := geometry c.cfg
  match runP f.prog s (fun _ pc => pc == ctx.ra.toInt64) with
  | .error e => [s!"epilogue: run failed: {e}"]
  | .ok r =>
    let s' := r.final.data
    regProblems g.leaveClobbers s s' ++
      (regProblems f.clobbers s s').map ("the fragment's declared clobbers: " ++ ·) ++
      memProblems wins [] s s' ++ writeProblems [] r ++ alignProblems r ++
      lrProblems g ctx.ra (gpr ctx.entry .X29) r ++
      cfiProblems ctx row f r ++
      need (sp s' == ctx.E) "sp is not restored to E" ++
      need (gpr s' .X30 == ctx.ra) "x30 is not ra" ++
      ((List.range 11).map (· + 19)).filterMap fun n =>
        if gpr s' (xreg n) == gpr ctx.entry (xreg n) then none else some s!"x{n} is not restored"

/-- `gpSaveProg` alone, from `sp = E − storeDepth`: it stores `x_NGRN`–`x7` at their slots,
changes no register, and writes nothing else. -/
def checkGpSave (g : Geometry) (ctx : Ctx) (wins : List Window) (s0 : MachineData) :
    List String :=
  let f := g.gpSaveProg
  let s := { s0 with regs := { s0.regs with SP := ctx.E - g.storeDepth.toUInt64 } }
  match runP f.prog s (atIndex f.prog.length) with
  | .error e => [s!"gpSaveProg: run failed: {e}"]
  | .ok r =>
    let cells := (gpExpected g).map fun (reg, k) => (ctx.E - k.toUInt64, gpr s reg)
    regProblems {} s r.final.data ++ alignProblems r ++
      lrProblems g ctx.ra (gpr ctx.entry .X29) r ++
      memProblems wins (cells.map fun (a, _) => (a, 8)) s r.final.data ++
      writeProblems (cells.map fun (a, _) => (a, 8)) r ++
      cells.filterMap fun (a, v) =>
        if load8 r.final.data.dmem a == some v then none else some s!"gpSaveProg: the slot at {a}"

/-- Where `va` points in the state `s`. -/
def vaDst (s : MachineData) (va : Addr) : UInt64 :=
  (match va.base with
    | .SP => sp s
    | .reg r => gpr s r) + toU64 va.disp

/-- `va_start` at `va` with the scratch pair `sc`, from the body state `s` (whose memory at the
destination is filled first): property 1 (`StartOps.clobbers`), 2 (the 32 bytes only, in final
memory and in every store; and every store inside one of the `va_list`'s valid `homes`: the
frame's body area, or a buffer outside the stack), 4, 6 (the body's row `bodyRow`, at every
instruction boundary of `va_start`) and the fields of `StartContract`. Every destination given is
one `Frame.vaOps` must accept, so a refusal is a failure. -/
def checkVaStart (g : Geometry) (ctx : Ctx) (wins homes : List Window) (bodyRow : Row)
    (s : MachineData) (va : Addr) (sc : Scratch) (mutate : Code → Code := id) :
    G (List String) := do
  let v ← match g.vaOps va sc with
    | .ok v => pure v
    | .error e => return [s!"va_start: Frame.vaOps refused {reprStr va} with {reprStr sc}: {e}"]
  let dst := vaDst s va
  let d ← fill s.dmem dst 32
  let s := { s with dmem := d }
  let p := mutate (vaStart v)
  let wins := wins ++ [(dst, 32)]
  match runP p s (atIndex p.length) with
  | .error e => return [s!"va_start: run failed: {e}"]
  | .ok r =>
    let s' := r.final.data
    let G := v.start.gpSize
    let want : List (Nat × Nat × UInt64) :=
      [(0, 8, ctx.E + v.start.stackOffset.toUInt64), (8, 8, ctx.E),
       (16, 8, ctx.E - (alignUp G 16).toUInt64), (24, 4, (0 - G.toUInt64) &&& 0xffffffff),
       (28, 4, 0)]
    let fields := want.filterMap fun (o, w, x) =>
      let got := if w == 8 then load8 s'.dmem (dst + o.toUInt64) else load4 s'.dmem (dst + o.toUInt64)
      if got == some x then none else some s!"va_start: the field at +{o} is {got}, not {x}"
    let cfi := (r.states.toList.flatMap fun st =>
      (rowProblems ctx bodyRow st.data).map (s!"va_start: CFI at pc {st.pc}: " ++ ·)).take 3
    return regProblems (StartOps.clobbers v.ops) s s' ++ memProblems wins [(dst, 32)] s s' ++
      writeProblems [(dst, 32)] r ++
      (writeProblems homes r).map ("va_start, outside the body area and the buffer: " ++ ·) ++
      alignProblems r ++ lrProblems g ctx.ra (gpr ctx.entry .X29) r ++ cfi ++ fields

/-- The `va_start` destinations for a frame of geometry `g`, each with its kind: its local slots
of at least 32 bytes and alignment 8, `sp + 0`, `sp + 16352`, `sp + 16360`, `sp + 32776`, with a
frame pointer `x29 − 4112` and `x29 − 2^24 − 16`, and a buffer outside the stack whose address
is in `x0` (a `va_list` passed by reference: a home in every shape, `empty` included). -/
def vaDests (c : FrameConfig) (g : Geometry) : List (String × Addr) :=
  (((List.range c.slots.length).filter fun i =>
      let sl := slotAt c.slots i
      sl.purpose != .outgoingArgs && 32 ≤ sl.size && 3 ≤ sl.log2Align).map
      fun i => ("a local slot", g.slotAddr i)) ++
    [("sp + 0", ⟨.SP, 0⟩), ("sp + 16352", ⟨.SP, 16352⟩), ("sp + 16360", ⟨.SP, 16360⟩),
     ("sp + 32776", ⟨.SP, 32776⟩)] ++
    (if g.fpToCfa.isSome then
      [("x29 - 4112", ⟨.reg .X29, -4112⟩), ("x29 - (2^24 + 16)", ⟨.reg .X29, -(2 ^ 24 + 16)⟩)]
    else []) ++
    [("a buffer through x0", ⟨.reg .X0, 0⟩)]

/-- Every kind of `vaDests`: each must be executed somewhere in a run. -/
def vaKinds : List String :=
  ["a local slot", "sp + 0", "sp + 16352", "sp + 16360", "sp + 32776", "x29 - 4112",
   "x29 - (2^24 + 16)", "a buffer through x0"]

/-- The frame's body area `[B + bodyBase, B + bodyBase + A_b)`, as a window. -/
def bodyWindow (g : Geometry) (ctx : Ctx) : Window :=
  ((g.bodyFromE ctx.E.toNat + g.bodyBase).toUInt64, g.A_b)

/-- The 32 bytes at `dst` lie inside one of `homes`. A `va_list` elsewhere on the stack is not a
valid use: below `sp` (AArch64 has no red zone), over the frame's own data (the record, the
saves, the general-purpose save area, which the unwind row and the epilogue read), or in the
caller's frame. Such a destination is not executed (nor counted). -/
def inHomes (homes : List Window) (dst : UInt64) : Bool :=
  homes.any fun (lo, n) => lo.toNat ≤ dst.toNat && dst.toNat + 32 ≤ lo.toNat + n

instance : Inhabited Scratch := ⟨⟨.X9, .X10⟩⟩

def scratchPairs : List Scratch :=
  [⟨.X9, .X10⟩, ⟨.X17, .X16⟩, ⟨.X11, .X15⟩, ⟨.X16, .X9⟩, ⟨.X14, .X13⟩]

/-- The va_start uses that went through `T` and directly, and the destination kinds executed,
over a run (coverage). -/
structure Stats where
  shapes : List Shape := []
  vaDirect : Nat := 0
  vaT : Nat := 0
  kinds : List String := []
  /-- The shapes in which a `va_start` ran. -/
  vaShapes : List Shape := []
  /-- Scenarios entered with pointer authentication enabled. -/
  pauth : Nat := 0
  deriving Inhabited

/-- The 8-byte cells the prologue's stack probes (`ldr xzr, [sp]`, milestone 21, step 21.3) read,
from its steps (`Geometry.prologue`), not from its code: `sp` after each move, `E − depth`, the
probe loop's after each of its pages, and the realigned body base `B` after the realignment. -/
def probeCells (g : Geometry) (E : UInt64) : List UInt64 := Id.run do
  let mut d : Nat := 0
  let mut realigned := false
  let mut out : Array UInt64 := #[]
  for st in g.prologue do
    match st with
    | .pushRecord n | .down n => d := d + n
    | .probeLoop q =>
      for i in [1:q + 1] do out := out.push (E - (d + 4096 * i).toUInt64)
      d := d + 4096 * q
    | .realign .. => realigned := true
    | .probe =>
      out := out.push (if realigned then (g.bodyFromE E.toNat).toUInt64 else E - d.toUInt64)
    | _ => pure ()
  return out.toList

/-- Map the probes' cells below the entry window with random bytes, as windows (so a change to
one is a write outside the region, and a load anywhere else in the frame still faults): what the
probes may read is the frame's own footprint, `[B, E)` (`EnterContract`'s stack), and a cell
outside it is reported. -/
def mapProbes (g : Geometry) (ctx : Ctx) (s : MachineData) (wins : List Window) :
    G (MachineData × List Window × List String) := do
  let B := (g.bodyFromE ctx.E.toNat).toUInt64
  let mut m := s.dmem
  let mut ws := wins
  let mut bad : List String := []
  for a in probeCells g ctx.E do
    unless B.toNat ≤ a.toNat && a.toNat + 8 ≤ ctx.E.toNat do
      bad := bad ++ [s!"a probe of {a} outside the frame [{B}, {ctx.E})"]
    unless ws.any fun w => inWin a w && inWin (a + 7) w do
      m ← fill m a 8
      ws := ws ++ [(a, 8)]
  return ({ s with dmem := m }, ws, bad)

/-- One scenario: a function entry, the prologue, a body state, both epilogues, `gpSaveProg`
alone, and `va_start` at every destination with a random scratch pair. -/
def scenario (c : CheckedFrameConfig) : G (List String × Stats) := do
  let g := geometry c.cfg
  let (ctx, s0, wins) ← entry
  let (s0, wins, badProbes) ← mapProbes g ctx s0 wins
  let en := enter c
  let (ps, s1) := checkEnter c ctx wins s0 en
  let some s1 := s1 | return (ps, {})
  let bodyRow := endRow cie en
  let sb ← bodyRandomise g ctx wins s1
  let epi := epilogue c
  let early := epilogue c (last := false)
  let mut out := badProbes ++ ps ++ checkEpi c ctx wins bodyRow sb epi ++
    checkEpi c ctx wins bodyRow sb early ++
    need ((endRow bodyRow early).same bodyRow) "the early epilogue does not restore the body's row" ++
    checkGpSave g ctx wins s0
  let mut st : Stats := { shapes := [g.shape], pauth := if s0.pauth.isSome then 1 else 0 }
  if g.start.isSome then
    -- the buffer a `va_list` may be passed by reference in, its address in `x0`
    let buf : UInt64 := 0x10000000 + 8 * (← below (2 ^ 20)).toUInt64
    let sv := setGpr s1 .X0 buf
    let homes := [bodyWindow g ctx, (buf, 32)]
    for (kind, va) in vaDests c.cfg g do
      if inHomes homes (vaDst sv va) then
        let sc ← pick scratchPairs
        out := out ++ (← checkVaStart g ctx wins homes bodyRow sv va sc)
        unless st.vaShapes.contains g.shape do st := { st with vaShapes := st.vaShapes ++ [g.shape] }
        if va.direct then st := { st with vaDirect := st.vaDirect + 1 }
        else st := { st with vaT := st.vaT + 1 }
        unless st.kinds.contains kind do st := { st with kinds := st.kinds ++ [kind] }
  return (out, st)

/-! ## Configurations -/

def calleeSaved : List CalleeSaved := CalleeSaved.all

def randSlot : G SlotSpec := do
  let size ← match ← below 7 with
    | 0 => pick [0, 1, 8, 16, 24, 32, 40, 48]
    | 1 => below 200
    | 2 => pick [4080, 4095, 4096, 4097]
    | 3 => pick [0x12340, 0xfff000, 0x1001230]
    | _ => below 64
  let log2Align ← match ← below 6 with
    | 0 => pick [5, 6, 7, 12]
    | _ => below 5
  let purpose : SlotPurpose ← match ← below 4 with
    | 0 => pure .outgoingArgs
    | _ => pure .local
  return { size, log2Align, purpose }

/-- A random static configuration. -/
def randConfig : G FrameConfig := do
  let mut slots : List SlotSpec := []
  for _ in [0:← below 4] do slots := slots ++ [← randSlot]
  let mut saved : List CalleeSaved := []
  for _ in [0:← below 7] do saved := saved ++ [← pick calleeSaved]
  let start ← if ← coin then pure (some ⟨← below 9, 8 * (← below 4)⟩) else pure none
  return { slots, saved, leaf := ← coin, framePointer := (← below 3) == 0, start }

/-- A fixed configuration of each shape, and the plan's cases. -/
def fixedConfigs : List (String × FrameConfig) :=
  [("empty", { leaf := true }),
   ("noRecord with saves and a save area",
    { leaf := true, saved := [.x19, .x20, .x21], start := some ⟨3, 0⟩ }),
   ("noRecord, save area only", { leaf := true, start := some ⟨1, 0⟩, slots := [{ size := 40 }] }),
   ("onePush, fp, P = 16, A_b = 32", { framePointer := true, slots := [{ size := 32 }] }),
   ("onePush, no fp", { slots := [{ size := 16 }], saved := [.x19] }),
   ("twoStep, out 8", { saved := [.x22], slots := [{ size := 8, purpose := .outgoingArgs }] }),
   ("twoStep, shifted",
    { framePointer := true, saved := [.x19, .x20, .x21, .x22], slots := [{ size := 0x12340 }],
      start := some ⟨2, 8⟩ }),
   ("twoStep, x16", { saved := [.x19], slots := [{ size := 0x1001230 }] }),
   ("realigned 32 above out 8",
    { slots := [{ size := 8, purpose := .outgoingArgs }, { size := 32, log2Align := 5 }],
      start := some ⟨7, 0⟩ }),
   ("realigned 4096",
    { leaf := true, saved := [.x28, .x27], slots := [{ size := 64, log2Align := 12 }] }),
   ("variadic, fp, big local",
    { framePointer := true, slots := [{ size := 40000 }, { size := 32 }], start := some ⟨0, 16⟩ }),
   ("variadic, fp, 16 MiB local",
    { framePointer := true, slots := [{ size := 2 ^ 24 + 4096 }], start := some ⟨1, 0⟩ }),
   ("empty, variadic, NGRN 8", { leaf := true, start := some ⟨8, 0⟩ }),
   ("onePush, variadic, NGRN 8",
    { framePointer := true, slots := [{ size := 32 }], start := some ⟨8, 0⟩ })]

def checked (cfg : FrameConfig) : Option CheckedFrameConfig :=
  match cfg.checked with
  | .ok c => some c
  | .error _ => none

/-! ## Deliberately broken fragments: each must be reported -/

/-- `p` with each single reload `ldr r, [sp, #k]` of `r` replaced by `add x16, x16, #0`, and the
number replaced. -/
def dropReload (r : XReg) (p : Code) : Code × Nat :=
  p.foldr (init := ([], 0)) fun d (acc, n) =>
    match d with
    | .instr ⟨.W64, .LDR (.low (.reg r') .W64) _⟩ =>
      if r' == r then (addImm (xs .X16) (xs .X16) 0 :: acc, n + 1) else (d :: acc, n)
    | _ => (d :: acc, n)

/-- `f` with `d` before its first directive, its CFI moved along (so the inserted instruction's
boundary has the entry row). -/
def prependInstr (f : AArch64Asm.Fragment) (d : Directive) : AArch64Asm.Fragment :=
  { f with
    prog := d :: f.prog
    cfi := f.cfi.map fun (k, x) => (k + 1, x)
    cfi_le e he := by
      obtain ⟨⟨k, x⟩, hk, rfl⟩ := List.mem_map.mp he
      simpa using f.cfi_le _ hk
    tlsdescCalls := f.tlsdescCalls.map fun (k, l) => (k + 1, l)
    tlsdescCalls_lt m hm := by
      obtain ⟨⟨k, l⟩, hk, rfl⟩ := List.mem_map.mp hm
      simpa using f.tlsdescCalls_lt _ hk }

/-- The checks report problems for a broken fragment on at least one of a few states. -/
def negatives : G (List (String × Bool)) := do
  let cfg : FrameConfig :=
    { framePointer := true, saved := [.x19, .x20, .x21],
      slots := [{ size := 48 }, { size := 8, purpose := .outgoingArgs }], start := some ⟨2, 0⟩ }
  let some c := checked cfg | return [("configs", false)]
  let some cl := checked { leaf := true, saved := [.x19] } | return [("configs", false)]
  let some cv := checked { leaf := true, start := some ⟨7, 0⟩ } | return [("configs", false)]
  let g := geometry cfg
  let mut found : Array Bool := #[]
  let mut clean := true
  for _ in [0:6] do
    let mut hits : Array Bool := #[]
    let (ctx, s0, wins) ← entry
    let en := enter c
    let s1 := (checkEnter c ctx wins s0 en).2.getD s0
    let bodyRow := endRow cie en
    let sb ← bodyRandomise g ctx wins s1
    let mutCfi (f : AArch64Asm.Fragment) (h : CfiDirective → CfiDirective) : AArch64Asm.Fragment :=
      { f with
        cfi := f.cfi.map fun (k, d) => (k, h d)
        cfi_le e he := by
          obtain ⟨⟨k, d⟩, hk, rfl⟩ := List.mem_map.mp he
          simpa using f.cfi_le _ hk }
    -- a wrong .cfi_offset
    hits := hits.push !(checkEnter c ctx wins s0 (mutCfi en fun
      | .offset r o => if r == 19 then .offset r (o - 8) else .offset r o
      | d => d)).1.isEmpty
    -- a wrong .cfi_def_cfa_offset
    hits := hits.push !(checkEnter c ctx wins s0 (mutCfi en fun
      | .defCfaOffset o => .defCfaOffset (o + 16) | d => d)).1.isEmpty
    -- a prologue claiming no clobbers
    hits := hits.push !(checkEnter c ctx wins s0 { en with clobbers := {} }).1.isEmpty
    -- the epilogue with its reload of x21 alone replaced by `add x16, x16, #0` (the same size,
    -- writing only x16, which it clobbers anyway): the x21 restoration check must report it
    let (noX21, k) := dropReload .X21 (epilogue c).prog
    hits := hits.push (k == 1 && (checkEpi c ctx wins bodyRow sb
      { epilogue c with
        prog := noX21
        cfi := (epilogue c).cfi.filter (·.1 ≤ noX21.length)
        cfi_le e he := by simpa using (List.mem_filter.mp he).2
        tlsdescCalls := []
        tlsdescCalls_lt := by simp }).contains
        "x21 is not restored")
    -- an adjustment leaving sp misaligned without accessing memory
    let mis := allocProg 8 ++ deallocProg 8
    hits := hits.push (match runP mis sb (atIndex mis.length) with
      | .ok r => !(alignProblems r).isEmpty
      | .error _ => false)
    -- the va_list in the first local slot; a byte span in the frame outside it, at sp + o
    let slot := g.slotAddr 0
    let dst := vaDst s1 slot
    let o : Nat := ((List.range 8).map (8 * ·)).find? (fun (o : Nat) =>
      let a := sp s1 + o.toUInt64
      !(dst.toNat < a.toNat + 8 && a.toNat < dst.toNat + 32)) |>.getD 0
    let sc : Scratch := ⟨.X9, .X10⟩
    -- the unbroken va_start passes, so each broken one below is caught by its own defect
    let cleanPs ← checkVaStart g ctx wins [bodyWindow g ctx] bodyRow s1 slot sc
    clean := clean && cleanPs.isEmpty
    -- a va_start storing another start's va_list
    let bad ← checkVaStart g ctx wins [bodyWindow g ctx] bodyRow s1 slot sc fun _ =>
      Varargs.start ⟨5, 24⟩ ((g.vaOps slot sc).toOption.map (·.ops) |>.getD default)
    hits := hits.push !bad.isEmpty
    -- a store outside the region (an extra store of x9 at sp + o)
    hits := hits.push !(← checkVaStart g ctx wins [bodyWindow g ctx] bodyRow s1 slot sc fun p =>
      p ++ [strX .X9 .SP (o : Int)]).isEmpty
    -- a store outside the region of the value already there (memory ends unchanged)
    hits := hits.push !(← checkVaStart g ctx wins [bodyWindow g ctx] bodyRow s1 slot sc fun p =>
      p ++ [ldrSp .X9 o, strSp .X9 o]).isEmpty
    -- a va_start that moves the CFA's base x29 and puts it back
    hits := hits.push !(← checkVaStart g ctx wins [bodyWindow g ctx] bodyRow s1 slot sc fun p =>
      [subImm (xs .X29) (xs .X29) 16, addImm (xs .X29) (xs .X29) 16] ++ p).isEmpty
    -- a required destination Frame.vaOps refuses (here, through an invalid scratch pair)
    hits := hits.push !(← checkVaStart g ctx wins [bodyWindow g ctx] bodyRow s1 slot ⟨.X9, .X9⟩).isEmpty
    -- with pointer authentication enabled: an accidental `paciasp` in the prologue (with a
    -- record, and recordless), and an accidental `autiasp` in the epilogue
    let (pctx, ps0, pwins) ← entry (pauth := some true)
    let paciasp : Directive := .instr ⟨.W64, .PACISP .A⟩
    let autiasp : Directive := .instr ⟨.W64, .AUTISP .A⟩
    hits := hits.push !(checkEnter c pctx pwins ps0 (prependInstr en paciasp)).1.isEmpty
    hits := hits.push !(checkEnter cl pctx pwins ps0 (prependInstr (enter cl) paciasp)).1.isEmpty
    let ps1 := (checkEnter c pctx pwins ps0 en).2.getD ps0
    let psb ← bodyRandomise g pctx pwins ps1
    hits := hits.push !(checkEpi c pctx pwins bodyRow psb
      (prependInstr (epilogue c) autiasp)).isEmpty
    -- a recordless prologue that spills LR into x7's save-area cell (with a CFI rule recovering
    -- it from there), changes x30, reloads it and then stores x7 there: only the direct live-LR
    -- check sees x30 change
    let ev := enter cv
    let k := (geometry cv.cfg).N - 8
    let n := ev.prog.length
    let spill : AArch64Asm.Fragment :=
      { ev with
        prog := ev.prog ++ [strSp .X30 k, addImm (xs .X30) (xs .X30) 4, ldrSp .X30 k, strSp .X7 k]
        cfi := ev.cfi ++ [(n + 1, .offset 30 (-8)), (n + 3, .restore 30)]
        cfi_le e he := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | rfl | rfl
          · exact ev.cfi_le_of_le (by simp) e he
          · simp [n]
          · simp [n]
        tlsdescCalls_lt := ev.tlsdescCalls_lt_of_le (by simp) }
    hits := hits.push !(checkEnter cv ctx wins s0 spill).1.isEmpty
    -- an epilogue not declaring a register it reloads
    let epi := epilogue c
    hits := hits.push !(checkEpi c ctx wins bodyRow sb
      { epi with clobbers := { epi.clobbers with xregs := epi.clobbers.xregs.erase .X19 } }).isEmpty
    found := if found.isEmpty then hits else (found.zip hits).map fun (x, y) => x || y
  let names := ["wrong .cfi_offset", "wrong .cfi_def_cfa_offset", "undeclared prologue clobbers",
    "missing reload", "misaligned sp with no access", "wrong va_list", "store outside the region", "store of the old value outside the region",
    "x29 moved and restored in va_start", "required va_start destination refused",
    "paciasp in the prologue, pointer authentication on",
    "paciasp in a recordless prologue, pointer authentication on",
    "autiasp in the epilogue, pointer authentication on",
    "recordless LR spilled, changed and reloaded", "undeclared epilogue clobbers"]
  let mut res := names.zip found.toList ++ [("(the unbroken va_start in the negative frame passes)", clean)]
  if names.length != found.size then res := res ++ [("negative test count", false)]
  return res

/-! ## The register-result blocks (step 19.2) -/

/-- The public register-result fragments on registers `d`, `a`, `b`, a condition and a
value. -/
def resultBlocks (d a b : XReg) (cc : CondCode) (v : UInt64) :
    List (String × AArch64Asm.Verified Unit) :=
  (OpWidth.all.flatMap fun w =>
    [(s!"bswap {reprStr w}", Builtin.bswap w d a), (s!"clz {reprStr w}", Builtin.clz w d a),
     (s!"ctz {reprStr w}", Builtin.ctz w d a)]) ++
  ([RegWidth.W32, .W64].flatMap fun w =>
    [(s!"gpr {reprStr cc}", Select.gpr cc w d a), (s!"csel {reprStr cc}", Select.csel cc w d a b),
     (s!"movImm {v}", Const.movImm w d (BitVec.ofNat _ v.toNat))])

/-- The problems of running `p` from `s` with declared clobbers `cl`: changes outside `cl`, any
store, any change of memory, and `sp` misaligned. -/
def codeProblems (name : String) (p : Code) (cl : AArch64Asm.Clobbers) (s : MachineData) :
    List String :=
  match runP p s (atIndex p.length) with
  | .error e => [s!"{name}: the run failed ({e})"]
  | .ok r =>
    (regProblems cl s r.final.data ++
      (if r.writes.isEmpty then [] else ["a store was executed"]) ++
      (if r.final.data.dmem == s.dmem then [] else ["memory changed"]) ++
      alignProblems r).map (s!"{name}: " ++ ·)

/-- The problems of a fragment writing `dst`, with declared clobbers `cl` and code `p`, from
`s`: `cl` is not exactly `dst` (written out here, not through `dstClobbers`: no NZCV, no `sp`,
no other register), or `p` has a problem of `codeProblems` against that set. -/
def resultProblems (name : String) (cl : AArch64Asm.Clobbers) (p : Code) (dst : XReg)
    (s : MachineData) : List String :=
  let expected : AArch64Asm.Clobbers := { xregs := [dst], sp := false, nzcv := false }
  (if cl == expected then []
   else [s!"{name}: declares clobbers {reprStr cl}, not just {reprStr dst}"]) ++
  codeProblems name p expected s

/-- A random state for the register-result blocks: random registers, NZCV and `tpidr_el0`, `sp`
aligned, memory filled around `sp` and around `x0`. -/
def resultState : G MachineData := do
  let mut regs : Reg64s := {}
  for r in xregs do regs := regs.setXReg r (← rand).toBitVec
  regs := { regs with SP := ((← rand) &&& 0x0000_7fff_ffff_fff0) + 0x10000 }
  let m ← fill {} (regs.SP - 128) 256
  let m ← fill m (regs.getXReg .X0 - 64) 128
  let unknownMem ← randUnknown m
  return { regs, status := ← randFlags, tpidrEL0 := ← rand, excl := ← randMonitor, dmem := m,
           unknownMem }

def resultRuns (n : Nat) : G (List String) := do
  let mut out : List String := []
  for _ in [0:n] do
    let s ← resultState
    let d := xreg (← below 31)
    let a ← if (← below 4) == 0 then pure d else pure (xreg (← below 31))
    let b ← if (← below 4) == 0 then pure a else pure (xreg (← below 31))
    let cc := Select.allCondCodes.getD (← below 16) .AL
    let v ← rand
    for (name, f) in resultBlocks d a b cc v do
      out := out ++ resultProblems name f.clobbers f.prog d s
  return out.take 20

/-- Broken register-result blocks: each must be reported on some state. -/
def resultNegatives : G (List (String × Bool)) := do
  let mut hits : Array Bool := #[false, false, false, false]
  let d : XReg := .X3
  let dOnly : AArch64Asm.Clobbers := { xregs := [d] }
  for _ in [0:6] do
    let s ← resultState
    let other : XReg := .X9
    -- a `bswap` that also writes another register
    let bad₁ := Builtin.bswapProg .w32 d .X4 ++ [addImm (xs other) (xs other) 1]
    -- a `csel` that sets the flags (`cmp x4, #1` before it). With `x4 = 0` and NZCV clear on
    -- entry, the comparison sets N, so NZCV always changes.
    let sFlags := { s with regs := s.regs.setXReg .X4 0, status := ⟨false, false, false, false⟩ }
    let bad₂ := [Emit.ins (.SUBS_e (.low .XZR .W64) (.low (.reg .X4) .W64)
      (.imm ⟨.int64 1, .S0⟩))] ++ Select.gprProg .EQ .W64 d .X4
    -- a `movImm` followed by a store of the value already in the slot at `sp`: memory and
    -- every register outside `dst` end unchanged, so only the store check can see it
    let bad₃ := Const.movImmProg .W64 d 5#64 ++ [ldrSp d 0, strSp d 0]
    -- `Select.gpr`'s code, declaring NZCV clobbered as well
    let bad₄ :=
      resultProblems "" { xregs := [d], nzcv := true } (Select.gpr .EQ .W64 d .X4).prog d s
    hits := #[hits[0]! || !(codeProblems "" bad₁ dOnly s).isEmpty,
      hits[1]! || codeProblems "" bad₂ dOnly sFlags == [": NZCV changed but is not clobbered"],
      hits[2]! || codeProblems "" bad₃ dOnly s == [": a store was executed"],
      hits[3]! || bad₄.length == 1 && (bad₄.headD "").startsWith ": declares clobbers "]
  return [("bswap writing another register", hits[0]!), ("csel setting the flags", hits[1]!),
    ("movImm storing the value already in memory", hits[2]!),
    ("gpr declaring NZCV clobbered", hits[3]!)]
/-! ## Block copy and block set (milestone 19, step 19.5)

`Block.copy` and `Block.set` (`AArch64Asm.Block.Code`) are run from random states and random
accepted requests, checking what `CopyArgs.spec` and `SetArgs.spec` state: the clobbers
(`Clobbers.Agree`, so `sp`, NZCV, `tpidr_el0` and the pointer-authentication state kept), no
store outside the destination's `n` bytes and no other byte changed, and the destination's
bytes (the source's, or `n` copies of the fill byte). -/

namespace Blocks

open AArch64Asm.Block Kraken.Stack

/-- A displacement of each class: zero, `add`/`sub` of 12 bits, the scaled and unscaled
offsets, `movz`/`movk` of 20 bits, and any 64-bit value. -/
def disp : G Int := do
  match ← below 6 with
  | 0 => return 0
  | 1 => return ((← below 4096 : Nat) : Int)
  | 2 => return -(((← below 4095 : Nat) : Int) + 1)
  | 3 => return ((← below 1024 : Nat) : Int) - 512
  | 4 => return ((← below (2 ^ 20) : Nat) : Int) - 2 ^ 19
  | _ => return ((← rand).toNat : Int) - 2 ^ 63

/-- A random register. -/
def anyReg : G XReg := return xreg (← below 31)

def base : G XRegOrSp := do
  if (← below 5) == 0 then return .SP else return .reg (← anyReg)

def u64 (i : Int) : UInt64 := UInt64.ofBitVec (BitVec.ofInt 64 i)

/-- The window of `n` bytes at `a` with `g` guard bytes on each side. -/
def guarded (a : UInt64) (n g : Nat) : Window := (a - g.toUInt64, n + 2 * g)

/-- Two windows are disjoint (modulo `2 ^ 64`). -/
def apart (w v : Window) : Bool :=
  !(w.2 > 0 && v.2 > 0 && (inWin v.1 w || inWin w.1 v))

/-- A base value: `sp` 16-byte aligned, a register anywhere. -/
def baseValue (b : XRegOrSp) : G UInt64 := do
  let v := (← rand)
  return if b == .SP then v &&& ~~~15 else v

/-- A displacement from base value `V` whose target is a multiple of `align`, and the target. -/
def target (V : UInt64) (align : Nat) : G (Int × UInt64) := do
  let d ← disp
  let t := V + u64 d
  let r := (t.toNat % align : Nat)
  return (d - r, t - r.toUInt64)

/-- The register state: random, with `regs` set. -/
def regsWith (sets : List (XRegOrSp × UInt64)) : G Reg64s := do
  let mut regs : Reg64s := {}
  for r in xregs do regs := regs.setXReg r (← rand)
  regs := { regs with SP := (← rand) &&& ~~~15 }
  for (b, v) in sets do
    regs := match b with
      | .SP => { regs with SP := v }
      | .reg r => regs.setXReg r v
  return regs

def stateWith (regs : Reg64s) (m : DataMem) : G MachineData := do
  let pa ← coin
  let key : G (BitVec 128) := return ((← rand).toNat * 2 ^ 64 + (← rand).toNat : Nat)
  let pauthState : Option PAuth ←
    if pa then pure (some (pauthWith (← key) (← key)))
    else pure none
  let excl ← randMonitor
  let unknownMem ← randUnknown m
  return { regs, status := ← randFlags, tpidrEL0 := ← rand, pauth := pauthState, excl, dmem := m,
           unknownMem }

def bytesAt (m : DataMem) (a : UInt64) (n : Nat) : List (Option UInt8) :=
  (List.range n).map fun i => m.get? (a + i.toUInt64).toBitVec

/-- A size: small, around the unrolled limit, or large (the loop's). -/
def size : G Nat := do
  match ← below 4 with
  | 0 => below 64
  | 1 => below 513
  | 2 => return 400 + (← below 200)
  | _ => below 2000

/-- The signed 64-bit value of `x` (a displacement from one address to another). -/
def toInt64 (x : UInt64) : Int := x.toBitVec.toInt

/-- The windows of `w` split where it crosses `2 ^ 64`, as Kraken splits a store's span. -/
def linear (w : Window) : List Window :=
  if w.1.toNat + w.2 ≤ 2 ^ 64 then [w]
  else [(w.1, 2 ^ 64 - w.1.toNat), (0, w.1.toNat + w.2 - 2 ^ 64)]

/-- A problem found, tagged with the check that found it (`regs`; `sp`, `nzcv`, `excl` and
`unknown` for a changed part, `sp-decl`, `nzcv-decl`, `excl-decl` and `unknown-decl` for a
declared clobber; `state`, `mem`, `write`, `align`, `bytes`, `run`), so that a negative test can
require its own checks. -/
abbrev Problem := String × String

/-- What one run gives: its problems, and what it exercised. -/
structure Outcome where
  problems : List Problem := []
  accepted : Bool := false
  /-- Code ran (`n > 0`). -/
  nonempty : Bool := false
  loop : Bool := false
  /-- An access ran directly through an `sp` base. -/
  directSp : Bool := false
  via : Bool := false
  /-- The fill kind, for a nonempty set: `imm` only for a nonzero immediate. -/
  fill : Option Fill := none

def guardBytes : Nat := 64

/-- Property 1, each part tagged: the parts of `Clobbers.Agree` (`A64AgreeParts.parts`), the
registers as `Agree` checks them, and every other part compared unconditionally, with the
fragment declaring none of them clobbered (the block never writes them). Each change is reported
once (Codex's round 4). -/
def blockRegProblems (cl : Clobbers) (s s' : MachineData) : List Problem :=
  (A64AgreeParts.regParts cl s s').filterMap A64AgreeParts.Part.problem? ++
  (A64AgreeParts.stateParts cl s s').flatMap fun p =>
    (if p.flag then (need (!p.declared) s!"{p.name} declared clobbered").map (p.tag ++ "-decl", ·)
     else []) ++
    (need p.same s!"{p.name} changed").map (p.tag, ·)

/-- Run `prog` (declaring `cl`) from `s`, with `wins` filled and only `dst` writable (split
where it wraps); with `alignSp` false (an entry `sp` deliberately misaligned), `sp` is not
required aligned along the run, only unchanged. -/
def checkRun (prog : Code) (cl : Clobbers) (s : MachineData) (wins : List Window) (dst : Window)
    (expect : List (Option UInt8)) (alignSp := true) : List Problem :=
  match runP prog s (atIndex prog.length) with
  | .error e => [("run", s!"run failed: {e}")]
  | .ok r =>
    let s' := r.final.data
    blockRegProblems cl s s' ++ (memProblems wins [dst] s s').map ("mem", ·) ++
      (writeProblems (linear dst) r).map ("write", ·) ++
      (if alignSp then (alignProblems r).map ("align", ·) else []) ++
      (need (bytesAt s'.dmem dst.1 dst.2 == expect)
        "the destination does not hold the expected bytes").map ("bytes", ·)

/-- A random copy request and state; `mutate` breaks the fragment (for the negative tests: it
consumes no randomness, so the same seed gives the same request, state and memory). -/
def copyCase (mutate : CopyArgs → Fragment → Option Fragment := fun _ f => some f) :
    G Outcome := do
  let n ← size
  let align := 1 + (← below 16)
  let misaligned ← coin
  let loopThreshold ← if ← coin then pure (n + 1) else below (n + 1)
  let addr ← if (← below 4) == 0 then pure none else pure (some (← anyReg, ← anyReg))
  let count ← if (← below 4) == 0 then pure none else pure (some (← anyReg))
  let dr := (← anyReg, ← anyReg)
  let bs ← base
  let bd ← if (← below 4) == 0 then pure bs else base
  let Vs ← baseValue bs
  let Vd ← if bd == bs then pure Vs else baseValue bd
  let (ds, S) ← target Vs align
  let (dd₀, D₀) ← target Vd align
  -- the destination apart from the source: moved past it, its displacement from its own base
  let (dd, D) :=
    if apart (guarded S n guardBytes) (guarded D₀ n guardBytes) then (dd₀, D₀)
    else
      let k := ((n + 4 * guardBytes + align - 1) / align) * align
      let D := S + k.toUInt64
      (toInt64 (D - Vd), D)
  let a : CopyArgs :=
    { n, align, src := ⟨bs, ds⟩, dst := ⟨bd, dd⟩, data := dr, addr, count, loopThreshold,
      misaligned, loopLabel := ".Lblock_copy" }
  if !a.ok then return {}
  let wS := guarded S n guardBytes
  let wD := guarded D n guardBytes
  let m ← fill ∅ wS.1 wS.2
  let m ← fill m wD.1 wD.2
  let regs ← regsWith [(bs, Vs), (bd, Vd)]
  let s ← stateWith regs m
  let some f := mutate a a.frag | return {}
  let unrolled := a.n != 0 && !a.useLoop
  return { problems := checkRun f.prog f.clobbers s [wS, wD] (D, n) (bytesAt m S n),
           accepted := true, nonempty := a.n != 0, loop := a.useLoop,
           directSp := unrolled && ((bs == .SP && !a.srcVia) || (bd == .SP && !a.dstVia)),
           via := unrolled && (a.srcVia || a.dstVia) }

/-- A random set request and state (`mutate` as for `copyCase`); with `unaliased`, a fill
register is never the destination base. -/
def setCase (mutate : SetArgs → Fragment → Option Fragment := fun _ f => some f)
    (unaliased := false) : G Outcome := do
  let n ← size
  let align := 1 + (← below 16)
  let misaligned ← coin
  let loopThreshold ← if ← coin then pure (n + 1) else below (n + 1)
  let addr ← if (← below 4) == 0 then pure none else pure (some (← anyReg))
  let count ← if (← below 4) == 0 then pure none else pure (some (← anyReg))
  let dr ← anyReg
  let r0 ← below 4
  let rb ← rand
  let b : UInt8 := if r0 == 0 then 0 else rb.toUInt8
  let fill' : Fill ← match ← below 3 with
    | 0 => pure .zero
    | 1 => pure (.imm b)
    | _ => pure (.reg (← anyReg))
  let b := if fill' == .zero then 0 else b
  let bd ← base
  let aliased := match fill', bd with
    | .reg r, .reg r' => r == r'
    | _, _ => false
  if unaliased && aliased then return {}
  -- a fill register equal to the destination base holds both
  let Vd ← if aliased then pure (UInt64.ofBitVec (rep8 b)) else baseValue bd
  let (dd, D) ← target Vd align
  let a : SetArgs :=
    { n, align, dst := ⟨bd, dd⟩, fill := fill', data := dr, addr, count, loopThreshold,
      misaligned, loopLabel := ".Lblock_set" }
  if !a.ok then return {}
  let wD := guarded D n guardBytes
  let m ← fill ∅ wD.1 wD.2
  let fsets : List (XRegOrSp × UInt64) := match fill' with
    | .reg r => [(.reg r, UInt64.ofBitVec (rep8 b))]
    | _ => []
  let regs ← regsWith ((bd, Vd) :: fsets)
  let s ← stateWith regs m
  let some f := mutate a a.frag | return {}
  let unrolled := a.n != 0 && !a.useLoop
  return { problems := checkRun f.prog f.clobbers s [wD] (D, n) (List.replicate n (some b)),
           accepted := true, nonempty := a.n != 0, loop := a.useLoop,
           directSp := unrolled && bd == .SP && !a.dstVia, via := unrolled && a.dstVia,
           fill := if a.n == 0 then none
             else match fill' with | .imm 0 => some .zero | f => some f }

/-! ### Negative tests

Each broken variant runs on the same input as a clean baseline (the same seed), which must pass,
and must be reported by the check it targets. -/

/-- A clobber the code writes, not declared. -/
def undeclared (cl : Clobbers) (r : XReg) : Clobbers := { cl with xregs := cl.xregs.erase r }

/-- `cmp x0, #1`: NZCV changes. -/
def cmpX0 : Directive := Emit.ins (.SUBS_e (.low .XZR .W64) (Frame.xs .X0) (Frame.imm12 1))

/-- `clrex`: a marked exclusive monitor opens. -/
def clrex : Directive := Emit.ins .CLREX

/-- `x_d := unknownProbe; strb w_d, [x_d]`, through the clobbered `x_d`: the UNKNOWN byte there
becomes known (Kraken's `MachineData.write`). -/
def storeUnknown (d : XReg) : Code :=
  Frame.movInto d unknownProbe.toNat ++ [store .b1 ⟨.reg d, 0⟩ 0 (.reg d) (.reg d)]

/-- `add sp, sp, #16`: `sp` moves, staying aligned. -/
def bumpSp : Directive := Frame.addImm (.low .SP .W64) (.low .SP .W64) 16

/-- The guard byte just past the destination's end, through the loop's advanced destination
pointer `x_t` (`k = n % w` below the end), loaded into the clobbered `x_d` and stored back
unchanged: only the write trace sees it. -/
def rewriteGuard (t d : XReg) (k : Nat) : Code :=
  [load .b1 ⟨.reg t, k⟩ 0 d d, store .b1 ⟨.reg t, k⟩ 0 (.reg d) (.reg d)]

/-- A broken variant: its name, the check it targets, and the baseline's and the variant's runs
from one seed (`none` when the variant does not apply to that seed's input). -/
structure Negative where
  name : String
  /-- The checks that must all report the variant. -/
  tags : List String
  run : UInt64 → Option (Outcome × Outcome)

def copyNeg (name : String) (tags : List String) (m : CopyArgs → Fragment → Option Fragment) :
    Negative :=
  { name, tags, run := fun seed =>
      let hit := (copyCase m).run' seed
      if hit.accepted then some ((copyCase).run' seed, hit) else none }

def setNeg (name : String) (tags : List String) (m : SetArgs → Fragment → Option Fragment)
    (unaliased := false) : Negative :=
  { name, tags, run := fun seed =>
      let hit := (setCase m unaliased).run' seed
      if hit.accepted then some ((setCase (unaliased := unaliased)).run' seed, hit) else none }

/-- The broken variants. Each applies to nonempty runs only. -/
def negatives : List Negative := [
  copyNeg "undeclared data register" ["regs"] fun a f =>
    if a.n = 0 then none else some { f with clobbers := undeclared f.clobbers a.data.1 },
  setNeg "NZCV changed" ["nzcv"] fun a f =>
    if a.n = 0 then none
    else some { f with
      prog := f.prog ++ [cmpX0]
      cfi_le := f.cfi_le_of_le (by simp)
      tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) },
  setNeg "NZCV changed and declared clobbered" ["nzcv", "nzcv-decl"] fun a f =>
    if a.n = 0 then none
    else some { f with
      prog := f.prog ++ [cmpX0]
      clobbers := { f.clobbers with nzcv := true }
      cfi_le := f.cfi_le_of_le (by simp)
      tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) },
  setNeg "exclusive monitor opened" ["excl"] fun a f =>
    if a.n = 0 then none
    else some { f with
      prog := f.prog ++ [clrex]
      cfi_le := f.cfi_le_of_le (by simp)
      tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) },
  copyNeg "exclusive monitor opened and declared clobbered" ["excl", "excl-decl"] fun a f =>
    if a.n = 0 then none
    else some { f with
      prog := f.prog ++ [clrex]
      clobbers := { f.clobbers with excl := true }
      cfi_le := f.cfi_le_of_le (by simp)
      tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) },
  copyNeg "UNKNOWN byte stored to" ["unknown"] fun a f =>
    if a.n = 0 then none else some { f with
      prog := f.prog ++ storeUnknown a.data.1
      cfi_le := f.cfi_le_of_le (by simp)
      tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) },
  setNeg "UNKNOWN bytes declared clobbered" ["unknown-decl"] fun a f =>
    if a.n = 0 then none else some { f with clobbers := { f.clobbers with unknown := true } },
  copyNeg "sp moved (aligned) and declared clobbered" ["sp", "sp-decl"] fun a f =>
    if a.n = 0 then none
    else some { f with
      prog := f.prog ++ [bumpSp]
      clobbers := { f.clobbers with sp := true }
      cfi_le := f.cfi_le_of_le (by simp)
      tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) },
  copyNeg "guard byte past the destination rewritten with its own value" ["write"] fun a f =>
    if a.useLoop then
      some { f with
        prog := f.prog ++ rewriteGuard a.addrRegs.2 a.data.1 (a.n % a.loopSz.bytes)
        cfi_le := f.cfi_le_of_le (by simp)
        tlsdescCalls_lt := f.tlsdescCalls_lt_of_le (by simp) }
    else none,
  -- the fill register (never the destination base here) off by one during the stores
  setNeg "wrong fill byte" ["bytes"] (unaliased := true) fun a f => match a.fill with
    | .reg r => if a.n = 0 then none else
      some { f with
        prog := Frame.addImm (Frame.xs r) (Frame.xs r) 1 :: f.prog ++
          [Frame.subImm (Frame.xs r) (Frame.xs r) 1]
        cfi_le := f.cfi_le_of_le (by simp; omega)
        tlsdescCalls := []
        tlsdescCalls_lt := by simp }
    | _ => none]

/-- Run each negative from `k` seeds after `seed`: the baseline must pass and the variant must
be reported by its own check, at least once per variant. -/
def negativeProblems (k : Nat) (seed : UInt64) : List String := Id.run do
  let mut out : Array String := #[]
  for ng in negatives do
    let mut seed := seed
    let mut hits := 0
    for _ in [0:k] do
      seed := (rand.run seed).2
      if let some (b, h) := ng.run seed then
        if !b.problems.isEmpty then
          out := out.push s!"negative {ng.name}: the baseline failed: {b.problems.take 2}"
        else if ng.tags.all fun t => h.problems.any (·.1 == t) then hits := hits + 1
    if hits == 0 then
      out := out.push s!"negative test not detected by its checks ({ng.tags}): {ng.name}"
  return out.toList.map ("a64 block invariants (blocks): " ++ ·)

/-! ### Fixed cases -/

/-- A fixed state: `wins` filled and registers drawn from a fixed seed, then `sets` applied
(`sp` among them). -/
def fixedState (sets : List (XRegOrSp × UInt64)) (wins : List Window) : MachineData :=
  (do
    let mut m : DataMem := ∅
    for w in wins do m ← fill m w.1 w.2
    stateWith (← regsWith sets) m).run' 0x9e3779b97f4a7c15

/-- A misaligned entry `sp` (8 modulo 16). -/
def badSp : UInt64 := 0x7ff000001008

/-- Kraken's diagnostic for its `.unaligned_sp` effect at `sp` (`Effects.run`). -/
def unalignedSpFault (sp : UInt64) : String :=
  match (Kraken.Effects.unaligned_sp (Data := MachineData) sp.toBitVec).run 0 with
  | .error e => e
  | .ok _ => ""

/-- An excluded run must stop at Kraken's `sp` alignment check (the entry `sp` is never moved
before the first access), not at any other fault. -/
def excludedProblems (r : Except String Run) (sp : UInt64) : List String :=
  match r with
  | .error e => need (e == unalignedSpFault sp)
      s!"the excluded run faulted with {e}, not with {unalignedSpFault sp}"
  | .ok _ => ["the excluded run did not fault"]

/-- The decidable part of `CopyArgs.pre`: the length and `spPre`. -/
def copyPreCond (a : CopyArgs) (g : CopyGhost) (s : MachineData) : Bool :=
  g.bs.length == a.n && decide (a.spPre s)

/-- `copyPreCond` and the separation of the windows (which `fixedState` builds) give
`CopyArgs.pre`. -/
theorem copy_pre_of (a : CopyArgs) (g : CopyGhost) (s : MachineData)
    (h : copyPreCond a g s = true)
    (hm : s.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Owned a.n (a.dst.val s) ⋆ g.R) :
    a.pre g s := by
  simp only [copyPreCond, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, h.2, hm⟩

/-- The decidable part of `SetArgs.pre`: the fill for a nonempty set, and `spPre`. -/
def setPreCond (a : SetArgs) (g : SetGhost) (s : MachineData) : Bool :=
  decide (a.n ≠ 0 → a.fill.Holds g.b s) && decide (a.spPre s)

/-- `setPreCond` and the separation of the window give `SetArgs.pre`. -/
theorem set_pre_of (a : SetArgs) (g : SetGhost) (s : MachineData)
    (h : setPreCond a g s = true) (hm : s.dmem =⋆ Owned a.n (a.dst.val s) ⋆ g.R) :
    a.pre g s := by
  simp only [setPreCond, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2, hm⟩

/-- A copy from `S` to `D` in state `s` (with the windows around both mapped): `admitted` is
what the decidable part of `CopyArgs.pre` must give (`copyPreCond`, which with the separation
`fixedState` builds is `pre`, `copy_pre_of`); an admitted run must pass every check (`sp`
unchanged, not required aligned when `aligned` is false), and an excluded one must stop at
Kraken's `sp` alignment check. -/
def fixedCopy (name : String) (a : CopyArgs) (sets : List (XRegOrSp × UInt64)) (S D : UInt64)
    (admitted : Bool) (aligned := true) : List String :=
  let wS := guarded S a.n guardBytes
  let wD := guarded D a.n guardBytes
  let s := fixedState sets [wS, wD]
  let f := a.frag
  let bs := (bytesAt s.dmem S a.n).filterMap id
  let c := copyPreCond a ⟨bs, fun _ => True⟩ s
  (need a.ok "refused" ++ need (c == admitted) s!"copyPreCond is {c}, expected {admitted}" ++
    (if admitted then
      (checkRun f.prog f.clobbers s [wS, wD] (D, a.n) (bytesAt s.dmem S a.n) aligned).map (·.2)
    else excludedProblems (runP f.prog s (atIndex f.prog.length)) s.regs.SP)).map
      (s!"fixed copy {name}: " ++ ·)

/-- A set at `D` (as `fixedCopy`), with fill byte `b`. -/
def fixedSet (name : String) (a : SetArgs) (b : UInt8) (sets : List (XRegOrSp × UInt64))
    (D : UInt64) (admitted : Bool) (aligned := true) : List String :=
  let wD := guarded D a.n guardBytes
  let s := fixedState sets [wD]
  let f := a.frag
  let c := setPreCond a ⟨b, fun _ => True⟩ s
  (need a.ok "refused" ++ need (c == admitted) s!"setPreCond is {c}, expected {admitted}" ++
    (if admitted then
      (checkRun f.prog f.clobbers s [wD] (D, a.n) (List.replicate a.n (some b)) aligned).map (·.2)
    else excludedProblems (runP f.prog s (atIndex f.prog.length)) s.regs.SP)).map
      (s!"fixed set {name}: " ++ ·)

/-- A value of `x5` that is no replicated byte. -/
def x5Value : UInt64 := 0x0123456789abcdef

/-- The empty register-fill set of the fixed cases. -/
def emptyRegSet : SetArgs := { n := 0, dst := ⟨.SP, 0⟩, fill := .reg .X5 }

/-- A witness of `SetArgs.pre` for `emptyRegSet` at a misaligned `sp`, with `x5` holding
`x5Value`: `pre` holds although neither the fill pattern (`Fill.Holds`) nor the `sp`
alignment does. -/
theorem emptyRegSet_pre (s : MachineData) (hsp : s.regs.SP = badSp)
    (h5 : s.regs.getXReg .X5 = x5Value) :
    emptyRegSet.pre ⟨0x5a, Eq s.dmem⟩ s ∧ ¬ emptyRegSet.fill.Holds 0x5a s ∧ ¬ SpAligned s := by
  refine ⟨⟨fun h => absurd rfl h, fun h => absurd h (by decide), ?_⟩, ?_, ?_⟩
  · show s.dmem =⋆ Owned 0 _ ⋆ Eq s.dmem
    rw [Kraken.Stack.Owned.zero, Std.ExtHashMap.emp_sep]
  · simp only [emptyRegSet, Fill.Holds, h5]
    decide
  · simp only [SpAligned, hsp]
    decide

/-- The set-up `sp` source copy of the fixed cases. -/
def setupSpCopy : CopyArgs :=
  { n := 40, src := ⟨.SP, 2 ^ 20⟩, dst := ⟨.reg .X1, 0⟩, addr := some (.X11, .X12) }

/-- A witness of `CopyArgs.pre` for `setupSpCopy` at a misaligned `sp`, for any source bytes
and memory: `pre` holds without the `sp` alignment. -/
theorem setupSpCopy_pre (s : MachineData) (hsp : s.regs.SP = badSp) (bs : List UInt8)
    (hl : bs.length = 40) (R : DataMem → Prop)
    (hm : s.dmem =⋆ Eq (bs.At (setupSpCopy.src.val s)) ⋆ Owned 40 (setupSpCopy.dst.val s) ⋆ R) :
    setupSpCopy.pre ⟨bs, R⟩ s ∧ ¬ SpAligned s := by
  refine ⟨⟨hl, ⟨fun h => absurd h (by decide), fun _ h => absurd h (by decide)⟩, hm⟩, ?_⟩
  simp only [SpAligned, hsp]
  decide

/-- The UNKNOWN-byte checks are live: the clobber check reports a dropped UNKNOWN byte unless the
clobbers declare `unknown`, and the copy/set check reports it once, and the declaration once. -/
def unknownCheckProblems : List String :=
  let s := (resultState.run 0x9e3779b97f4a7c15).1
  let a : BitVec 64 := 0x1000_0000_0000
  let s := { s with unknownMem := s.unknownMem.insert a 0x5a }
  let s' := { s with unknownMem := s.unknownMem.erase a }
  (need (!(regProblems {} s s').isEmpty) "the clobber check misses a dropped UNKNOWN byte" ++
    need (regProblems { unknown := true } s s').isEmpty
      "the clobber check reports a declared change of the UNKNOWN bytes" ++
    -- the copy/set check: each change once, by its own tag (Codex's round 4)
    need ((blockRegProblems {} s s').map (·.1) == ["unknown"])
      "the copy/set check does not report a dropped UNKNOWN byte exactly once" ++
    need ((blockRegProblems { unknown := true } s s').map (·.1) == ["unknown-decl", "unknown"])
      "the copy/set check does not report a declared, changed UNKNOWN byte once per check").map
    ("a64 block invariants (blocks): " ++ ·)

/-- The fixed cases: a misaligned entry `sp` with each form (`pre` excludes only the loads and
stores with base `sp`, which stop at the `sp` check; the set-up, loop and empty forms are
admitted and keep `sp`), and
multi-byte stores crossing `2 ^ 64`. -/
def fixedProblems : List String :=
  let X1 : UInt64 := 0x500000000
  let sp := [(XRegOrSp.SP, badSp), (.reg .X1, X1)]
  fixedCopy "direct sp source, sp misaligned" { n := 16, src := ⟨.SP, 0⟩, dst := ⟨.reg .X1, 0⟩ }
      sp badSp X1 false ++
    fixedCopy "direct sp destination, sp misaligned"
      { n := 24, src := ⟨.reg .X1, 0⟩, dst := ⟨.SP, 64⟩ } sp X1 (badSp + 64) false ++
    fixedSet "direct sp destination, sp misaligned" { n := 8, dst := ⟨.SP, 32⟩, fill := .zero } 0
      sp (badSp + 32) false ++
    fixedCopy "set-up sp source, sp misaligned" setupSpCopy sp (badSp + 2 ^ 20) X1 true
      (aligned := false) ++
    fixedSet "set-up sp destination, sp misaligned"
      { n := 40, dst := ⟨.SP, -(2 ^ 20)⟩, fill := .imm 0x5a, addr := some .X11 } 0x5a
      sp (badSp - 2 ^ 20) true (aligned := false) ++
    fixedCopy "loop from sp, sp misaligned"
      { n := 300, src := ⟨.SP, 0⟩, dst := ⟨.reg .X1, 0⟩, addr := some (.X11, .X12),
        count := some .X13, loopLabel := ".Lfixed_copy" } sp badSp X1 true (aligned := false) ++
    fixedSet "loop at sp, sp misaligned"
      { n := 300, dst := ⟨.SP, 0⟩, fill := .imm 3, addr := some .X11, count := some .X12,
        loopLabel := ".Lfixed_set" } 3 sp badSp true (aligned := false) ++
    fixedCopy "empty, sp misaligned" { n := 0, src := ⟨.SP, 0⟩, dst := ⟨.SP, 64⟩ }
      sp badSp (badSp + 64) true (aligned := false) ++
    -- `x5` holds no replicated byte, so `Fill.Holds` fails (`emptyRegSet_pre`)
    fixedSet "empty register fill, sp misaligned" emptyRegSet 0x5a (sp ++ [(.reg .X5, x5Value)])
      badSp true (aligned := false) ++
    -- a pair store at `2 ^ 64 − 5` (unrolled, so the first move is a 16-byte `stp`)
    fixedCopy "destination crossing 2^64"
      { n := 24, src := ⟨.reg .X0, 0⟩, dst := ⟨.reg .X1, 0⟩ }
      [(.reg .X0, 0x600000000), (.reg .X1, 0 - 5)] 0x600000000 (0 - 5) true ++
    fixedSet "destination crossing 2^64"
      { n := 24, dst := ⟨.reg .X1, 0⟩, fill := .imm 0x5a } 0x5a [(.reg .X1, 0 - 3)] (0 - 3) true

/-- `n` copies and `n` sets, from `seed`: the problems found. -/
def run (n : Nat) (seed : UInt64) : List String := Id.run do
  let mut seed := seed
  let mut out : Array String := #[]
  let mut acceptedC := 0
  let mut acceptedS := 0
  let mut loops := 0
  let mut unrolled := 0
  let mut sps := 0
  let mut vias := 0
  let mut fills : List Fill := []
  for i in [0:2 * n] do
    let c : G Outcome := if i % 2 == 0 then copyCase else setCase
    let (o, seed') := c.run seed
    seed := seed'
    if o.accepted then
      if i % 2 == 0 then acceptedC := acceptedC + 1 else acceptedS := acceptedS + 1
    if o.nonempty then
      if o.loop then loops := loops + 1 else unrolled := unrolled + 1
      if o.directSp then sps := sps + 1
      if o.via then vias := vias + 1
      if let some f := o.fill then
        let k : Fill := match f with | .zero => .zero | .imm _ => .imm 1 | .reg _ => .reg .X0
        unless fills.contains k do fills := k :: fills
    for (_, p) in o.problems do
      if out.size < 40 then out := out.push s!"a64 block invariants (blocks): #{i}: {p}"
  if 4 * acceptedC < n || 4 * acceptedS < n then
    out := out.push s!"a64 block invariants (blocks): only {acceptedC} copies and {acceptedS} sets of {n} each accepted"
  if loops == 0 || unrolled == 0 || sps == 0 || vias == 0 then
    out := out.push s!"a64 block invariants (blocks): coverage (nonempty runs): {loops} loops, {unrolled} unrolled, {sps} direct sp accesses, {vias} set up"
  if fills.length < 3 then
    out := out.push s!"a64 block invariants (blocks): not every fill kind (zero, nonzero immediate, register) ran"
  return out.toList ++ negativeProblems 60 seed ++ fixedProblems ++ unknownCheckProblems

end Blocks

def statesPerConfig : IO Nat := do
  return ((← IO.getEnv "LXA_BLOCK_STATES").bind String.toNat?).getD 300

def run : StateT (Array String) IO Unit := do
  let n ← statesPerConfig
  let salt := ((← IO.getEnv "LXA_BLOCK_SEED").bind String.toNat?).getD 0
  let mut seed : UInt64 := 0x2545f4914f6cdd1d ^^^ (salt.toUInt64 * 0x9e3779b97f4a7c15)
  let mut failures : Array String := #[]
  let mut more := 0
  let mut shapes : List Shape := []
  let mut vaDirect := 0
  let mut vaT := 0
  let mut kinds : List String := []
  let mut vaShapes : List Shape := []
  let mut pauthRuns := 0
  -- The fixed configurations, a few states each, then `n` random configurations.
  let mut cases : Array (String × FrameConfig × Nat) :=
    (fixedConfigs.map fun (name, cfg) => (name, cfg, 4)).toArray
  for i in [0:n] do
    let (cfg, seed') := randConfig.run seed
    seed := seed'
    cases := cases.push (s!"random #{i}", cfg, 1)
  let mut rejected := 0
  for (name, cfg, k) in cases do
    let some c := checked cfg
      | if name.startsWith "random" then rejected := rejected + 1
        else failures := failures.push s!"a64 block invariants: {name}: rejected"
    for _ in [0:k] do
      let ((ps, st), seed') := (scenario c).run seed
      seed := seed'
      shapes := shapes ++ st.shapes.filter (!shapes.contains ·)
      vaDirect := vaDirect + st.vaDirect
      vaT := vaT + st.vaT
      kinds := kinds ++ st.kinds.filter (!kinds.contains ·)
      vaShapes := vaShapes ++ st.vaShapes.filter (!vaShapes.contains ·)
      pauthRuns := pauthRuns + st.pauth
      for p in ps do
        if failures.size < 40 then
          failures := failures.push s!"a64 block invariants: {name} {reprStr cfg}: {p}"
        else more := more + 1
  for sh in [Shape.empty, .noRecord, .onePush, .twoStep, .realigned] do
    unless shapes.contains sh do
      failures := failures.push s!"a64 block invariants: no configuration of shape {reprStr sh}"
    unless vaShapes.contains sh do
      failures := failures.push s!"a64 block invariants: no va_start run in shape {reprStr sh}"
  if pauthRuns == 0 then
    failures := failures.push "a64 block invariants: no scenario with pointer authentication enabled"
  if vaDirect == 0 || vaT == 0 then
    failures := failures.push s!"a64 block invariants: va_start coverage: {vaDirect} direct, {vaT} through T"
  for k in vaKinds do
    unless kinds.contains k do
      failures := failures.push s!"a64 block invariants: no va_start executed at {k}"
  if 2 * rejected > n then
    failures := failures.push s!"a64 block invariants: {rejected} of {n} random configurations rejected"
  let ((resultFails, resultNeg), seed') := (do
    let f ← resultRuns n
    let ng ← resultNegatives
    return (f, ng)).run seed
  seed := seed'
  for p in resultFails do failures := failures.push s!"a64 block invariants: {p}"
  for (name, hit) in resultNeg do
    unless hit do failures := failures.push s!"a64 block invariants: negative test not detected: {name}"
  let (neg, _) := negatives.run seed
  for (name, hit) in neg do
    unless hit do failures := failures.push s!"a64 block invariants: negative test not detected: {name}"
  if more > 0 then failures := failures.push s!"a64 block invariants: ... and {more} more"
  failures := failures ++ (Blocks.run n seed).toArray
  modify (· ++ failures)

end A64BlockInvariantsTests
