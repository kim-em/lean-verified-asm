/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Function
import AArch64Asm.Marking

/-!
# AArch64 frames harness: generator

`a64-frames-gen SEED COUNT OUTDIR` writes `OUTDIR/frames.s`, COUNT functions `gen_f0`, ... with
random `FrameConfig`s and then the directed ones, each built with `Frame.function` and checked
as a program of its own (`AArch64Asm.emit`, PIE), and `OUTDIR/frames_cases.h`, the table the C
driver `tests/aarch64/frames/driver.c` runs (milestone 17, step 17.8).

The random configurations cover every shape (`Shape`): slots of every purpose, alignments up to
4096 (realigned frames), outgoing areas, callee-saved sets with duplicates, leaves, frame
pointers, early epilogues, and the general-purpose save area of a variadic function at every
NGRN from 0 to 8 (`FrameConfig.start`; `va_start` itself is step 17.7's, and step 17.9's
harness adds its cases). The directed cases add the fixed `onePush` and `noRecord` cases of
step 17.3, an early return from every shape, and frames past 1 MiB and past 2^24 bytes (which the
driver runs on a stack of their own).

Each body (between the generated prologue and epilogue):
* checks that `x0`–`x7` still hold the arguments the driver passed (`regArg`) and `x8` exactly
  the run's mode (`0x8000` on a normal run, `0x8001` on an early-return one, checked on each
  side of the early-return branch): the prologue writes none of them;
* checks the general-purpose save area: `x_NGRN`–`x7` stored where `Geometry` puts them, read
  back from `x29` in a realigned frame and from `sp` otherwise;
* overwrites every callee-saved register the prologue saved, `x30` when there is a record, and
  `x29` when there is a record but no frame pointer (`FnPart.mayWrite`);
* writes a distinct byte pattern to every byte of every slot (both ends of a large allocation,
  over 256 bytes), through the layout's offsets from `sp`, checks each slot's address is
  aligned, and checks the general-purpose save area again;
* with an early epilogue, returns early (`FnPart.earlyReturn`) when bit 0 of `x8` is set;
* traps (`brk #0x7a1` or `udf #0x7a2`: the driver's handler checks `sp`'s alignment in the
  `ucontext`, unwinds with `_Unwind_Backtrace`, and resumes after it), then checks the slots;
* if not a leaf, writes the stack arguments of `frames_helper{n}` (`n` ≤ 4, the 8-byte words of
  the outgoing area) at `sp`, calls it with `x0` = the case's number through `CodeModel.call`
  (a direct `bl`, or through the GOT with a null check), checks the slots again (the outgoing
  ones aside), traps once more (with the other instruction), and checks the slots again.
A failed check executes `brk #0xbad`, which the driver reports as a failure and resumes from.

**Milestone 21** (step 21.15). Each random frame is also, independently: BTI-padded (half,
`FnOptions.bti`: `bti c`, or the signing `paciasp`), signed (half, `FrameConfig.pacRet`, by
`autiasp; ret` or by `retaa`), dynamic (a quarter of those without over-aligned slots), and
protected (a third, `FrameConfig.stackProtector`, with the guard and `__stack_chk_fail` imported
from glibc; a protected dynamic frame has its canary at `x29 - 8`). A dynamic frame's body
allocates one block after the slot writes, of 0 to 70000 bytes aligned to 16 to 4096, its size a
constant or in `x9`: by
`Frame.mark` (into a slot of its own) and `Frame.dynAlloc`, released by `Frame.release` after the
traps and the call (`sp` is then checked to be back at the body base, and the slots are checked
from it), or by `Frame.alloca`. The early return comes after the allocation (its epilogue frees
a live block), and the traps and the call run with the block live, the helper's stack arguments
at the new `sp`. After its placement checks the body traps (`brk #0xbaf`) with the block's
address in `x10`, which the driver checks and records; it then checks `sp = block - outPad` at
each trap, at the helper's entry and at the early epilogue's entry (`brk #0xbb0`). The block's
address also stays in `x19` (which every dynamic frame saves): after the events the body checks
`sp` again, the block's bytes, and every fixed slot (the outgoing ones too: a dynamic call's
arguments are at the lowered `sp`), read from `x29` (`blockKept`). A failed check of the block
or of `sp` against it is `brk #0xbae`. A block of at least a page has its first probe observed
by the driver (`probeOff`: the probed page is made inaccessible, and must fault once). A
protected dynamic frame's canary is checked by the driver at the protector trap (at `x29 - 8`)
and again at the placement trap, with the block live, where its smash runs corrupt it. The
directed cases add one of each kind, protected dynamic frames among them, and an unsigned
BTI-padded frame (`bti c`). The driver's table gives each case's signing (`pacCode`): `retaa` leaves `x30` signed. No
property note is asked for (the notes, and BTI enforcement, are step 21.14's). The generator
prints how many cases of each kind there are, and fails if a kind has none.
-/

open VerifiedAsm AArch64Asm AArch64Asm.Frame VerifiedAsm.Frame Kraken.AArch64

namespace A64FramesGen

/-! ## Random numbers (xorshift64) -/

abbrev Rand := StateM UInt64

def next : Rand UInt64 := do
  let mut x ← get
  x := x ^^^ (x <<< 13)
  x := x ^^^ (x >>> 7)
  x := x ^^^ (x <<< 17)
  set x
  return x

def below (n : Nat) : Rand Nat := do
  if n == 0 then return 0
  return (← next).toNat % n

def chance (num den : Nat) : Rand Bool := do return (← below den) < num

def pick {α : Type} [Inhabited α] (xs : List α) : Rand α := do
  return xs[← below xs.length]!

def shuffle {α : Type} [Inhabited α] (xs : List α) : Rand (List α) := do
  let mut arr := xs.toArray
  for i in [0:arr.size] do
    let j := i + (← below (arr.size - i))
    let a := arr[i]!
    arr := (arr.set! i arr[j]!).set! j a
  return arr.toList

/-! ## Cases -/

/-- A block of a dynamic frame's dynamic area (milestone 21, step 21.15), allocated after the
slots are written: by `Frame.dynAlloc` after `Frame.mark` and released by `Frame.release` after
the traps and the call, or by `Frame.alloca`, live until the function returns. -/
structure DynBlock where
  /-- `Frame.alloca` (no mark and no release) rather than `Frame.dynAlloc`. -/
  alloca : Bool
  /-- The block's size in bytes. -/
  size : Nat
  /-- The size is in `x9` (put there by the body) rather than a constant of the builder's. -/
  inReg : Bool
  /-- The block's alignment (log 2), 4 to 12. -/
  log2Align : Nat
  deriving Repr

structure Case where
  cfg : FrameConfig
  /-- An early epilogue, taken when the driver sets bit 0 of `x8`. -/
  early : Bool
  /-- Trap with `udf` rather than `brk`. -/
  udf : Bool := false
  /-- Call the helper through its GOT slot (`CodeModel.call` with `nullable`). -/
  got : Bool := false
  /-- Start with the BTI entry pad (`FnOptions.bti`: `bti c`, or the signing `paciasp`). -/
  bti : Bool := false
  /-- The dynamic-area block the body allocates (with `cfg.dynamic`). -/
  dyn : Option DynBlock := none

def genCase : Rand Case := do
  let leaf ← chance 1 3
  let nslots ← below 6
  let mut slots : List SlotSpec := []
  for _ in [0:nslots] do
    let size ← pick [0, 1, 2, 3, 4, 7, 8, 12, 16, 24, 32, 40]
    let log2Align ← if (← chance 1 10) then pick [5, 6, 8, 12] else below 5
    let purpose : SlotPurpose ← pick [SlotPurpose.local, .spill, .regSaveArea]
    slots := slots ++ [({ size, log2Align, purpose } : SlotSpec)]
  -- The helper's stack arguments (an outgoing area), sometimes in two slots.
  if !leaf && (← chance 1 2) then
    slots := slots ++ [({ size := ← pick [8, 16, 24, 32], purpose := .outgoingArgs } : SlotSpec)]
    if ← chance 1 4 then
      slots := slots ++ [({ size := 8, purpose := .outgoingArgs } : SlotSpec)]
  -- Frames of more than a page, or of more than 4095 bytes of body (two-instruction allocations).
  if ← chance 1 10 then
    slots := slots ++ [({ size := ← pick [3000, 4090, 5000, 9000, 70000],
                          log2Align := ← pick [3, 3, 4, 10, 12] } : SlotSpec)]
  slots ← shuffle slots
  let mut saved : List CalleeSaved := []
  for r in CalleeSaved.all do
    if ← chance 1 2 then saved := saved ++ [r]
  saved ← shuffle saved
  if (← chance 1 8) && !saved.isEmpty then saved := saved ++ [saved.head!]
  let start ← if ← chance 1 3 then
      pure (some ({ ngrn := ← below 9, stackOffset := 8 * (← below 3) } : Varargs.Start))
    else pure none
  let cfg : FrameConfig := { slots, saved, leaf, start, framePointer := ← chance 1 3 }
  let c : Case := { cfg, early := ← chance 1 3, udf := ← chance 1 2, got := ← chance 1 3 }
  -- Milestone 21 (step 21.15): BTI entry pads, signed return addresses, stack protectors and
  -- dynamic areas, independently (a protected dynamic frame has its canary at `x29 - 8`).
  let bti ← chance 1 2
  let pacRet ← pick [none, none, some PacRet.adjacent, some PacRet.combined]
  -- A dynamic area needs a frame without over-aligned slots (`FrameConfig.check`).
  let dynamic ← if cfg.overAligned then pure false else chance 1 4
  let stackProtector ← chance 1 3
  let dyn ← if !dynamic then pure none else do
    let alloca ← chance 1 3
    pure (some ({ alloca, size := ← pick [0, 1, 24, 100, 4095, 4096, 5000, 9000, 70000],
                  inReg := ← chance 1 2, log2Align := ← pick [4, 4, 5, 6, 8, 12] } : DynBlock))
  -- A dynamic frame without `alloca` keeps its mark in a slot of its own (the last).
  let slots' := if dynamic && !(dyn.map (·.alloca)).getD false then
      cfg.slots ++ [({ size := 8, log2Align := 3, purpose := .spill } : SlotSpec)]
    else cfg.slots
  -- A dynamic case keeps its block's address in x19 (`blockPlaced`), so saves it.
  let saved' := if dynamic && !cfg.saved.contains .x19 then cfg.saved ++ [.x19] else cfg.saved
  let cfg := { cfg with slots := slots', saved := saved', pacRet, stackProtector, dynamic,
                        alloca := (dyn.map (·.alloca)).getD false }
  return { c with cfg, bti, dyn }

/-! ## Instructions -/

def ins {w} (op : Operation w) : Kraken.AArch64.Directive := Emit.ins op
def xr (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def wr (r : XReg) : RegOrZr .W32 := .low (.reg r) .W32
def xsp (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def wsp (r : XReg) : RegOrSp .W32 := .low (.reg r) .W32
def xzr : RegOrZr .W64 := .low .XZR .W64
def wzr : RegOrZr .W32 := .low .XZR .W32
def lbl (l : String) : ConstExpr := .label l
def int (n : Int) : ConstExpr := .int64 (.ofInt n)
def at0 (r : XReg) : AddrExpr := { base := xsp r, off := .imm { imm := int 0, index := none } }
def atSp (off : Nat) : AddrExpr := Frame.spAddr off

/-- `movz`/`movk` putting `n` (below 2^64) into `x r`. -/
def movImm (r : XReg) (n : Nat) : Code :=
  match Adjust.movParts n with
  | [] => [ins (.MOVZ (xr r) (int 0) .LSL0)]
  | (v, s) :: rest =>
    ins (.MOVZ (xr r) (int v) (Frame.movShift s)) ::
      rest.map fun (v, s) => ins (.MOVK (xr r) (int v) (Frame.movShift s))

/-- `x10 := base + off`, by an immediate below 4096 or through `x11`. -/
def addrInto (base : RegOrSp .W64) (off : Nat) : Code :=
  if off < 4096 then [ins (.ADD_e (xsp .X10) base (Frame.imm12 off))]
  else movImm .X11 off ++ [ins (.ADD_e (xsp .X10) base
    (.ext { reg := ⟨.W64, xr .X11⟩, ext := { type := .UXTX, amount := .E0 } }))]

/-! ## Bodies -/

/-- The driver's value of argument register `x i` in case `id`. -/
def regArg (id i : Nat) : Nat := 0x4000 + (id * 9 + i) % 0x4000

/-- The value of stack argument `k` of the helper call in case `id`. -/
def stackArg (id k : Nat) : Nat := 0x8000 + (id * 5 + k) % 0x4000

/-- The byte pattern of byte `j` of slot `i` in case `id`. -/
def pattern (id i j : Nat) : Nat := (id * 7 + i * 37 + j * 11) % 251 + 1

/-- The code of a body, with a counter for its labels. -/
abbrev Gen := StateM Nat

/-- A fresh label of case `id`. -/
def fresh (id : Nat) : Gen String := do
  let k ← get
  set (k + 1)
  return s!".Lg{id}_{k}"

/-- After a comparison: on `cond` continue, else `brk #0xbad` (the driver reports it). -/
def expect (id : Nat) (cond : CondCode) (code : Nat := 0xbad) : Gen Code := do
  let ok ← fresh id
  return [ins (.B_cond cond (lbl ok)), ins (.BRK code), .label ok]

/-- The trap code of a failed check of a dynamic block's placement or of `sp` against it (the
driver reports it as such). -/
def dynBad : Nat := 0xbae

/-- The trap after a dynamic block's placement checks, with its address in `x10`: the driver
records it (after checking `x10 = sp + outPad` itself), and checks every later event's `sp`
against it, not against `x19`. -/
def dynPlaced : Nat := 0xbaf

/-- The trap at the entry of a dynamic frame's early epilogue: the driver checks that `sp` is
still the recorded block's minus `outPad` (the epilogue frees a live block). -/
def dynEarly : Nat := 0xbb0

/-- `x r` must equal `v` (put in `x12` by `movImm`). -/
def expectReg (id : Nat) (r : XReg) (v : Nat) : Gen Code := do
  return movImm .X12 v ++
    [ins (.SUBS_s xzr (xr r) { reg := xr .X12, amount := 0, shift := .LSL })] ++
    (← expect id .EQ)

/-- The geometry's offset of slot `i` from the body's `sp`. -/
def slotSp (g : Geometry) (i : Nat) : Nat := g.bodyBase + g.slotOff i

/-- The bytes of a slot that are written and checked: all of an ordinary one (up to 256
bytes), the ends of a large allocation. -/
def slotBytes (s : SlotSpec) : List Nat :=
  if s.size ≤ 256 then List.range s.size
  else List.range 8 ++ (List.range 8).map (s.size - 8 + ·)

/-- The mark slot of a dynamic frame without `alloca`: its last slot (`genCase`). -/
def markSlot (c : Case) : Option Nat :=
  match c.dyn with
  | some d => if d.alloca then none else some (c.cfg.slots.length - 1)
  | none => none

/-- The slots written and checked: every one, the outgoing ones only `before` a call (a callee
may write its stack arguments). -/
def slotsOf (c : Case) (afterCall : Bool) : List (Nat × SlotSpec) :=
  (c.cfg.slots.zipIdx.map fun (s, i) => (i, s)).filter fun (i, s) =>
    s.size > 0 && !(afterCall && s.purpose == .outgoingArgs) && markSlot c != some i

/-- A byte access to `sp + off`: directly below 4096, else through `x10`. -/
def byteAt (off : Nat) (load : Bool) : Code :=
  let op (a : AddrExpr) : Kraken.AArch64.Directive :=
    if load then ins (.LDRB (wr .X9) a) else ins (.STRB (wr .X9) a)
  if off < 4096 then [op (atSp off)] else addrInto Frame.spReg off ++ [op (at0 .X10)]

def writeSlots (c : Case) (g : Geometry) (id : Nat) : Gen Code := do
  let mut p : Code := []
  for (i, s) in slotsOf c false do
    for j in slotBytes s do
      p := p ++ [ins (.MOVZ (wr .X9) (int (pattern id i j)) .LSL0)] ++ byteAt (slotSp g i + j) false
    if s.align > 1 then
      p := p ++ addrInto Frame.spReg (slotSp g i) ++
        [ins (.ANDS_i xzr (xr .X10) (int (s.align - 1)))] ++ (← expect id .EQ)
  return p

def checkSlots (c : Case) (g : Geometry) (id : Nat) (afterCall : Bool) : Gen Code := do
  let mut p : Code := []
  for (i, s) in slotsOf c afterCall do
    for j in slotBytes s do
      p := p ++ byteAt (slotSp g i + j) true ++
        [ins (.SUBS_e wzr (wsp .X9) (Frame.imm12 (pattern id i j)))] ++ (← expect id .EQ)
  return p

/-- `x0`–`x7` hold the arguments. (`x8`, the mode, is checked against the run's exact mode by
`body`.) -/
def checkArgs (id : Nat) : Gen Code := do
  let mut p : Code := []
  for i in [0:8] do
    p := p ++ (← expectReg id (XReg.ofNat i) (regArg id i))
  return p
where
  XReg.ofNat : Nat → XReg
    | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | _ => .X7

/-- The general-purpose save area holds `x_NGRN`–`x7`: `x_(NGRN+i)` at `E − gpSlot i`, read from
`x29` (`E − fpToCfa`) in a realigned frame, from `sp` (`E − N`) otherwise. -/
def checkGpArea (g : Geometry) (id : Nat) : Gen Code := do
  let some s := g.start | return []
  let mut p : Code := []
  for i in [0:8 - s.ngrn] do
    let fromE := g.gpSlot i
    let load : Code := match g.shape, g.fpToCfa with
      | .realigned, some f => addrInto (xsp .X29) (f - fromE)
      | _, _ => addrInto Frame.spReg (g.N - fromE)
    p := p ++ load ++ [ins (.LDR (xr .X9) (.addr (at0 .X10)))] ++
      (← expectReg id .X9 (regArg id (s.ngrn + i)))
  return p

/-- Overwrite the registers the body may write (`FnPart.mayWrite`). -/
def clobber (g : Geometry) : Code :=
  (FnPart.mayWrite g).zipIdx.flatMap fun (r, k) => movImm r (0x5e00 + k)

/-- The number of stack arguments passed to the helper: the outgoing area's 8-byte words, up
to 4. -/
def nStackArgs (g : Geometry) : Nat := min 4 (g.out / 8)

/-- The helper call: the stack arguments at `sp`, `x0` = `id`, and `frames_helper{n}` through
`CodeModel.call`. -/
def callHelper (c : Case) (g : Geometry) (id : Nat) : Gen Code := do
  let n := nStackArgs g
  let args := (List.range n).flatMap fun k => movImm .X9 (stackArg id k) ++ [Frame.strSp .X9 (8 * k)]
  return args ++ movImm .X0 id ++ CodeModel.call .pie c.got s!"frames_helper{n}" (← fresh id)

def trap (c : Case) : Code := [if c.udf then ins (.UDF 0x7a2) else ins (.BRK 0x7a1)]

/-- The protector trap (`brk #0x7a3`), first in a protected body: there the driver may overwrite
the canary (its smash runs), which the exercised epilogue must then catch. -/
def protTrap (c : Case) : Code := if c.cfg.stackProtector then [ins (.BRK 0x7a3)] else []

/-- The driver's events, in order: `P` for the protector trap, `B` for a `brk` trap, `U` for a
`udf` one, `H` for the helper call. -/
def events (c : Case) : String :=
  let k (u : Bool) := if u then "U" else "B"
  (if c.cfg.stackProtector then "P" else "") ++
    if c.cfg.leaf then k c.udf else k c.udf ++ "H" ++ k !c.udf

/-- A dynamic case with a block of at least a page: the offset below the entry `sp` of the
first page probe's address (`body base - 4096`, the body base `E - P - A_b`), where the driver
puts a page it must see the probe fault on; or -1. -/
def probeOff (c : Case) : Int :=
  if c.dyn.any (·.size ≥ 4096) then let g := geometry c.cfg; g.P + g.A_b + 4096 else -1

/-- A dynamic case's outgoing room (`sp = x19 - outPad` while its block is live), or -1. -/
def dynOut (c : Case) : Int := if c.dyn.isSome then (geometry c.cfg).outPad else -1

/-- A dynamic case's block at its last return: 1 if `Frame.release` freed it before (`sp` the
body base again), 0 if it is still live (`Frame.alloca`: `sp = x19 - outPad`), or -1. The early
return always frees a live block. -/
def dynReleased (c : Case) : Int :=
  match c.dyn with
  | some d => if d.alloca then 0 else 1
  | none => -1

/-- The canary's offset from the body's `sp` (where the protector trap is), or -1. -/
def canarySp (c : Case) : Int :=
  match (geometry c.cfg).canaryOff with
  | some o => (geometry c.cfg).bodyBase + o
  | none => -1

/-- `x d := x a + x b` and `x d := x a - x b`. -/
def addR (d a b : XReg) : Kraken.AArch64.Directive :=
  ins (.ADD_s (xr d) (xr a) { reg := xr b, amount := 0, shift := .LSL })
def subR (d a b : XReg) : Kraken.AArch64.Directive :=
  ins (.SUB_s (xr d) (xr a) { reg := xr b, amount := 0, shift := .LSL })

/-- The bytes of a dynamic block written and checked: its first and last (none if empty), and
their patterns (one byte of a 1-byte block). -/
def blockBytes (d : DynBlock) (id : Nat) : List (Nat × Nat) :=
  if d.size == 0 then [] else if d.size == 1 then [(0, (id * 3) % 251 + 1)]
  else [(0, (id * 3) % 251 + 1), (d.size - 1, (id * 5 + 7) % 251 + 1)]

/-- A byte access to `x10 + off` (through `x11` beyond 4095), with `w9`. -/
def blockByte (off : Nat) (load : Bool) : Code :=
  let op (a : AddrExpr) : Kraken.AArch64.Directive :=
    if load then ins (.LDRB (wr .X9) a) else ins (.STRB (wr .X9) a)
  if off < 4096 then [op { base := xsp .X10, off := .imm { imm := int off, index := none } }]
  else movImm .X12 off ++ [addR .X11 .X10 .X12, op (at0 .X11)]

/-- `sp` must be `base - k` for `base` in a register (`x11 := sp + k`, compared). -/
def spIs (id : Nat) (base : XReg) (k : Nat) : Gen Code := do
  return [ins (.ADD_e (xsp .X11) Frame.spReg (Frame.imm12 k)),
    ins (.SUBS_s xzr (xr base) { reg := xr .X11, amount := 0, shift := .LSL })] ++
    (← expect id .EQ dynBad)

/-- `x13 := x29 - A_b`, the body base of a dynamic frame (twoStep: the body area is the `A_b`
bytes below the record `x29` points to), where `sp` is before the allocation. -/
def bodyBaseInto (g : Geometry) : Code := movImm .X13 g.A_b ++ [subR .X13 .X29 .X13]

/-- Right after the allocation (`x10` its address): the block is placed exactly as
`Frame.dynAlloc` places it, so `sp` moved by the size, the alignment gap and the outgoing area.
`x10 = sp + outPad` (the outgoing area below the block, at the new `sp`), `x10` is aligned to
`2^k`, and the block's end lies less than `2^k` bytes below the body base `x29 - A_b` (the `sp`
it was allocated at). Then its first and last bytes get a pattern, and `x19` (saved by every
dynamic case) keeps the block's address: the driver checks `sp = x19 - outPad` at every trap
and at the helper's entry, and `blockKept` after them. Each failed check is `brk #0xbae`. -/
def blockPlaced (c : Case) (d : DynBlock) (id : Nat) : Gen Code := do
  let g := geometry c.cfg
  let mut p : Code := (← spIs id .X10 g.outPad) ++
    [ins (.ANDS_i xzr (xr .X10) (int (2 ^ d.log2Align - 1)))] ++ (← expect id .EQ dynBad)
  p := p ++ movImm .X12 d.size ++ [addR .X11 .X10 .X12] ++ bodyBaseInto g ++
    [subR .X14 .X13 .X11] ++ movImm .X12 (2 ^ d.log2Align) ++
    [ins (.SUBS_s xzr (xr .X14) { reg := xr .X12, amount := 0, shift := .LSL })] ++
    (← expect id .LO dynBad)
  for (off, v) in blockBytes d id do
    p := p ++ [ins (.MOVZ (wr .X9) (int v) .LSL0)] ++ blockByte off false
  return p ++ [ins (.ADD_e (xsp .X19) (xsp .X10) (Frame.imm12 0)), ins (.BRK dynPlaced)]

/-- The fixed slots read back from `x29` (`x29 - (A_b - off)`), as `checkSlots` reads them from
the body's `sp`: in a dynamic frame while the block is live. -/
def checkSlotsFp (c : Case) (g : Geometry) (id : Nat) (afterCall : Bool) : Gen Code := do
  let mut p : Code := []
  for (i, s) in slotsOf c afterCall do
    for j in slotBytes s do
      p := p ++ movImm .X11 (g.A_b - (slotSp g i + j)) ++ [subR .X12 .X29 .X11,
        ins (.LDRB (wr .X9) (at0 .X12)), ins (.SUBS_e wzr (wsp .X9) (Frame.imm12 (pattern id i j)))] ++
        (← expect id .EQ)
  return p

/-- After the traps and the call: `sp` is still `x19 - outPad`, the block (`x10 := x19`) holds
its pattern, and the fixed slots (read from `x29`) theirs. -/
def blockKept (c : Case) (d : DynBlock) (id : Nat) : Gen Code := do
  let g := geometry c.cfg
  let mut p : Code := (← spIs id .X19 g.outPad) ++ [ins (.ADD_e (xsp .X10) (xsp .X19) (Frame.imm12 0))]
  for (off, v) in blockBytes d id do
    p := p ++ blockByte off true ++ [ins (.SUBS_e wzr (wsp .X9) (Frame.imm12 v))] ++
      (← expect id .EQ dynBad)
  -- A dynamic call's stack arguments are at the lowered `sp`, not in the fixed outgoing slots,
  -- so those are checked too (`afterCall := false`).
  return p ++ (← checkSlotsFp c g id false)

/-- The dynamic-area parts after the slots are written: the size into `x9` (`DynSize.reg`),
then `Frame.mark` and `Frame.dynAlloc`, or `Frame.alloca`, its address in `x10`. -/
def dynParts (c : Case) (id : Nat) : Except String (List Frame.FnPart) := do
  let some d := c.dyn | return []
  let size : DynSize := if d.inReg then .reg .X9 else .imm d.size
  let load : List Frame.FnPart := if d.inReg then [.code { prog := movImm .X9 d.size }] else []
  if d.alloca then
    return load ++ [← FnPart.allocaOf c.cfg size .X10 s!".Ld{id}_a" d.log2Align]
  let some m := markSlot c | throw "no mark slot"
  return load ++ [← FnPart.markOf c.cfg m,
    ← FnPart.dynAllocOf c.cfg size .X10 s!".Ld{id}_a" d.log2Align]

/-- The body. Without a dynamic area: the checks, the slot writes, the early return, the traps
and the call with the slot checks between them. With one, the block is allocated after the
slot writes, before the early return (so an early epilogue frees a live block), and the traps
and the call run with it live (`sp` below the block, the outgoing area at `sp`); while it is
live the slots are checked from `x29` (`blockKept`), and after `Frame.release` (never with
`alloca`) `sp` must be the body base again and the slots are checked from it, the mark slot
aside. -/
def body (c : Case) (id : Nat) : Except String (List Frame.FnPart) := do
  let g := geometry c.cfg
  let dyn ← dynParts c id
  let rel ← (markSlot c).mapM fun m => FnPart.releaseOf c.cfg m s!".Ld{id}_r"
  let isDyn := c.dyn.isSome
  let gen : Gen (List Frame.FnPart) := do
    -- The general-purpose save area is checked again after the slot writes (a slot that
    -- overlapped it would corrupt it), before the early return.
    let pre := protTrap c ++ (← checkArgs id) ++ (← checkGpArea g id) ++ clobber g ++ (← writeSlots c g id) ++
      (← checkGpArea g id)
    let checks (afterCall : Bool) : Gen Code :=
      if isDyn then pure [] else checkSlots c g id afterCall
    let after : Code ← if c.cfg.leaf then pure [] else do
      pure ((← callHelper c g id) ++ (← checks true) ++ trap { c with udf := !c.udf } ++
        (← checks true))
    let placed ← match c.dyn with
      | some d => blockPlaced c d id
      | none => pure []
    let kept ← match c.dyn with
      | some d => blockKept c d id
      | none => pure []
    let rest := trap c ++ (← checks false) ++ after ++ kept
    -- After the release, the slots again (the outgoing ones only before any call).
    let post : List Frame.FnPart ← match rel with
      | some r => do
        -- `sp` is back at the body base, then the slots from it.
        let back := bodyBaseInto g ++ (← spIs id .X13 0)
        pure [r, .code { prog := back ++ (← checkSlots c g id false) }]
      | none => pure []
    -- `x8` is exactly the mode the driver passed: `0x8000` on a normal run, `0x8001` on an
    -- early-return one (checked on each side of the branch).
    if c.early then
      let cont ← fresh id
      let early := (← expectReg id .X8 0x8001) ++ (if isDyn then [ins (.BRK dynEarly)] else [])
      let normal ← expectReg id .X8 0x8000
      return [.code { prog := pre }] ++ dyn ++
        [.code { prog := placed ++ ins (.TBZ (xr .X8) 0 (lbl cont)) :: early }, .earlyReturn,
         .code { prog := .label cont :: normal ++ rest }] ++ post
    else return [.code { prog := pre ++ (← expectReg id .X8 0x8000) }] ++ dyn ++
      [.code { prog := placed ++ rest }] ++ post
  return (gen.run' 0)

/-! ## The program -/

/-- A one-line description of a case (a comment in `frames_cases.h`). -/
def describe (c : Case) : String :=
  let g := geometry c.cfg
  let slot (s : SlotSpec) : String := s!"{s.size}/{s.align}{if s.purpose == .outgoingArgs then "o" else ""}"
  s!"slots={c.cfg.slots.map slot} saved={c.cfg.saved.map (·.name)} leaf={c.cfg.leaf} " ++
  s!"fp={c.cfg.framePointer} ngrn={c.cfg.start.map (·.ngrn)} early={c.early} udf={c.udf} got={c.got} " ++
  s!"bti={c.bti} pac={(repr c.cfg.pacRet).pretty.replace "AArch64Asm.Frame.PacRet." ""} " ++
  s!"protector={c.cfg.stackProtector} " ++
  s!"dyn={c.dyn.map fun d => (d.alloca, d.size, d.inReg, d.log2Align)} " ++
  s!"-> shape={(repr g.shape).pretty.replace "AArch64Asm.Frame.Shape." ""} N={g.N} P={g.P} A_b={g.A_b} out={g.out} " ++
  s!"offsets={repr ((List.range c.cfg.slots.length).map (slotSp g))}"

/-- The driver's code of the signing: 0 none, 1 `autiasp; ret`, 2 `retaa` (which leaves `x30`
signed). -/
def pacCode (c : Case) : Nat :=
  match c.cfg.pacRet with
  | none => 0
  | some .adjacent => 1
  | some .combined => 2

/-- The stack a case needs below its entry `sp`: the frame and its realignment gap. -/
def need (c : Case) : Nat :=
  c.cfg.N + c.cfg.realignMax +
    match c.dyn with
    | some d => d.size + 2 ^ d.log2Align + c.cfg.outPad
    | none => 0

def throwE {α : Type} [Inhabited α] (what : String) (e : Except String α) : α :=
  match e with
  | .ok a => a
  | .error err => panic! s!"a64-frames-gen: {what}: {err}"

/-- Function `id`: its items, ending at `.Lend_gen_f{id}`, and its symbol. -/
def functionItems (c : Case) (id : Nat) : List Item × Symbol :=
  let name := s!"gen_f{id}"
  let items := throwE name (body c id >>= fun b => Frame.functionWith c.cfg name b { bti := c.bti })
  (Item.comment s!"{name}: {(describe c).replace "\n" ""}" :: items ++
      [Item.label s!".Lend_{name}"],
   { name, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{name}")) })

/-- The helpers the functions call (defined in the executable, by the driver's trampoline). -/
def externs : List Symbol :=
  (List.range 5).map fun n => { name := s!"frames_helper{n}", type := .function, visibility := .hidden }

/-- The stack protector's imports: glibc's guard (an object) and failure handler. -/
def protectorExterns : List Symbol :=
  [{ name := "__stack_chk_guard", type := .object },
   { name := "__stack_chk_fail", type := .function }]

/-- The directed cases: the fixed `onePush` and `noRecord` cases of step 17.3, an early return
from every shape, and large frames. -/
def directedCases : List Case :=
  let big (size : Nat) (leaf : Bool) (log2Align : Nat := 4) : FrameConfig :=
    { leaf, saved := [.x19, .x23], slots := [{ size := 24 }, { size, log2Align },
        { size := 16, purpose := .outgoingArgs }] }
  [ -- `onePush` with a frame pointer and a nonempty body: P = 16, A_b = 32.
    { cfg := { framePointer := true, slots := [{ size := 32, log2Align := 4 }] }, early := true },
    -- `noRecord` with a general-purpose save area (NGRN 3) and no saved registers.
    { cfg := { leaf := true, start := some ⟨3, 0⟩ }, early := true },
    -- `empty`.
    { cfg := { leaf := true }, early := true },
    -- `twoStep`: an 8-byte outgoing area and no locals (A_b = 16).
    { cfg := { saved := [.x20], slots := [{ size := 8, purpose := .outgoingArgs }] }, early := true,
      got := true },
    -- `realigned` to a page, with a GP area at an odd NGRN.
    { cfg := { saved := [.x19, .x20, .x21], start := some ⟨5, 8⟩,
               slots := [{ size := 8, log2Align := 12 }, { size := 16, purpose := .outgoingArgs }] },
      early := true, udf := true },
    -- A 32-aligned local above an 8-byte outgoing area, realigned, as a leaf with a frame
    -- pointer.
    { cfg := { leaf := true, framePointer := true, slots := [{ size := 8, purpose := .outgoingArgs },
               { size := 4, log2Align := 5 }] }, early := true },
    -- NGRN 0 and 8, with every callee-saved register.
    { cfg := { saved := CalleeSaved.all, start := some ⟨0, 0⟩, slots := [{ size := 40 }] },
      early := true },
    { cfg := { leaf := true, saved := CalleeSaved.all.reverse, start := some ⟨8, 16⟩ },
      early := true },
    -- Past 1 MiB (the two-immediate allocation) and past 2^24 bytes (movz/movk x16, uxtx), as
    -- calls and leaves, one realigned to a page.
    { cfg := big 0x180000 false, early := true },
    { cfg := big 0x180000 true 12, early := true, udf := true },
    { cfg := big 0x1000400 false, early := true, got := true },
    { cfg := big 0x1000400 true, early := false },
    -- Milestone 21 (step 21.15): protected, signed (both forms), BTI-padded and dynamic frames,
    -- each with an early return.
    { cfg := { stackProtector := true, saved := [.x19], slots := [{ size := 24 }] },
      early := true },
    { cfg := { stackProtector := true, pacRet := some .combined,
               slots := [{ size := 8 }, { size := 16, purpose := .outgoingArgs }] },
      early := true, bti := true, got := true },
    { cfg := { pacRet := some .adjacent, leaf := true }, early := true, bti := true },
    -- An unsigned BTI-padded frame (`bti c` first), with a call.
    { cfg := { saved := [.x21], slots := [{ size := 16 }] }, early := true, bti := true },
    { cfg := { pacRet := some .combined, leaf := true, saved := [.x20], start := some ⟨2, 0⟩ },
      early := true, udf := true },
    { cfg := { dynamic := true, saved := [.x19, .x21],
               slots := [{ size := 16 }, { size := 16, purpose := .outgoingArgs },
                         { size := 8, log2Align := 3, purpose := .spill }] },
      early := true, dyn := some { alloca := false, size := 5000, inReg := true, log2Align := 6 } },
    { cfg := { dynamic := true, alloca := true, pacRet := some .adjacent, saved := [.x22, .x19] },
      early := true, bti := true,
      dyn := some { alloca := true, size := 70000, inReg := false, log2Align := 12 } },
    { cfg := { dynamic := true, leaf := true, pacRet := some .combined, saved := [.x19],
               slots := [{ size := 8, log2Align := 3, purpose := .spill }] },
      early := true, dyn := some { alloca := false, size := 0, inReg := false, log2Align := 4 } },
    -- Protected dynamic frames (the canary at `x29 - 8`): mark, dynAlloc of more than a page and
    -- release, with a call and its stack arguments; and a signed leaf with `alloca`.
    { cfg := { dynamic := true, stackProtector := true, saved := [.x19, .x20],
               slots := [{ size := 24 }, { size := 16, purpose := .outgoingArgs },
                         { size := 8, log2Align := 3, purpose := .spill }] },
      early := true, got := true,
      dyn := some { alloca := false, size := 9000, inReg := true, log2Align := 5 } },
    { cfg := { dynamic := true, alloca := true, leaf := true, stackProtector := true,
               pacRet := some .combined, saved := [.x19], slots := [{ size := 8 }] },
      early := true, bti := true, udf := true,
      dyn := some { alloca := true, size := 100, inReg := false, log2Align := 4 } } ]

def main (args : List String) : IO UInt32 := do
  let [seedS, countS, out] := args
    | IO.eprintln "usage: a64-frames-gen SEED COUNT OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some count := countS.toNat? | IO.eprintln "bad count"; return 2
  let random : List Case :=
    (List.range count).mapM (fun _ => genCase) |>.run' (UInt64.ofNat (2 * seed + 1))
  let cases := random ++ directedCases
  for (c, i) in cases.zipIdx do
    if let .error e := c.cfg.check then
      IO.eprintln s!"a64-frames-gen: gen_f{i}: {e}"; return 1
  -- Each function is its own checked program (`AArch64Asm.emit`, PIE: the functions refer only
  -- to their own labels and to the helpers), and `frames.s` is their sources one after the
  -- other. Checking them one by one keeps the time linear in COUNT; the whole program at once
  -- takes time quadratic in its size.
  let mut src := ""
  for (c, i) in cases.zipIdx do
    let (items, sym) := functionItems c i
    let prog : AArch64Asm.Program :=
      { sections := [{ name := .text, items }],
        symbols := [sym] ++ externs ++ (if c.cfg.stackProtector then protectorExterns else []) }
    -- `retaa` needs the `pauth` feature (`.arch_extension pauth`); no note is asked for (the
    -- target's `bti` and `pacRet` are off: the notes are step 21.14's).
    let features := if c.cfg.pacRet == some .combined then [Feature.pauth] else []
    match AArch64Asm.emit { codeModel := .pie, features } prog with
    | .ok s => src := src ++ s
    | .error es =>
      for e in es.toList.take 20 do IO.eprintln s!"a64-frames-gen: gen_f{i}: check: {e}"
      return 1
  -- Every shape occurs.
  let shapes := [Shape.empty, .noRecord, .onePush, .twoStep, .realigned]
  for sh in shapes do
    unless cases.any (·.cfg.shape == sh) do
      IO.eprintln s!"a64-frames-gen: no case of shape {repr sh}"; return 1
  -- Every milestone 21 kind occurs (the directed cases have each), and the counts are printed.
  let nOf (p : Case → Bool) := (cases.filter p).length
  let kinds : List (String × Nat) :=
    [("protected", nOf (·.cfg.stackProtector)),
     ("protected dynamic", nOf fun c => c.cfg.stackProtector && c.dyn.isSome),
     ("dynamic with mark and release", nOf fun c => c.dyn.any (!·.alloca)),
     ("dynamic with alloca", nOf fun c => c.dyn.any (·.alloca)),
     ("BTI-padded", nOf (·.bti)),
     ("BTI-padded by bti c (unsigned)", nOf fun c => c.bti && c.cfg.pacRet.isNone),
     ("signed, autiasp; ret", nOf (·.cfg.pacRet == some .adjacent)),
     ("signed, retaa", nOf (·.cfg.pacRet == some .combined))]
  for (k, n) in kinds do
    if n == 0 then IO.eprintln s!"a64-frames-gen: no {k} case"; return 1
  IO.println (s!"a64-frames-gen: seed {seed}: {cases.length} cases: " ++
    ", ".intercalate (kinds.map fun (k, n) => s!"{n} {k}"))
  -- The functions' sizes, for the driver's check that a trap interrupts the case's own
  -- function.
  src := src ++ "\t.section .rodata\n\t.globl frames_sizes\n\t.hidden frames_sizes\n" ++
    "\t.p2align 3\nframes_sizes:\n" ++
    String.join ((List.range cases.length).map fun i => s!"\t.quad .Lend_gen_f{i}-gen_f{i}\n") ++
    "\t.section .note.GNU-stack,\"\",@progbits\n"
  let mut hdr := "/* Generated by a64-frames-gen. */\n"
  for (c, i) in cases.zipIdx do
    hdr := hdr ++ s!"/* gen_f{i}: {(describe c).replace "*/" "* /"} */\nextern void gen_f{i}(void);\n"
  hdr := hdr ++ s!"#define FRAMES_NCASES {cases.length}\n"
  hdr := hdr ++ "static const struct frames_case frames_cases[] = {\n"
  for (c, i) in cases.zipIdx do
    hdr := hdr ++ s!"  \{gen_f{i}, \"{events c}\", {if c.early then 1 else 0}, {need c}ul, " ++
      s!"{nStackArgs (geometry c.cfg)}, {pacCode c}, {canarySp c}, {dynOut c}, {probeOff c}, " ++
      s!"{dynReleased c}},\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/frames.s") src
  IO.FS.writeFile (out ++ "/frames_cases.h") hdr
  -- The forms each function was asked for, which `check_cfi.py --forms` compares with the
  -- assembled instructions: the BTI pad, the signing, the protector, the dynamic area (and
  -- whether it is of at least a page, so its descent's probe loop runs), the helper call (0
  -- none, a leaf; 1 a direct `bl`; 2 through the GOT, `blr`), and the number of returns (the
  -- early one and the last); and the early return (which controls.py expects a run of) and
  -- whether a dynamic block is released before the last return (`dynReleased`, which
  -- controls.py uses to tell the paths on which the block is live at the failure call).
  IO.FS.writeFile (out ++ "/frames_forms.txt") <| String.join <| cases.zipIdx.map fun (c, i) =>
    s!"gen_f{i} bti={if c.bti then 1 else 0} pac={pacCode c} " ++
      s!"protector={if c.cfg.stackProtector then 1 else 0} dynamic={if c.dyn.isSome then 1 else 0} " ++
      s!"pages={if c.dyn.any (·.size ≥ 4096) then 1 else 0} early={if c.early then 1 else 0} " ++
      s!"call={if c.cfg.leaf then 0 else if c.got then 2 else 1} " ++
      s!"returns={if c.early then 2 else 1} released={dynReleased c}\n"
  return 0

end A64FramesGen

def main (args : List String) : IO UInt32 := A64FramesGen.main args
