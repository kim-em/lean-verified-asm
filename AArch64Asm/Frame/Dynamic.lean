/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Code
public import AArch64Asm.Builtin

/-!
# The AArch64 dynamic area: the code

The blocks of a frame's dynamic area (milestone 21, step 21.4), x86-64's `X86Asm.Frame.Code`
dynamic-area section on AArch64: `Frame.dynAlloc` (and `Frame.alloca`) allocates a block below
the current `sp`, `Frame.mark` saves `sp` in a slot and `Frame.release` restores it. Their
contracts are in `AArch64Asm.Frame.Proof.Dynamic`. The body parts that carry them are
`FnPart.dynAlloc`, `alloca`, `mark` and `release` (`AArch64Asm.Frame.Function`, step 21.5a), and
the frame invariant with the live blocks is `FrameInvD` (`AArch64Asm.Frame.DynSpec`). These
builders take a `FrameConfig` and check what they need of it themselves; each is its `…In` form
(`dynAllocIn`, `allocaIn`, `markIn`, `releaseIn`) at the frame's `DynCtx`, which holds the
geometry, the slots and the layout check, so a body's parts share one (`FnPart.ok`).

**The allocation** of `N` bytes (`size`: a register, or a constant below `2^31`) at the current
`sp = C`, aligned to `2^k` (`4 ≤ k ≤ 12`), with the padded outgoing area `O` (`outPad`) below it,
is x86-64's formula: the block is `D = alignDown(C − N, 2^k)` (`dynBlock`), returned in `dst`,
and the new `sp` is `T = D − O` (`dynTarget`). The code (`dynAllocProg`, then `dynResult`):

```
  <movz/movk x17, #N, for a constant size>
  subs x16, sp, xN, uxtx          // C − N            (xN the size register, or x17)
  b.lo .Ltrap                     // N > C: would wrap
  and  x16, x16, #-2^k            // D
  subs x16, x16, #O               // T = D − O        (x17 := O and a register subs if O ≥ 2^12)
  b.hs .Lok
.Ltrap:
  brk  #0x3e8                     // sp unchanged
.Lok:
  sub  x17, sp, x16, uxtx         // R = C − T, the distance
  lsr  x16, x17, #12              // its pages q
  and  x17, x17, #0xfff           // and the rest r
  cbz  x16, .Lrest
.Lloop:                           // step 21.3's probe loop, q times
  sub  sp, sp, #1, lsl #12
  ldr  xzr, [sp]
  sub  x16, x16, #1
  cbnz x16, .Lloop
.Lrest:
  cbz  x17, .Ldone
  sub  sp, sp, x17, uxtx
  ldr  xzr, [sp]                  // the final probe, at T
.Ldone:
  add  dst, sp, #O                // dst = D          (dst := O and a register add if O ≥ 2^12)
```

* Both checks, and so the trap, come before any write of `sp` (`dynCheck`, whose every
  instruction leaves `sp` alone, `dynCheck_noSp`). A branch on the carry follows only an
  instruction that sets it, so a constant size is put in `x17` first.
* `sp` stays 16-byte aligned: `T` is (`k ≥ 4`, `O` a multiple of 16), so is the distance, and
  each step down is a page or the rest of the distance, a multiple of 16.
* The probes are at `C − 4096 i` for each page `i` and, unless the distance is a multiple of a
  page, at `T` (`dynProbeAddrs`): each new one at most a page below the last, the first at most a
  page below `C`, the last at `T` (`dynProbeAddrs_chain`, `dynProbeAddrs_last`). A zero distance
  probes nothing (`dynProbeAddrs_zero`).
* The clobbers are `x16`, `x17`, `dst`, NZCV and `sp` (`dynClobbers`).

**Marks.** A mark slot is a slot of 8 bytes or more, 8-byte aligned, not an outgoing-argument
slot, of a dynamic frame without `alloca`; it is addressed from `x29`, `m` bytes below it
(`Geometry.markFromFp`: a dynamic frame is `twoStep`, so `x29 = E − P` and the body area is the
`A_b` bytes below it). `Frame.mark i` is `mov x16, sp` and a store of `x16` there, `stur x16,
[x29, #-m]` for `m ≤ 256`, else through `x17` (`x17 := m; sub x17, x29, x17, uxtx; str x16,
[x17]`). `Frame.release i` loads the mark into `x16` the same way, then

```
  cmp  sp, x16
  b.ls .Lok
  brk  #0x3e8                     // the mark is below sp: sp unchanged
.Lok:
  mov  sp, x16
```

so a release never moves `sp` down (decision 45, Q8 a): only a mark numerically below the
current `sp` traps. A stale mark at or above `sp` is accepted (an inner mark whose block was
empty holds the same address as the outer one), so keeping marks LIFO-live is a contract
matter (`FrameInvD`'s live marks, step 21.5a). The check is
`cmp sp, x16`, the operand order that encodes (`as` 2.46 refuses `cmp x16, sp`).
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm
open VerifiedAsm.Frame

namespace AArch64Asm.Frame

open Emit (ins)

/-! ## Operands -/

/-- `xN, uxtx`, an extended-register operand of the whole register. -/
def extX (r : XReg) : ExtOrImmReg :=
  .ext { reg := ⟨.W64, xz r⟩, ext := { type := .UXTX, amount := .E0 } }

/-- The size of a dynamic allocation: a register (read once), or a constant below `2^31`. -/
inductive DynSize where
  | reg (r : XReg)
  | imm (n : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace DynSize

/-- The side conditions `Frame.dynAlloc` checks: a size register is not a scratch register
(`x16`, `x17`), a constant is below `2^31`. -/
def ok : DynSize → Prop
  | .reg r => r ≠ .X16 ∧ r ≠ .X17
  | .imm n => n < 2 ^ 31

/-- The register the size is subtracted from `sp` in: itself, or `x17` holding the constant. -/
def src : DynSize → XReg
  | .reg r => r
  | .imm _ => .X17

/-- Put a constant size in `x17` (`movz`/`movk`); nothing for a register. -/
def prep : DynSize → Code
  | .reg _ => []
  | .imm n => movInto .X17 n

end DynSize

/-- The largest `dynAlloc` alignment (log 2): a page, the limit `FrameConfig.checkLayout`
applies to slots. Every `-2^k` for `4 ≤ k ≤ 12` is a logical immediate (`dynMask_encodable`). -/
def maxDynLog2Align : Nat := 12

/-! ## The allocation -/

/-- The labels of an allocation with label prefix `lbl`. -/
def dynTrap (lbl : String) : Kraken.Label := lbl ++ "_trap"
def dynOk (lbl : String) : Kraken.Label := lbl ++ "_ok"
def dynLoopLabel (lbl : String) : Kraken.Label := lbl ++ "_loop"
def dynRest (lbl : String) : Kraken.Label := lbl ++ "_rest"
def dynDone (lbl : String) : Kraken.Label := lbl ++ "_done"

/-- `brk #0x3e8`, the trap (`Builtin.trapImm`, GCC's `__builtin_trap()`). -/
def trapInstr : Directive := ins (.BRK Builtin.trapImm)

/-- `x16 := x16 − O`, setting the flags: `subs x16, x16, #O`, or for `O ≥ 2^12` `x17 := O` and
`subs x16, x16, x17, uxtx`. -/
def subsOut (O : Nat) : Code :=
  if O < 2 ^ 12 then [ins (.SUBS_e (xz .X16) (xs .X16) (imm12 O))]
  else movInto .X17 O ++ [ins (.SUBS_e (xz .X16) (xs .X16) (extX .X17))]

/-- **The checks** of an allocation: `x16 := T = alignDown(sp − size, 2^k) − O`, trapping
(`brk`, at `dynTrap lbl`) if `sp − size` or the subtraction of `O` would wrap, else on at
`dynOk lbl`, the end. No instruction of it writes `sp`. -/
def dynCheck (size : DynSize) (k O : Nat) (lbl : String) : Code :=
  size.prep ++
  [ins (.SUBS_e (xz .X16) spReg (extX size.src)),
   ins (.B_cond .CC (.label (dynTrap lbl))),
   ins (.AND_i (xs .X16) (xz .X16) (.int64 (-(.ofNat (2 ^ k)))))] ++
  subsOut O ++
  [ins (.B_cond .CS (.label (dynOk lbl))),
   .label (dynTrap lbl), trapInstr,
   .label (dynOk lbl)]

/-- **The descent** from `sp = C` to `x16 = T`: the distance `R = C − T` split into pages
`q = R >> 12` and the rest `r = R & 0xfff`; step 21.3's probe loop (`loopProg`'s head and body,
at `dynLoopLabel lbl`) `q` times, then, if `r ≠ 0`, `sub sp, sp, x17, uxtx` and a probe. -/
def dynDescent (lbl : String) : Code :=
  [ins (.SUB_e (xs .X17) spReg x16uxtx),
   ins (.UBFM (xz .X16) (xz .X17) 12 63),
   ins (.AND_i (xs .X17) (xz .X17) (.int64 (.ofNat 4095))),
   ins (.CBZ (xz .X16) (.label (dynRest lbl))),
   .label (dynLoopLabel lbl), subImm spReg spReg 1 true, probeInstr,
     subImm (xs .X16) (xs .X16) 1, ins (.CBNZ (xz .X16) (.label (dynLoopLabel lbl))),
   .label (dynRest lbl),
   ins (.CBZ (xz .X17) (.label (dynDone lbl))),
   ins (.SUB_e spReg spReg (extX .X17)),
   probeInstr,
   .label (dynDone lbl)]

/-- **The allocation sequence**, without the result: the checks, then the descent. -/
def dynAllocProg (size : DynSize) (k O : Nat) (lbl : String) : Code :=
  dynCheck size k O lbl ++ dynDescent lbl

/-- **The result**: `dst := sp + O`, the block (`add dst, sp, #O`, or for `O ≥ 2^12`
`dst := O` and `add dst, sp, dst, uxtx`). -/
def dynResult (O : Nat) (dst : XReg) : Code :=
  if O < 2 ^ 12 then [addImm (xs dst) spReg O]
  else movInto dst O ++ [ins (.ADD_e (xs dst) spReg (extX dst))]

/-- The index of the trap's `brk` in `dynAllocProg` (and `dynCheck`). -/
def dynTrapIdx (size : DynSize) (O : Nat) : Nat := size.prep.length + 3 + (subsOut O).length + 2

/-- The probes of a descent of `R` bytes from `C`, in order: a page below each one before
(`C − 4096 i`, `1 ≤ i ≤ R / 4096`), then `C − R` unless `R` is a multiple of a page. -/
def dynProbeAddrs (C R : Nat) : List Nat :=
  (List.range (R / 4096)).map (fun i => C - 4096 * (i + 1)) ++
    (if R % 4096 = 0 then [] else [C - R])

/-! ## Marks -/

/-- `ldur`/`stur`'s offset range below the base: 256. -/
def unscaledMin : Nat := 256

/-- `x17 := x29 − m` (`movz`/`movk x17, #m`, `sub x17, x29, x17, uxtx`). -/
def fpBelowX17 (m : Nat) : Code := movInto .X17 m ++ [ins (.SUB_e (xs .X17) (xs .X29) (extX .X17))]

/-- `[x17]`. -/
def x17Addr : AddrExpr := { base := xs .X17, off := .imm { imm := .int64 0, index := none } }

/-- Store `x16` at `x29 − m`. -/
def storeMark (m : Nat) : Code :=
  if m ≤ unscaledMin then [ins (.STUR (xz .X16) ⟨xs .X29, .int64 (.ofInt (-(m : Int)))⟩)]
  else fpBelowX17 m ++ [ins (.STR (xz .X16) x17Addr)]

/-- Load `x16` from `x29 − m`. -/
def loadMark (m : Nat) : Code :=
  if m ≤ unscaledMin then [ins (.LDUR (xz .X16) ⟨xs .X29, .int64 (.ofInt (-(m : Int)))⟩)]
  else fpBelowX17 m ++ [ins (.LDR (xz .X16) (.addr x17Addr))]

/-- **`mark`**: `mov x16, sp`, and `x16` stored at `x29 − m`. -/
def markProg (m : Nat) : Code := addImm (xs .X16) spReg 0 :: storeMark m

/-- The label of a release with label prefix `lbl`. -/
def relOk (lbl : String) : Kraken.Label := lbl ++ "_ok"

/-- **`release`**: the mark at `x29 − m` loaded into `x16`; `cmp sp, x16; b.ls ok`; the trap;
`ok: mov sp, x16`. -/
def releaseProg (m : Nat) (lbl : String) : Code :=
  loadMark m ++
  [ins (.SUBS_e (.low .XZR .W64) spReg (extX .X16)),
   ins (.B_cond .LS (.label (relOk lbl))),
   trapInstr,
   .label (relOk lbl),
   addImm spReg (xs .X16) 0]

/-- The index of the release's `brk`. -/
def relTrapIdx (m : Nat) : Nat := (loadMark m).length + 2

/-! ## The builders -/

/-- Slot `i` of a dynamic frame is `markFromFp i` bytes below `x29`: the body area is the `A_b`
bytes below the record, which `x29` points at (`twoStep`, `dynamic_shape`). -/
def Geometry.markFromFp (g : Geometry) (i : Nat) : Nat := g.A_b - g.slotOff i

/-- What every dynamic-area builder needs of the frame: a dynamic area, and a valid layout
(`FrameConfig.check` adds only the refusal of a dynamic area with a stack protector). -/
def checkDynamic (d : DynCtx) (what : String) : Except String Unit := do
  unless d.cfg.dynamic do throw s!"{what}: the frame has no dynamic area"
  match d.layout with
  | .ok _ => pure ()
  | .error e => throw s!"{what}: {e}"

/-- A slot that can hold a mark: in range, at least 8 bytes, 8-byte aligned, and not an
outgoing-argument slot (those are at the moving `sp`), in a dynamic frame without `alloca`
(whose blocks a release could free). -/
def checkMarkSlotIn (d : DynCtx) (i : Nat) : Except String Unit := do
  checkDynamic d "Frame.mark/release"
  if d.cfg.alloca then
    throw "Frame.mark/release: the frame uses Frame.alloca (FrameConfig.alloca), whose blocks \
      a release could free"
  unless i < d.slots.size do throw s!"Frame.mark/release: no slot {i}"
  let sl := d.slot i
  unless 8 ≤ sl.size do throw s!"Frame.mark/release: slot {i} is smaller than 8 bytes"
  unless 3 ≤ sl.log2Align do throw s!"Frame.mark/release: slot {i} is not 8-byte aligned"
  if sl.purpose == .outgoingArgs then
    throw s!"Frame.mark/release: slot {i} is an outgoing-argument slot"

/-- `checkMarkSlotIn` of `cfg`'s context. -/
def checkMarkSlot (cfg : FrameConfig) (i : Nat) : Except String Unit :=
  checkMarkSlotIn (DynCtx.of cfg) i

/-- `Frame.mark` in a context. -/
def markIn (d : DynCtx) (i : Nat) : Except String Fragment := do
  checkMarkSlotIn d i
  return { prog := markProg (d.g.markFromFp i), clobbers := { xregs := [.X16, .X17] } }

/-- `Frame.mark`: save `sp` in slot `i`. Clobbers `x16` (and `x17` for a slot more than 256 bytes
below `x29`). -/
def mark (cfg : FrameConfig) (i : Nat) : Except String Fragment := markIn (DynCtx.of cfg) i

/-- `Frame.release` in a context. -/
def releaseIn (d : DynCtx) (i : Nat) (lbl : String) : Except String Fragment := do
  checkMarkSlotIn d i
  return { prog := releaseProg (d.g.markFromFp i) lbl,
           clobbers := { xregs := [.X16, .X17], sp := true, nzcv := true } }

/-- `Frame.release`: restore `sp` from the mark in slot `i`, freeing everything allocated since;
trap if the mark is below `sp`. `lbl` must be a fresh label prefix (`lbl_ok`). -/
def release (cfg : FrameConfig) (i : Nat) (lbl : String) : Except String Fragment :=
  releaseIn (DynCtx.of cfg) i lbl

/-- What `Frame.dynAlloc` changes: `sp`, `x16`, `x17`, `dst` and NZCV. -/
def dynClobbers (dst : XReg) : Clobbers := { xregs := [.X16, .X17, dst], sp := true, nzcv := true }

/-- `Frame.dynAlloc` in a context. -/
def dynAllocIn (d : DynCtx) (size : DynSize) (dst : XReg) (lbl : String)
    (log2Align : Nat := 4) : Except String Fragment := do
  checkDynamic d "Frame.dynAlloc"
  if dst == .X16 || dst == .X17 || dst == .X18 then
    throw "Frame.dynAlloc: the destination must not be x16 or x17 (the scratch registers) or x18"
  let g := d.g
  if let some (_, n) := (FnPart.keeps g).find? (·.1 == dst) then
    throw s!"Frame.dynAlloc: the destination {n} is a register the body must keep"
  match size with
  | .reg r =>
    if r == .X16 || r == .X17 then
      throw "Frame.dynAlloc: the size register must not be x16 or x17 (the scratch registers)"
  | .imm n =>
    unless n < 2 ^ 31 do throw s!"Frame.dynAlloc: the constant size {n} is not below 2^31"
  if log2Align > maxDynLog2Align then
    throw s!"Frame.dynAlloc: alignment 2^{log2Align} is above 2^{maxDynLog2Align}"
  let k := max 4 log2Align
  let O := g.outPad
  return { prog := dynAllocProg size k O lbl ++ dynResult O dst, clobbers := dynClobbers dst }

/-- `Frame.dynAlloc`: allocate `size` bytes aligned to `2 ^ max 4 log2Align` and leave the
block's address in `dst` (see the module docstring). `size` is a register other than `x16` and
`x17`, or a constant below `2^31`; `dst` is not `x16`, `x17` or `x18`, nor a register the frame
row keeps (`FnPart.keeps`: `x29`, and the callee-saved registers the frame does not save). `dst`
may be the size register, which is then not preserved; otherwise the size register is unchanged.
`lbl` must be a fresh label prefix (`lbl_trap`, `lbl_ok`, `lbl_loop`, `lbl_rest`, `lbl_done`). -/
def dynAlloc (cfg : FrameConfig) (size : DynSize) (dst : XReg) (lbl : String)
    (log2Align : Nat := 4) : Except String Fragment :=
  dynAllocIn (DynCtx.of cfg) size dst lbl log2Align

/-- `Frame.alloca` in a context. -/
def allocaIn (d : DynCtx) (size : DynSize) (dst : XReg) (lbl : String)
    (log2Align : Nat := 4) : Except String Fragment := do
  unless d.cfg.alloca do
    throw "Frame.alloca: the frame does not have FrameConfig.alloca (which rules out releases)"
  dynAllocIn d size dst lbl log2Align

/-- `Frame.alloca`: `dynAlloc` without a mark, for `alloca`: the block lives until the function
returns, when the epilogue (which restores `sp` from `x29` in a dynamic frame) frees it with
everything else the function allocated. The frame must have `FrameConfig.alloca`, which makes
`Frame.mark`/`Frame.release` fail, so no release can free the block early. -/
def alloca (cfg : FrameConfig) (size : DynSize) (dst : XReg) (lbl : String)
    (log2Align : Nat := 4) : Except String Fragment :=
  allocaIn (DynCtx.of cfg) size dst lbl log2Align

end AArch64Asm.Frame
