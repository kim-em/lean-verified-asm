/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Frame.Layout
public import LeanX86Asm.Verified
import Kraken.X64.Parser

/-!
# Prologue, epilogue, CFI and the dynamic area

The code `Frame.enter`/`Frame.leave` emit for a `FrameConfig`, with its CFI. Everything is
computed from the configuration's layout (`LeanX86Asm.Frame.Layout`): the same numbers give the
instructions and the `.cfi_*` directives.

    enter:  pushq %rbp; movq %rsp, %rbp            (frame pointer)
            pushq %r  for each r in `pushes`
            andq $-A, %rsp; orq $0, (%rsp)         (over-aligned slots: realign, probe)
            subq $N, %rsp                          (unless N = 0 or in the red zone;
                                                    page by page with probes if N ≥ 4096)
    leave:  addq $N, %rsp                          (or leaq -8p(%rbp), %rsp with realignment
                                                    or a dynamic area; p = pushes)
            popq %r  for each r in `pushes`, reversed
            popq %rbp                              (frame pointer)
    ret

Kraken has `leave`, but with saved registers below `%rbp` it does not apply.

Stack-clash protection (`probeInterval` = 4096, the page size): the return address and the
pushes touch every word they move `%rsp` past; the allocation moves `%rsp` at most a page below
the last touched word before touching it again (`probedAlloc`), and the realignment is probed.
So when the prologue ends, `%rsp` is less than a page below a touched word, and the body's first
access (or `dynAlloc`'s first probe, or a call's return address) cannot skip a guard page.

CFI (DWARF register numbers from the psABI: `%rbp` 6, `%rsp` 7, `%rbx` 3, `%r12`–`%r15`
12–15): without a frame pointer the CFA is `%rsp` + offset, and every push, `subq`, `addq` and
pop is followed by `.cfi_def_cfa_offset`; with one, `.cfi_def_cfa_register %rbp` follows
`movq %rsp, %rbp`, and the CFA stays `%rbp + 16` until `popq %rbp` (`.cfi_def_cfa %rsp, 8`).
Each push is followed by `.cfi_offset r, -(8 + 8j)` (its slot relative to the CFA), each pop by
`.cfi_restore r`. An epilogue in the middle of the function is bracketed by
`.cfi_remember_state` / `.cfi_restore_state`, so the rows after it are the body's again.
-/

open Kraken.X64.Parser

@[expose] public section

namespace LeanX86Asm.Frame

/-! ## Instructions -/

def pushInstr (r : CalleeSaved) : _root_.Program := ⸨prog| pushq %❰r.reg❱ ⸩
def popInstr (r : CalleeSaved) : _root_.Program := ⸨prog| popq %❰r.reg❱ ⸩
def fpSetup : _root_.Program := ⸨prog|
  pushq %rbp
  movq %rsp, %rbp
⸩
def popRbp : _root_.Program := ⸨prog| popq %rbp ⸩
def subRsp (n : Nat) : _root_.Program := ⸨prog| subq $❰.int64 (.ofNat n)❱, %rsp ⸩
def addRsp (n : Nat) : _root_.Program := ⸨prog| addq $❰.int64 (.ofNat n)❱, %rsp ⸩
/-- Round `%rsp` down to a multiple of `2 ^ k`. -/
def andRsp (k : Nat) : _root_.Program := ⸨prog| andq $❰.int64 (-(.ofNat (2 ^ k)))❱, %rsp ⸩
/-- `%rsp := %rbp + off`. -/
def rspFromRbp (off : Int) : _root_.Program := ⸨prog| leaq ❰.int64 (.ofInt off)❱(%rbp), %rsp ⸩
def retInstr : _root_.Program := ⸨prog| ret ⸩
/-- Touch the stack word at `%rsp` (a stack probe; the word is unchanged). -/
def probeRsp : _root_.Program := ⸨prog| orq $0, (%rsp) ⸩
/-- One page of a probed allocation: move `%rsp` down a page and touch it. -/
def probeStep : _root_.Program := subRsp probeInterval ++ probeRsp

/-- Allocate `n` bytes with probes: a page at a time, each page touched, then the remainder
(less than a page, untouched, so `%rsp` ends less than a page below a touched word). Unrolled,
so the code is straight-line and needs no scratch register. -/
def probedAlloc (n : Nat) : _root_.Program :=
  (List.replicate (n / probeInterval) probeStep).flatten ++
    (if n % probeInterval = 0 then [] else subRsp (n % probeInterval))

/-- Push the registers in order. -/
def pushesProg : List CalleeSaved → _root_.Program
  | [] => []
  | r :: rs => pushInstr r ++ pushesProg rs
/-- Pop the registers in reverse order. -/
def popsProg : List CalleeSaved → _root_.Program
  | [] => []
  | r :: rs => popsProg rs ++ popInstr r

namespace FrameConfig
variable (cfg : FrameConfig)

/-- The frame-pointer setup, if any. -/
def fpProg : _root_.Program := if cfg.fp then fpSetup else []
/-- The allocation, if any: one `subq` below a page, else page by page with probes. -/
def allocProg : _root_.Program :=
  if cfg.allocates then
    if cfg.frameSize < probeInterval then subRsp cfg.frameSize else probedAlloc cfg.frameSize
  else []
/-- The realignment, if any: round `%rsp` down to the largest slot alignment (at most a page,
see `FrameConfig.check`), and probe the new `%rsp`, as the gap may be most of a page. -/
def realignProg : _root_.Program :=
  if cfg.realign then andRsp cfg.maxLog2Align ++ probeRsp else []

/-- The prologue. The realignment comes before the allocation, so the allocation (a multiple
of the alignment) keeps the slot area base aligned. -/
def enterProg : _root_.Program :=
  cfg.fpProg ++ (pushesProg cfg.pushes ++ (cfg.realignProg ++ cfg.allocProg))

/-- Point `%rsp` back at the save area: from `%rbp` if `%rsp` is not statically known
(realignment, dynamic area), else by adding the allocation back. -/
def deallocProg : _root_.Program :=
  if cfg.realign || cfg.dynamic then rspFromRbp (-(8 * cfg.pushes.length : Int))
  else if cfg.allocates then addRsp cfg.frameSize else []

/-- The frame-pointer restore, if any. -/
def fpRestoreProg : _root_.Program := if cfg.fp then popRbp else []

/-- The epilogue up to (not including) `ret`. -/
def leaveProg : _root_.Program := cfg.deallocProg ++ (popsProg cfg.pushes ++ cfg.fpRestoreProg)

/-! ## CFI -/

/-- The CFA offset (from `%rsp`) after `j` saves. -/
def cfaAfter (j : Nat) : Int := 8 + 8 * j

/-- CFI of the prologue, indexed by `enterProg`'s directives. -/
def enterCfi : List (Nat × CfiDirective) :=
  let fpCfi : List (Nat × CfiDirective) :=
    if cfg.fp then [(1, .defCfaOffset 16), (1, .offset dwarfRbp (-16)), (2, .defCfaRegister dwarfRbp)]
    else []
  let s0 := if cfg.fp then 1 else 0
  let base := cfg.fpProg.length
  let pushCfi := (cfg.pushes.zipIdx).flatMap fun (r, j) =>
    (if cfg.fp then [] else [(base + j + 1, CfiDirective.defCfaOffset (cfaAfter (s0 + j + 1)))]) ++
      [(base + j + 1, .offset r.dwarf (-cfaAfter (s0 + j + 1)))]
  -- Without a frame pointer there is no realignment, and the CFA moves with every `subq`.
  let allocAt := base + cfg.pushes.length
  let allocCfi := if cfg.fp || !cfg.allocates then [] else
    if cfg.frameSize < probeInterval then
      [(allocAt + 1, CfiDirective.defCfaOffset (8 + cfg.frameBytes))]
    else
      let k := cfg.frameSize / probeInterval
      let top := cfaAfter cfg.saves
      (List.range k).map (fun i =>
        (allocAt + 2 * i + 1, CfiDirective.defCfaOffset (top + probeInterval * (i + 1)))) ++
      (if cfg.frameSize % probeInterval = 0 then [] else
        [(allocAt + 2 * k + 1, CfiDirective.defCfaOffset (8 + cfg.frameBytes))])
  fpCfi ++ pushCfi ++ allocCfi

/-- CFI of the epilogue, indexed by `leaveProg`'s directives. -/
def leaveCfi : List (Nat × CfiDirective) :=
  let d := cfg.deallocProg.length
  let deallocCfi := if cfg.fp || !cfg.allocates then [] else
    [(d, CfiDirective.defCfaOffset (cfaAfter cfg.saves))]
  let n := cfg.pushes.length
  let popCfi := (cfg.pushes.reverse.zipIdx).flatMap fun (r, j) =>
    (if cfg.fp then [] else [(d + j + 1, CfiDirective.defCfaOffset (cfaAfter (n - j - 1)))]) ++
      [(d + j + 1, .restore r.dwarf)]
  let fpCfi := if cfg.fp then [(d + n + 1, CfiDirective.defCfa dwarfRsp 8),
    (d + n + 1, .restore dwarfRbp)] else []
  deallocCfi ++ popCfi ++ fpCfi

/-- The registers the prologue changes: `%rsp`, `%rbp` with a frame pointer, the flags if it
adjusts `%rsp` arithmetically. -/
def enterClobbers : Clobbers where
  gprs := .rsp :: (if cfg.fp then [.rbp] else [])
  flags := cfg.allocates || cfg.realign

/-- The registers the epilogue changes: `%rsp`, the restored registers, the flags if it adds to
`%rsp`. -/
def leaveClobbers : Clobbers where
  gprs := .rsp :: (if cfg.fp then [.rbp] else []) ++ cfg.pushes.map CalleeSaved.reg64
  flags := !(cfg.realign || cfg.dynamic) && cfg.allocates

/-- The configurations `Frame.function` accepts:
* slot alignments up to a page (`2 ^ 12`), so the realignment gap is less than a page and one
  probe after it suffices;
* no dynamic area together with over-aligned slots (the realigned slots would need a second,
  stable base register);
* frames well below 2 GiB, so every `%rsp` adjustment, mask and slot displacement fits the
  sign-extended 32-bit immediates and displacements of x86-64.

Static configurations (`FrameConfig.static`) always pass. -/
def check : Except String Unit := do
  if cfg.maxLog2Align > 12 then
    throw s!"FrameConfig: slot alignment 2^{cfg.maxLog2Align} is above a page (2^12)"
  if cfg.dynamic && cfg.overAligned then
    throw "FrameConfig: a dynamic area with over-aligned slots is not supported"
  unless cfg.frameBytes + 2 ^ cfg.maxLog2Align + 16 < 2 ^ 31 do
    throw s!"FrameConfig: the frame ({cfg.frameBytes} bytes) is too large for 32-bit displacements"

/-- `check` passes. -/
def valid : Bool := match cfg.check with
  | .ok _ => true
  | .error _ => false

end FrameConfig

/-- A frame configuration that passed `FrameConfig.check`. The dynamic-area operations take one,
so they cannot be used with a configuration `Frame.function` would reject. -/
structure CheckedFrameConfig where
  cfg : FrameConfig
  valid : cfg.valid = true

/-- The empty configuration, which is valid. -/
instance : Inhabited CheckedFrameConfig := ⟨⟨{}, by decide⟩⟩

/-- Check a configuration. -/
def FrameConfig.checked (cfg : FrameConfig) : Except String CheckedFrameConfig :=
  match h : cfg.check with
  | .ok _ => .ok ⟨cfg, by simp [FrameConfig.valid, h]⟩
  | .error e => .error e

/-- The prologue fragment. It takes a checked configuration, so it is never emitted for one
`FrameConfig.check` rejects (immediates out of range, alignments above a page). -/
def enter (c : CheckedFrameConfig) : Fragment where
  prog := c.cfg.enterProg
  cfi := c.cfg.enterCfi
  clobbers := c.cfg.enterClobbers

/-- The epilogue fragment, without the `ret` (for a checked configuration). -/
def leave (c : CheckedFrameConfig) : Fragment where
  prog := c.cfg.leaveProg
  cfi := c.cfg.leaveCfi
  clobbers := c.cfg.leaveClobbers

/-- The epilogue and `ret`. Unless it is the function's last, the unwind state is saved before
it and restored after it, so the code that follows it unwinds as the body does. -/
def epilogue (c : CheckedFrameConfig) (last : Bool := true) : Fragment :=
  let f := leave c ++ { prog := retInstr }
  if last then f
  else { f with cfi := (0, .rememberState) :: f.cfi ++ [(f.prog.length, .restoreState)] }

/-- A whole function as program items: `name:`, `.cfi_startproc`, the prologue, the body, the
final epilogue and `ret`, `.cfi_endproc`. The body may contain further epilogues
(`epilogue c (last := false)`). -/
def function (cfg : FrameConfig) (name : String) (body : Fragment) :
    Except String (List (Item x86_64)) := do
  let c ← cfg.checked
  return [Item.kraken (A := x86_64) (.label name), .cfi .startproc] ++
    (enter c ++ body ++ epilogue c).items ++ [.cfi .endproc]

/-! ## The dynamic area (unverified, TODO for milestone 8)

A dynamic frame has a frame pointer and no realignment (`FrameConfig.check`). Static slots must
then be addressed from `%rbp` (`FrameConfig.rbpOffset`), outgoing arguments from `%rsp`. -/

/-- A slot that can hold a mark: in range, at least 8 bytes, 8-byte aligned, and not an
outgoing-argument slot (those move with `%rsp`), in a dynamic frame. -/
def checkMarkSlot (c : CheckedFrameConfig) (i : Nat) : Except String Unit := do
  let cfg := c.cfg
  unless cfg.dynamic do throw "Frame.mark/release: the frame has no dynamic area"
  unless i < cfg.slots.length do throw s!"Frame.mark/release: no slot {i}"
  let sl := slotAt cfg.slots i
  unless 8 ≤ sl.size do throw s!"Frame.mark/release: slot {i} is smaller than 8 bytes"
  unless 3 ≤ sl.log2Align do throw s!"Frame.mark/release: slot {i} is not 8-byte aligned"
  if sl.purpose == .outgoingArgs then
    throw s!"Frame.mark/release: slot {i} is an outgoing-argument slot"

/-- `Frame.mark`: save `%rsp` in slot `i`. -/
def mark (c : CheckedFrameConfig) (i : Nat) : Except String Fragment := do
  checkMarkSlot c i
  let cfg := c.cfg
  return { prog := ⸨prog| movq %rsp, ❰.int64 (.ofInt (cfg.rbpOffset i))❱(%rbp) ⸩ }

/-- `Frame.release`: restore `%rsp` from the mark in slot `i`, freeing everything allocated
since. -/
def release (c : CheckedFrameConfig) (i : Nat) : Except String Fragment := do
  checkMarkSlot c i
  let cfg := c.cfg
  return { prog := ⸨prog| movq ❰.int64 (.ofInt (cfg.rbpOffset i))❱(%rbp), %rsp ⸩
           clobbers := { gprs := [.rsp] } }

/-- The bytes at the bottom of the frame for outgoing arguments, rounded to 16. -/
def outgoingArea (cfg : FrameConfig) : Nat :=
  alignUp (((List.range cfg.slots.length).filter fun i =>
    (slotAt cfg.slots i).purpose == .outgoingArgs).foldl
      (fun m i => max m (cfg.offset i + (slotAt cfg.slots i).size)) 0) 16

/-- The largest supported `dynAlloc` alignment (log 2): `-2^k` must fit a sign-extended
32-bit immediate. -/
def maxDynLog2Align : Nat := 30

/-- `Frame.dynAlloc`: allocate `%size` bytes (a register, unchanged) aligned to
`2 ^ max 4 log2Align`, and leave the block's address in `%dst`.

The block is `(%rsp - %size)` rounded down to the alignment, and the new `%rsp` is the block
minus the outgoing-argument area `O` (a multiple of 16). So the block is below every slot, the
outgoing arguments of later calls are at `%rsp` below it, and `%rsp` stays 16-byte aligned.

The target is computed and checked before `%rsp` moves: if `%rsp - %size` or the subtraction
of `O` would wrap below address 0 (an oversized request), the code traps (`ud2`) with `%rsp`
unchanged. Otherwise the distance `%rsp - target` is an unsigned count, so it cannot be
mistaken for a move up.

Stack-clash protection: the current `%rsp` is probed first, then `%rsp` moves down a page at a
time, each page probed, and the final `%rsp` (less than a page further down, the alignment
padding included) is probed too. So no word is ever more than a page below a touched one, and
the next `dynAlloc` or call starts from a touched `%rsp`.

`%dst` must differ from `%size`, `%rsp` and `%rbp` (the frame pointer and CFA base); `%size`
must not be `%rsp`. `lbl` must be a fresh label prefix. -/
def dynAlloc (c : CheckedFrameConfig) (size dst : Reg64) (lbl : String) (log2Align : Nat := 4) :
    Except String Fragment := do
  let cfg := c.cfg
  unless cfg.dynamic do throw "Frame.dynAlloc: the frame has no dynamic area"
  if dst == .rsp || dst == .rbp then
    throw "Frame.dynAlloc: the destination must not be %rsp or %rbp"
  if dst == size then throw "Frame.dynAlloc: the destination must differ from the size register"
  if size == .rsp then throw "Frame.dynAlloc: the size register must not be %rsp"
  if log2Align > maxDynLog2Align then
    throw s!"Frame.dynAlloc: alignment 2^{log2Align} is above 2^{maxDynLog2Align}"
  let k := max 4 log2Align
  let d : Reg .W64 := .low dst .W64
  let sz : Reg .W64 := .low size .W64
  let loop := lbl ++ "_probe"
  let done := lbl ++ "_done"
  let ovf := lbl ++ "_overflow"
  let O := outgoingArea cfg
  return {
    prog := ⸨prog|
        orq $0, (%rsp)
        movq %rsp, %❰d❱
        subq %❰sz❱, %❰d❱
        jb ❰ovf❱
        andq $❰.int64 (-(.ofNat (2 ^ k)))❱, %❰d❱
        subq $❰.int64 (.ofNat O)❱, %❰d❱
        jb ❰ovf❱
        negq %❰d❱
        addq %rsp, %❰d❱
      ❰loop❱:
        cmpq $❰.int64 (.ofNat probeInterval)❱, %❰d❱
        jb ❰done❱
        subq $❰.int64 (.ofNat probeInterval)❱, %rsp
        orq $0, (%rsp)
        subq $❰.int64 (.ofNat probeInterval)❱, %❰d❱
        jmp ❰RelRegOrMem.rel (.sub (.label loop) .after_current_instruction)❱
      ❰ovf❱:
        ud2
      ❰done❱:
        subq %❰d❱, %rsp
        orq $0, (%rsp)
        leaq ❰.int64 (.ofNat O)❱(%rsp), %❰d❱
      ⸩
    clobbers := { gprs := [.rsp, dst], flags := true } }

end LeanX86Asm.Frame
