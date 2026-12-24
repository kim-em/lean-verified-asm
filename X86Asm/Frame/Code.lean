/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Frame.Layout
public import X86Asm.Verified
public import X86Asm.Program.CodeModel
import Kraken.X64.Parser

/-!
# Prologue, epilogue, CFI and the dynamic area

The code `Frame.enter`/`Frame.leave` emit for a `FrameConfig`, with its CFI. Everything is
computed from the configuration's layout (`X86Asm.Frame.Layout`): the same numbers give the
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

open VerifiedAsm VerifiedAsm.Frame
namespace X86Asm.Frame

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

/-! ## The CFI is at the code's positions -/

namespace FrameConfig
variable (cfg : FrameConfig)

theorem length_pushesProg : ∀ rs : List CalleeSaved, (pushesProg rs).length = rs.length
  | [] => rfl
  | r :: rs => by
    simp only [pushesProg, List.length_append, length_pushesProg rs, List.length_cons]
    rw [show (pushInstr r).length = 1 from rfl]
    omega

theorem length_popsProg : ∀ rs : List CalleeSaved, (popsProg rs).length = rs.length
  | [] => rfl
  | r :: rs => by
    simp only [popsProg, List.length_append, length_popsProg rs, List.length_cons]
    rw [show (popInstr r).length = 1 from rfl]

theorem length_probedAlloc (n : Nat) : (probedAlloc n).length =
    2 * (n / probeInterval) + if n % probeInterval = 0 then 0 else 1 := by
  unfold probedAlloc
  rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate_nat,
    show probeStep.length = 2 from rfl]
  split
  · simp only [List.length_nil]; omega
  · rw [show (subRsp (n % probeInterval)).length = 1 from rfl]; omega

theorem length_fpProg : cfg.fpProg.length = if cfg.fp then 2 else 0 := by
  unfold fpProg; split <;> rfl

theorem length_realignProg : cfg.realignProg.length = if cfg.realign then 2 else 0 := by
  unfold realignProg; split <;> rfl

theorem length_allocProg : cfg.allocProg.length =
    if cfg.allocates then
      if cfg.frameSize < probeInterval then 1 else (probedAlloc cfg.frameSize).length
    else 0 := by
  unfold allocProg
  split
  · split
    · rfl
    · rfl
  · rfl

theorem length_enterProg : cfg.enterProg.length =
    cfg.fpProg.length + cfg.pushes.length + cfg.realignProg.length + cfg.allocProg.length := by
  simp only [enterProg, List.length_append, length_pushesProg]
  omega

theorem length_leaveProg : cfg.leaveProg.length =
    cfg.deallocProg.length + cfg.pushes.length + if cfg.fp then 1 else 0 := by
  simp only [leaveProg, fpRestoreProg, List.length_append, length_popsProg]
  split <;> rfl

/-- The prologue's CFI is at its positions, so `Frame.enter` is a fragment: the frame pointer's
three entries are at its two directives, each push's entries after the push, and without a
frame pointer the allocation's `.cfi_def_cfa_offset` entries after its `subq`s: the `i`th page
of a probed allocation after its `subq`, `2 i + 1` directives in, the remainder's after the
last. -/
theorem enterCfi_le : ∀ e ∈ cfg.enterCfi, e.1 ≤ cfg.enterProg.length := by
  intro e he
  rw [length_enterProg]
  simp only [enterCfi, length_fpProg, List.mem_append, List.mem_flatMap] at he
  rcases he with (he | ⟨⟨r, j⟩, hj, he⟩) | he
  · split at he
    · rename_i hf
      rw [length_fpProg, ite_eq_left hf]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> (simp only; omega)
    · simp at he
  · have hj := (List.mem_zipIdx hj).2.1
    simp only [Nat.zero_add] at hj
    rw [length_fpProg]
    rcases he with he | he
    · split at he
      · simp at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; simp only; split <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp only; split <;> omega
  · split at he
    · simp at he
    · rename_i hc
      have hf' : ¬cfg.fp = true := fun h => hc (by simp [h])
      have ha : cfg.allocates = true := by
        cases h : cfg.allocates
        · exact absurd (by simp [h]) hc
        · rfl
      rw [length_fpProg, ite_eq_right hf', length_allocProg, ite_eq_left ha]
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at he
      split at he
      · rename_i hlt
        rw [ite_eq_left hlt]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; simp only; omega
      · rename_i hlt
        rw [ite_eq_right hlt, length_probedAlloc]
        simp only [List.mem_append, List.mem_map, List.mem_range] at he
        rcases he with ⟨i, hi, rfl⟩ | he
        · simp only; split <;> omega
        · split at he
          · simp at he
          · rename_i hm
            rw [ite_eq_right hm]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            subst he; simp only; omega

/-- The epilogue's CFI is at its positions, so `Frame.leave` is a fragment. -/
theorem leaveCfi_le : ∀ e ∈ cfg.leaveCfi, e.1 ≤ cfg.leaveProg.length := by
  intro e he
  rw [length_leaveProg]
  simp only [leaveCfi, List.mem_append, List.mem_flatMap] at he
  rcases he with (he | ⟨⟨r, j⟩, hj, he⟩) | he
  · split at he
    · simp at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp only; omega
  · have hj := (List.mem_zipIdx hj).2.1
    simp only [Nat.zero_add, List.length_reverse] at hj
    rcases he with he | he
    · split at he
      · simp at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; simp only; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp only; omega
  · split at he
    · rename_i hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [hf]
    · simp at he

end FrameConfig

/-- The prologue fragment. It takes a checked configuration, so it is never emitted for one
`FrameConfig.check` rejects (immediates out of range, alignments above a page). -/
def enter (c : CheckedFrameConfig) : Fragment where
  prog := c.cfg.enterProg
  cfi := c.cfg.enterCfi
  cfi_le := c.cfg.enterCfi_le
  clobbers := c.cfg.enterClobbers

/-- The epilogue fragment, without the `ret` (for a checked configuration). -/
def leave (c : CheckedFrameConfig) : Fragment where
  prog := c.cfg.leaveProg
  cfi := c.cfg.leaveCfi
  cfi_le := c.cfg.leaveCfi_le
  clobbers := c.cfg.leaveClobbers

/-- The epilogue and `ret`. Unless it is the function's last, the unwind state is saved before
it and restored after it, so the code that follows it unwinds as the body does. -/
def epilogue (c : CheckedFrameConfig) (last : Bool := true) : Fragment :=
  let f := leave c ++ { prog := retInstr }
  if last then f
  else f.bracketState

/-! ## The dynamic area

A dynamic frame has a frame pointer and no realignment (`FrameConfig.check`). Static slots must
then be addressed from `%rbp` (`FrameConfig.rbpOffset`), outgoing arguments from `%rsp`. The
contracts are in `X86Asm.Frame.Dynamic`. -/

/-- A slot that can hold a mark: in range, at least 8 bytes, 8-byte aligned, and not an
outgoing-argument slot (those move with `%rsp`), in a dynamic frame. -/
def checkMarkSlot (c : CheckedFrameConfig) (i : Nat) : Except String Unit := do
  let cfg := c.cfg
  unless cfg.dynamic do throw "Frame.mark/release: the frame has no dynamic area"
  if cfg.alloca then
    throw "Frame.mark/release: the frame uses Frame.alloca (FrameConfig.alloca), whose blocks \
      a release could free"
  unless i < cfg.slots.length do throw s!"Frame.mark/release: no slot {i}"
  let sl := slotAt cfg.slots i
  unless 8 ≤ sl.size do throw s!"Frame.mark/release: slot {i} is smaller than 8 bytes"
  unless 3 ≤ sl.log2Align do throw s!"Frame.mark/release: slot {i} is not 8-byte aligned"
  if sl.purpose == .outgoingArgs then
    throw s!"Frame.mark/release: slot {i} is an outgoing-argument slot"

/-- `movq %rsp, off(%rbp)`. -/
def markProg (off : Int) : _root_.Program := ⸨prog| movq %rsp, ❰.int64 (.ofInt off)❱(%rbp) ⸩
/-- `movq off(%rbp), %rsp`. -/
def releaseProg (off : Int) : _root_.Program := ⸨prog| movq ❰.int64 (.ofInt off)❱(%rbp), %rsp ⸩

/-- `Frame.mark`: save `%rsp` in slot `i`. -/
def mark (c : CheckedFrameConfig) (i : Nat) : Except String Fragment := do
  checkMarkSlot c i
  return { prog := markProg (c.cfg.rbpOffset i) }

/-- `Frame.release`: restore `%rsp` from the mark in slot `i`, freeing everything allocated
since. -/
def release (c : CheckedFrameConfig) (i : Nat) : Except String Fragment := do
  checkMarkSlot c i
  return { prog := releaseProg (c.cfg.rbpOffset i), clobbers := { gprs := [.rsp] } }

/-- The bytes at the bottom of the frame for outgoing arguments, rounded to 16. -/
def outgoingArea (cfg : FrameConfig) : Nat :=
  alignUp (((List.range cfg.slots.length).filter fun i =>
    (slotAt cfg.slots i).purpose == .outgoingArgs).foldl
      (fun m i => max m (cfg.offset i + (slotAt cfg.slots i).size)) 0) 16

/-- The largest supported `dynAlloc` alignment (log 2): `-2^k` must fit a sign-extended
32-bit immediate. -/
def maxDynLog2Align : Nat := 30

/-- The size of a dynamic allocation: a register (read once, unchanged), or a constant below
`2 ^ 31` (an immediate of `subq`). -/
inductive DynSize where
  | reg (r : Reg64)
  | imm (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The scratch register of `dynAlloc` (caller-saved, and no argument register). -/
def dynScratch : Reg64 := .r11

/-- `subq size, %r11`. -/
def subSize : DynSize → _root_.Program
  | .reg r => ⸨prog| subq %❰Reg.low r .W64❱, %r11 ⸩
  | .imm n => ⸨prog| subq $❰.int64 (.ofNat n)❱, %r11 ⸩

/-- The probe loop of `dynAlloc` with the remaining distance in `%r11`: while it is at least a
page, move `%rsp` down a page and probe it; then move `%rsp` down by the rest (at `last`). `ovf`
(a `ud2`, followed by a jump back to it so that nothing after it is reached by fall-through) is
the overflow trap the computation before it branches to. -/
def dynLoop (loop ovf last done : Kraken.Label) : _root_.Program := ⸨prog|
  ❰loop❱:
    cmpq $❰.int64 (.ofNat probeInterval)❱, %r11
    jb ❰last❱
    subq $❰.int64 (.ofNat probeInterval)❱, %rsp
    orq $0, (%rsp)
    subq $❰.int64 (.ofNat probeInterval)❱, %r11
    jmp ❰RelRegOrMem.rel (.sub (.label loop) .after_current_instruction)❱
  ❰ovf❱:
    ud2
    jmp ❰RelRegOrMem.rel (.sub (.label ovf) .after_current_instruction)❱
  ❰last❱:
    subq %r11, %rsp
  ❰done❱:
⸩

/-- The computation of the distance: `%r11 := %rsp - size` (trap on a borrow), rounded down
to `2 ^ k`, minus the outgoing area `O` (trap on a borrow), then `%r11 := %rsp - %r11`, the
distance to the new `%rsp`. A zero distance skips the rest (nothing moves, nothing is probed);
otherwise the byte just below `%rsp` is read (`cmpb $0, -1(%rsp)`, which faults on a guard
page as a store does) before the probe loop. -/
def dynHead (size : DynSize) (k O : Nat) (ovf done : Kraken.Label) : _root_.Program :=
  ⸨prog|
    movq %rsp, %r11
  ⸩ ++ subSize size ++ ⸨prog|
    jb ❰ovf❱
    andq $❰.int64 (-(.ofNat (2 ^ k)))❱, %r11
    subq $❰.int64 (.ofNat O)❱, %r11
    jb ❰ovf❱
    negq %r11
    addq %rsp, %r11
    je ❰done❱
    cmpb $0, -1(%rsp)
  ⸩

/-- The whole allocation sequence, without the result (`dynAllocProg ++ leaq O(%rsp), %dst`). -/
def dynAllocProg (size : DynSize) (k O : Nat) (lbl : String) : _root_.Program :=
  dynHead size k O (lbl ++ "_overflow") (lbl ++ "_done") ++
    dynLoop (lbl ++ "_probe") (lbl ++ "_overflow") (lbl ++ "_last") (lbl ++ "_done")

/-- `leaq O(%rsp), %dst`: the block's address. -/
def dynResult (O : Nat) (dst : Reg64) : _root_.Program :=
  ⸨prog| leaq ❰.int64 (.ofNat O)❱(%rsp), %❰Reg.low dst .W64❱ ⸩

/-- `Frame.dynAlloc`: allocate `size` bytes (a register, unchanged, or a constant) aligned to
`2 ^ max 4 log2Align`, and leave the block's address in `%dst`.

The block is `(%rsp - size)` rounded down to the alignment, and the new `%rsp` is the block
minus the outgoing-argument area `O` (a multiple of 16). So the block is below every slot, the
outgoing arguments of later calls are at `%rsp` below it, and `%rsp` stays 16-byte aligned.

The target is computed in `%r11` and checked before `%rsp` moves: if `%rsp - size` or the
subtraction of `O` would wrap below address 0 (an oversized request), the code traps (`ud2`)
with `%rsp` unchanged. Otherwise the distance `%rsp - target` is an unsigned count, so it cannot
be mistaken for a move up.

Stack-clash protection: unless the distance is zero, the byte just below the current `%rsp` is
read first, then `%rsp` moves down a page at a time, each page probed, then by the rest (less
than a page). So no word is ever more than a page below a touched one, and the memory the probes
touch is all below the old `%rsp` and above the new one: `orq $0` rewrites each probed word with
its own value. A zero-distance allocation touches nothing.

Clobbers: `%rsp`, `%r11`, `%dst` and the flags. `%dst` must not be `%rsp` or `%rbp` (the
frame pointer and CFA base); it may be the size register or `%r11` (it is written last). A size
register must not be `%rsp` or `%r11`; a constant size must be below `2 ^ 31`. `lbl` must be a
fresh label prefix (`lbl_probe`, `lbl_overflow`, `lbl_last`, `lbl_done`). -/
def dynAlloc (c : CheckedFrameConfig) (size : DynSize) (dst : Reg64) (lbl : String)
    (log2Align : Nat := 4) : Except String Fragment := do
  let cfg := c.cfg
  unless cfg.dynamic do throw "Frame.dynAlloc: the frame has no dynamic area"
  if dst == .rsp || dst == .rbp then
    throw "Frame.dynAlloc: the destination must not be %rsp or %rbp"
  match size with
  | .reg r =>
    if r == .rsp || r == dynScratch then
      throw "Frame.dynAlloc: the size register must not be %rsp or %r11 (the scratch register)"
  | .imm n =>
    unless n < 2 ^ 31 do throw s!"Frame.dynAlloc: the constant size {n} is not below 2^31"
  if log2Align > maxDynLog2Align then
    throw s!"Frame.dynAlloc: alignment 2^{log2Align} is above 2^{maxDynLog2Align}"
  let k := max 4 log2Align
  let O := outgoingArea cfg
  return {
    prog := dynAllocProg size k O lbl ++ dynResult O dst
    clobbers := { gprs := [.rsp, dynScratch, dst], flags := true } }

/-- `Frame.alloca`: `dynAlloc` without a mark, for `alloca`: the block lives until the function
returns, when `Frame.leave` (which restores `%rsp` from `%rbp` in a dynamic frame) frees it with
everything else the function allocated. The frame must have `FrameConfig.alloca`, which makes
`Frame.mark`/`Frame.release` fail, so no release can free the block early. -/
def alloca (c : CheckedFrameConfig) (size : DynSize) (dst : Reg64) (lbl : String)
    (log2Align : Nat := 4) : Except String Fragment := do
  unless c.cfg.alloca do
    throw "Frame.alloca: the frame does not have FrameConfig.alloca (which rules out releases)"
  dynAlloc c size dst lbl log2Align

/-! ## The stack protector

With `FrameConfig.stackProtector`, the canary slot is at `canaryOffset` from the slot area base
(above every slot, below the saved registers: `FrameConfig.canary_between`). The guard is the
word at `%fs:0x28`, glibc's x86-64 thread control block convention (`stack_guard`). -/

/-- The guard's offset in the thread control block. -/
def guardOffset : Nat := 0x28

/-- The function called on a canary mismatch (it does not return). -/
def stackChkFail : Kraken.Label := "__stack_chk_fail"

/-- The canary's offset from `%rbp` (with a frame pointer, no realignment: `%rbp = CFA - 16`). -/
def FrameConfig.canaryRbpOffset (cfg : FrameConfig) : Int :=
  (cfg.canaryOffset : Int) - cfg.frameBytes + 8

/-- The canary's address in the body: from `%rbp` in a dynamic frame (where `%rsp` moves), else
`canaryOffset(%rsp)`. -/
def FrameConfig.canaryAddr (cfg : FrameConfig) : AddrExpr :=
  if cfg.dynamic then
    { base := some (.reg .rbp), idx := none, disp := .int64 (.ofInt cfg.canaryRbpOffset), seg := none }
  else
    { base := some (.reg .rsp), idx := none, disp := .int64 (.ofNat cfg.canaryOffset), seg := none }

/-- The guard, `%fs:0x28`. -/
def guardAddr : AddrExpr :=
  { base := none, idx := none, disp := .int64 (.ofNat guardOffset), seg := some .fs }

/-- The prologue's canary store (at the end of the prologue, where `%rsp` is the slot area
base): `movq %fs:0x28, %r11; movq %r11, canaryOffset(%rsp); xorl %r11d, %r11d` (the guard is
not left in a register). -/
def canaryStoreProg (off : Nat) : _root_.Program := ⸨prog|
  movq %fs:40, %r11
  movq %r11, ❰.int64 (.ofNat off)❱(%rsp)
  xorl %r11d, %r11d
⸩

/-- The canary check: `movq canary, %r11; xorq %fs:0x28, %r11` (ZF set exactly when they are
equal). -/
def canaryCheckProg (a : AddrExpr) : _root_.Program :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem a))) false),
   .instr (.regular .W64 .W64 (.xor (.reg (.low .r11 .W64)) (.regOrMem (.mem guardAddr))) false)]

/-- `jne fail`. -/
def jneFail (fail : Kraken.Label) : _root_.Program := ⸨prog| jne ❰fail❱ ⸩

namespace FrameConfig
variable (cfg : FrameConfig)

/-- The canary store, if protected. -/
def canaryStore : _root_.Program := if cfg.stackProtector then canaryStoreProg cfg.canaryOffset else []

/-- The canary check and the branch to `fail`, if protected. -/
def canaryCheck (fail : Kraken.Label) : _root_.Program :=
  if cfg.stackProtector then canaryCheckProg cfg.canaryAddr ++ jneFail fail else []

end FrameConfig

/-- How `Frame.function` emits a function besides its frame. -/
structure FnOptions where
  /-- Start the function with `endbr64` (CET indirect branch tracking, `--cet`). -/
  endbr : Bool := false
  /-- The code model, for the call to `__stack_chk_fail` (`CodeModel.call`: a name defined
  elsewhere is called through its GOT slot, `call *__stack_chk_fail@GOTPCREL(%rip)`, in every
  model). -/
  codeModel : CodeModel := .nonPic
  /-- The label of the stack-protector failure call (default `.Lssp_fail.<name>`). Every
  epilogue of a protected function branches there on a mismatch. -/
  failLabel : Option Kraken.Label := none
  deriving Repr, Inhabited

/-- The failure label of function `name`. -/
def FnOptions.fail (o : FnOptions) (name : String) : Kraken.Label :=
  o.failLabel.getD (".Lssp_fail." ++ name)

/-- The canary check of an epilogue (empty when not protected), branching to `fail`. -/
def canaryCheck (c : CheckedFrameConfig) (fail : Kraken.Label) : Fragment where
  prog := c.cfg.canaryCheck fail
  clobbers := if c.cfg.stackProtector then { gprs := [dynScratch], flags := true } else {}

/-- A protected epilogue: the canary check (branching to `fail`), then `Frame.epilogue`. -/
def protectedEpilogue (c : CheckedFrameConfig) (fail : Kraken.Label) (last : Bool := true) :
    Fragment :=
  canaryCheck c fail ++ epilogue c last

/-- The failure path: `fail: call *__stack_chk_fail@GOTPCREL(%rip)` (`CodeModel.call` for a
symbol defined elsewhere). It does not return. -/
def failPath (fail : Kraken.Label) (cm : CodeModel) : Fragment where
  prog := .label fail :: CodeModel.call cm true stackChkFail

/-- `endbr64`. -/
def endbrProg : _root_.Program := ⸨prog| endbr64 ⸩

/-- A part of a function body: code, or an early return (`Frame.function` puts the epilogue
there: `epilogue c (last := false)`, or `protectedEpilogue c (opts.fail name) (last := false)` in
a protected frame). The constructors are AArch64's `AArch64Asm.Frame.FnPart`'s; x86-64 checks
nothing of the code parts. Not the proof-side `BodyPart` (`X86Asm.Frame.Body`). -/
inductive FnPart where
  | code (f : Fragment)
  | earlyReturn

namespace FnPart

/-- A part as a fragment: `early` for an `earlyReturn`. -/
def frag (early : Fragment) : FnPart → Fragment
  | .code f => f
  | .earlyReturn => early

/-- What `expand` accumulates: a fragment's directives, CFI entries, TLS-descriptor call markers
and clobbers in arrays, so that adding a part costs the part's size, not the prefix's
(`Fragment.append` copies its left operand). -/
structure Acc where
  prog : Array (Kraken.Directive _root_.Instr _root_.ConstExpr) := #[]
  cfi : Array (Nat × CfiDirective) := #[]
  tlsdescCalls : Array (Nat × Kraken.Label) := #[]
  gprs : Array Reg64 := #[]
  vecs : Array RegMm := #[]
  flags : Bool := false
  df : Bool := false
  /-- As `Fragment.cfi_le`. -/
  cfi_le : ∀ e ∈ cfi.toList, e.1 ≤ prog.size := by simp
  /-- As `Fragment.tlsdescCalls_lt`. -/
  tlsdescCalls_lt : ∀ m ∈ tlsdescCalls.toList, m.1 < prog.size := by simp

namespace Acc

/-- Pushing the images of a list's elements appends them. -/
theorem toList_foldl_push {α β : Type} (g : α → β) (l : List α) (arr : Array β) :
    (l.foldl (fun c x => c.push (g x)) arr).toList = arr.toList ++ l.map g := by
  induction l generalizing arr with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, ih, Array.toList_push, List.map_cons,
      List.append_assoc, List.singleton_append]

/-- The fragment `f` after the accumulated ones: its CFI entries and markers shifted by the
directives before it. `a` is taken apart first, and the folds capture only the number `n`, so
each array is pushed to while it is the only reference to it (a shared one would be copied whole
on its first push, making `expand` quadratic). -/
def push (a : Acc) (f : Fragment) : Acc :=
  let ⟨prog, cfi, calls, gprs, vecs, flags, df, hc, h⟩ := a
  let n := prog.size
  { prog := f.prog.foldl Array.push prog
    cfi := f.cfi.foldl (fun c x => c.push (x.1 + n, x.2)) cfi
    tlsdescCalls := f.tlsdescCalls.foldl (fun c x => c.push (x.1 + n, x.2)) calls
    gprs := f.clobbers.gprs.foldl Array.push gprs
    vecs := f.clobbers.vecs.foldl Array.push vecs
    flags := flags || f.clobbers.flags
    df := df || f.clobbers.df
    cfi_le e he := by
      rw [toList_foldl_push, List.mem_append, List.mem_map] at he
      have hs : (f.prog.foldl Array.push prog).size = prog.size + f.prog.length := by
        rw [← Array.length_toList]; simp
      rw [hs]
      rcases he with he | ⟨⟨k, c⟩, hk, rfl⟩
      · exact Nat.le_add_right_of_le (hc e he)
      · have := f.cfi_le _ hk
        simp only at this ⊢
        omega
    tlsdescCalls_lt m hm := by
      rw [toList_foldl_push, List.mem_append, List.mem_map] at hm
      have hs : (f.prog.foldl Array.push prog).size = prog.size + f.prog.length := by
        rw [← Array.length_toList]; simp
      rw [hs]
      rcases hm with hm | ⟨⟨k, l⟩, hk, rfl⟩
      · exact Nat.lt_add_right _ (h m hm)
      · have := f.tlsdescCalls_lt _ hk
        simp only at this ⊢
        omega }

/-- The accumulated fragment. -/
def toFragment (a : Acc) : Fragment where
  prog := a.prog.toList
  cfi := a.cfi.toList
  cfi_le e he := by simpa using a.cfi_le e he
  tlsdescCalls := a.tlsdescCalls.toList
  tlsdescCalls_lt m hm := by simpa using a.tlsdescCalls_lt m hm
  clobbers := ⟨a.gprs.toList, a.vecs.toList, a.flags, a.df⟩

/-- Pushing a list's elements appends them. -/
theorem toList_foldl_push' {β : Type} (l : List β) (arr : Array β) :
    (l.foldl Array.push arr).toList = arr.toList ++ l := by
  simp

/-- `push` is `Fragment.append`. -/
theorem toFragment_push (a : Acc) (f : Fragment) :
    (a.push f).toFragment = a.toFragment ++ f := by
  show _ = Fragment.append _ _
  obtain ⟨prog, cfi, calls, gprs, vecs, flags, df, h⟩ := a
  have hc := toList_foldl_push (fun (x : Nat × CfiDirective) => (x.1 + prog.size, x.2)) f.cfi cfi
  have ht := toList_foldl_push (fun (x : Nat × Kraken.Label) => (x.1 + prog.size, x.2))
    f.tlsdescCalls calls
  refine Fragment.ext ?_ ?_ ?_ ?_ <;>
    simp only [push, toFragment, Fragment.append, toList_foldl_push', hc, ht, Array.length_toList]
  rfl

end Acc

/-- The body `parts` as one fragment, each `earlyReturn` replaced by `early`, in one pass
(`expand_eq`). -/
def expand (early : Fragment) (parts : List FnPart) : Fragment :=
  (parts.foldl (fun (a : Acc) p => a.push (p.frag early)) {}).toFragment

/-- `expand` is the parts' fragments appended in order. -/
theorem expand_eq (early : Fragment) (parts : List FnPart) :
    expand early parts = parts.foldl (fun acc p => acc ++ p.frag early) { prog := [] } := by
  have h : ∀ (a : Acc), (parts.foldl (fun (a : Acc) p => a.push (p.frag early)) a).toFragment =
      parts.foldl (fun acc p => acc ++ p.frag early) a.toFragment := by
    induction parts with
    | nil => intro a; rfl
    | cons p ps ih => intro a; simp only [List.foldl_cons, ih, Acc.toFragment_push]
  exact h {}

end FnPart

/-- A whole function as program items, with options (`FnOptions`): `name:`, `.cfi_startproc`,
`endbr64` (if `endbr`), the prologue (with the canary store if protected), the body (each
`earlyReturn` replaced by `epilogue c (last := false)`, or by `protectedEpilogue c
(opts.fail name) (last := false)` if protected), the final epilogue (with the canary check if
protected) and `ret`, the failure call if protected (with the body's unwind rows, by
`.cfi_remember_state`/`.cfi_restore_state` around the final epilogue), `.cfi_endproc`. -/
def functionWith (cfg : FrameConfig) (name : String) (parts : List FnPart) (opts : FnOptions) :
    Except String (List Item) := do
  let c ← cfg.checked
  let sp := cfg.stackProtector
  let fail := opts.fail name
  let pre : Fragment := if opts.endbr then { prog := endbrProg } else { prog := [] }
  let early : Fragment :=
    if sp then protectedEpilogue c fail (last := false) else epilogue c (last := false)
  let tail : Fragment :=
    if sp then protectedEpilogue c fail (last := false) ++ failPath fail opts.codeModel
    else epilogue c
  return [Item.kraken (A := x86_64) (.label name), .cfi .startproc] ++
    (pre ++ enter c ++ { prog := cfg.canaryStore, clobbers := if sp then
      { gprs := [dynScratch], flags := true } else {} } ++ FnPart.expand early parts ++
      tail).items ++ [.cfi .endproc]

/-- A whole function as program items, with the default options (no `endbr64`, non-PIC failure
call): `name:`, `.cfi_startproc`, the prologue, the body (each `earlyReturn` replaced by an
early epilogue), the final epilogue and `ret`, `.cfi_endproc` (see `functionWith`). -/
def function (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    Except String (List Item) :=
  functionWith cfg name parts {}

end X86Asm.Frame
