/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Frame.Layout
public import X86Asm.Verified
public import X86Asm.Program.CodeModel
public import X86Asm.Program.Hardening
import Kraken.X64.Parser
import Std.Data.HashSet.Lemmas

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

**`Frame.function`** wraps a body, a list of `FnPart`s (code fragments, `earlyReturn`s, where
it puts an early epilogue, and `dispatch`es, code with an indirect jump and its declared
targets), in the prologue and epilogues, after checking it (`FnPart.okWith`, the rules of
AArch64's `AArch64Asm.Frame.FnPart.ok` where x86-64 has the same reason for them), so that the
unwind rows it emits stay right at every instruction of the body and at each epilogue. By what
each instruction writes (`Writes.ofInstr`: destination registers, and `%rsp` for `push`, `pop`,
`leave` and `ret`; a `call` writes none of the registers checked, the callee keeping them; a move
or exchange of a register with itself at 8, 16 or 64 bits writes nothing), a code or dispatch
part:
* writes `%rsp` only in a dynamic frame (`FrameConfig.dynamic`): without a frame pointer `%rsp`
  is the CFA's base, and in every static frame the epilogue's `addq` (or, realigned, the slots
  and the canary) assumes the body left it where the prologue did; a dynamic frame's CFA is
  `%rbp`-based, its slots and canary are addressed from `%rbp`, and its epilogue restores `%rsp`
  from `%rbp`, so `Frame.dynAlloc`, `alloca`, `mark` and `release`, placed in code parts, move
  it there;
* writes no callee-saved register the prologue does not push (`FnPart.keeps`), whose unwind
  rule is the CIE's, the caller's value in the register: with a frame pointer this is `%rbp`,
  the CFA's base;
* has no CFI directive, so the row at each `earlyReturn` and at the final epilogue is the one
  the prologue leaves, which the epilogue's CFI starts from;
* has no `ret` (the body leaves through the generated epilogues), no call in a leaf frame, and
  no named call to a label the body defines, other than the function's own entry (recursion).
  Every call and jump target is classified once (`FnPart.Target.ofOperand`, explicit zero
  addends folded away): exactly a label (`l`, `l@PLT`), a name's GOT slot
  (`*l@GOTPCREL(%rip)`, which reaches `l` as `l@PLT` does), both named; indirect; or an
  unrecognised direct expression (a nonzero addend, say), which is refused in every frame;
* in a protected frame, neither calls nor defines the failure label (`opts.fail name`), which
  the canary checks enter by a jump (a call would push a return address under the body's row);
* unless the frame has nothing to tear down (`FnPart.nothingToTearDown`), jumps by name
  (`jmp`, `jcc`, `jrcxz`) only to a `.L` local label a code or dispatch part of the body
  defines, so control stays in the body, under its row (a non-`.L` label could be preempted at
  link time), and indirectly only in a dispatch part, whose declared targets are such labels
  (`Jump.tableCheckedPart`). In a frame with nothing to tear down a jump out is a tail call, and
  an indirect jump is allowed anywhere, but a named jump to a `.L` label must be to the entry or
  to one the body defines (another function's `.L` label would skip its prologue).
Not checked: where a dispatch's indirect jumps go (the jump tables' theorems), data in a code
part (the TLS general-dynamic sequence's prefixes are data), stores over the save area or the
return address, and what a callee does; these are the body's semantic obligations, as in
`function_correct`'s body premise. What the check guarantees is `FnPart.ok_frag`,
`FnPart.ok_instr`, `FnPart.ok_dispatch` and `FnPart.ok_cfi`, and every body `Frame.functionWith`
emits passes it (`FnPart.ok_of_functionWith`).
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

/-- The label prefix of `dynAlloc`'s internal labels for a caller's prefix `lbl`: `.L` ++ `lbl`,
so that the labels never reach the symbol table and the body's branches to them are to `.L`
labels (`FnPart.ok`), whatever fresh prefix the caller chose. It is injective
(`localPrefix_injective`), so distinct prefixes keep distinct labels: no scheme that left `.L`
prefixes as they are could be, since it would have to send some other prefix to one of them. -/
def localPrefix (lbl : String) : String := ".L" ++ lbl

theorem localPrefix_injective : Function.Injective localPrefix := fun _ _ h => by
  simpa [localPrefix] using h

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
fresh label prefix: the labels are `P_probe`, `P_overflow`, `P_last` and `P_done` for
`P = localPrefix lbl = .L ++ lbl`. -/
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
    prog := dynAllocProg size k O (localPrefix lbl) ++ dynResult O dst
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
a protected frame), or a dispatch (an indirect jump with its declared targets). The
constructors are the first three of AArch64's `AArch64Asm.Frame.FnPart`; `Frame.function`
checks the code and dispatch parts (`FnPart.okWith`), and a dynamic frame's area is placed in
code parts. Not the proof-side `BodyPart` (`X86Asm.Frame.Body`). -/
inductive FnPart where
  | code (f : Fragment)
  | earlyReturn
  /-- A code part whose indirect jumps reach the labels `targets`, each a `.L` label defined in
  the body (a jump table's dispatch, `Jump.tableCheckedPart`); its other directives are checked
  as a code part's. That its jumps reach only `targets` is the caller's obligation. -/
  | dispatch (f : Fragment) (targets : List Kraken.Label)

namespace FnPart

/-- A part as a fragment: `early` for an `earlyReturn`. -/
def frag (early : Fragment) : FnPart → Fragment
  | .code f | .dispatch f _ => f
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

/-! ## The body's checks

What `Frame.function` checks of each directive of a body's code parts (`FnPart.ok`), so that the
unwind rows the frame code emits stay right at every instruction of the body and at every
epilogue. The rules mirror AArch64's (`AArch64Asm.Frame.FnPart.ok`). -/

/-- The 64-bit register a register operand is part of (`%ah`–`%dh` are parts of `%rax`–`%rdx`). -/
def Writes.reg {w : Width} : Reg w → Reg64
  | .low r _ => r
  | .ah => .rax
  | .bh => .rbx
  | .ch => .rcx
  | .dh => .rdx

/-- The register a destination operand writes, if it is a register. -/
def Writes.dst {w : Width} : RegOrMem w → List Reg64
  | .reg r => [Writes.reg r]
  | .mem _ => []

/-- A move of a register to itself at 8, 16 or 64 bits (`movq %r, %r`, `movw %sp, %sp`,
`movb %bh, %bh`), which leaves every register and the flags as they are; at 32 bits
(`movl %ebx, %ebx`) it clears the upper half, so it is a write. -/
def Writes.selfMove {w : Width} : RegOrMem w → Operand w → Bool
  | .reg r, .regOrMem (.reg r') => r == r' && w != .W32
  | _, _ => false

/-- An exchange of a register with itself at 8, 16 or 64 bits (`xchgq %rsp, %rsp`,
`xchgw %bx, %bx`, `xchgb %bh, %bh`), which leaves every register and the flags as they are, as
`selfMove`; at 32 bits (`xchgl %ebx, %ebx`) it clears the upper half, so it is a write. -/
def Writes.selfXchg {w : Width} : RegOrMem w → Reg w → Bool
  | .reg r, r' => r == r' && w != .W32
  | _, _ => false

/-- **The general-purpose registers an operation writes**: its destination register, if any, and
the registers it writes implicitly (`%rsp` for `push`, `pop` and `ret`, `%rsp` and `%rbp` for
`leave`, the accumulator and data registers of the multiplications and divisions, the string
operations' pointers and count, `cmpxchg`'s accumulator). A `call` counts as writing nothing:
the callee returns with `%rsp` as before the call and the callee-saved registers kept (System
V), which is its contract, not this function's, and a move or exchange of a register with
itself at 8, 16 or 64 bits (`selfMove`, `selfXchg`) writes nothing. Memory and the flags are
not counted. Every operation is listed, so that a new Kraken operation must be classified here. -/
def Writes.ofOp {w : Width} : Operation w → List Reg64
  | .mov d s => if Writes.selfMove d s then [] else Writes.dst d
  | .movsx d _ | .movzx d _ | .setcc _ d => Writes.dst d
  | .push _ => [.rsp]
  | .pop d => .rsp :: Writes.dst d
  | .leave => [.rsp, .rbp]
  | .cmovcc _ r _ => [Writes.reg r]
  | .cbw => [.rax]
  | .cwd => [.rax, .rdx]
  | .movs _ => [.rsi, .rdi, .rcx]
  | .stos _ => [.rdi, .rcx]
  | .lea r _ | .adcx r _ | .adox r _ => [Writes.reg r]
  | .add d _ | .adc d _ | .sub d _ | .sbb d _ | .and d _ | .or d _ | .xor d _ => Writes.dst d
  | .inc d | .dec d | .neg d | .not d => Writes.dst d
  | .cmp _ _ | .test _ _ | .bt _ _ => []
  | .mul _ | .imul1 _ | .div _ | .idiv _ => [.rax, .rdx]
  | .mulx hi lo _ => [Writes.reg hi, Writes.reg lo]
  | .imul (some d) _ _ => Writes.dst d
  | .imul none s _ => Writes.dst s
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _ => Writes.dst d
  | .shld d _ _ | .shrd d _ _ => Writes.dst d
  | .bswap r | .tzcnt r _ | .lzcnt r _ | .bsf r _ | .bsr r _ | .popcnt r _ => [Writes.reg r]
  | .bts d _ | .btr d _ | .btc d _ => Writes.dst d
  | .xchg d s => if Writes.selfXchg d s then [] else Writes.dst d ++ [Writes.reg s]
  | .xadd d s => Writes.dst d ++ [Writes.reg s]
  | .cmpxchg d _ => Writes.dst d ++ [.rax]
  | .cmpxchg16b _ => [.rax, .rdx]
  | .rorx r _ _ | .shlx r _ _ | .shrx r _ _ | .sarx r _ _ => [Writes.reg r]
  | .cld | .std => []
  | .jcc _ _ | .jrcxz _ | .jmp _ _ | .call _ _ => []
  | .ret => [.rsp]
  | .ud2 | .hlt | .endbr64 | .nop _ | .nopalign _ _ | .prefetch _ _ | .mfence => []

/-- The general-purpose registers an instruction writes (`Writes.ofOp`; a vector operation's,
`Hardening.writes`: only its general-purpose destination, if any). -/
def Writes.ofInstr : _root_.Instr → List Reg64
  | .regular _ _ op _ => Writes.ofOp op
  | i@(.avx ..) => Hardening.writes i

namespace FnPart

/-- The fragment of a part the check reads, and whether it is a `dispatch` (whose indirect jumps
are allowed); `none` for an `earlyReturn`. -/
def body? : FnPart → Option (Fragment × Bool)
  | .code f => some (f, false)
  | .dispatch f _ => some (f, true)
  | .earlyReturn => none

/-- The labels a code or dispatch part defines, which the body's branches may target. -/
def labels : FnPart → List Kraken.Label
  | .code f | .dispatch f _ => f.prog.filterMap fun | .label l => some l | _ => none
  | .earlyReturn => []

/-- The labels a body's code and dispatch parts define. -/
def bodyLabels (parts : List FnPart) : List Kraken.Label := parts.flatMap labels

/-- The callee-saved registers, with their names, that a body in a frame `cfg` must leave as they
are: those the prologue does not push (`FrameConfig.pushes`), whose unwind rule is the CIE's
(the caller's value is still in the register). With a frame pointer this is `%rbp` (never in
`pushes`), which holds the CFA's base. -/
def keeps (cfg : FrameConfig) : List (Reg64 × String) :=
  (CalleeSaved.all.filter fun r => !cfg.pushes.contains r).map fun r => (r.reg64, r.name)

/-- The frame has nothing to tear down: no epilogue code (no frame pointer, push or allocation)
and no canary. `%rsp` is then the entry's throughout, so a jump out of the body is a tail call. -/
def nothingToTearDown (cfg : FrameConfig) : Bool :=
  cfg.leaveProg.isEmpty && !cfg.stackProtector

/-- What the checks of a body read: the configuration's `leaf`, whether the body may move `%rsp`
(`moveRsp`: in a dynamic frame, `cfg.dynamic`), whether it may jump anywhere (`tail`:
`nothingToTearDown`), the registers it must keep (`keeps`), the function's entry symbol, the
stack protector's failure label if the frame is protected (`fail`), and the labels the body
defines (`defs`, its branch targets). -/
structure Ctx where
  leaf : Bool
  moveRsp : Bool
  tail : Bool
  keep : List (Reg64 × String)
  entry : Kraken.Label
  fail : Option Kraken.Label
  defs : Std.HashSet Kraken.Label

/-- The context of a body `parts` of the function `entry` in a frame `cfg`, emitted with the
options `opts` (whose failure label is `opts.fail entry`). -/
def Ctx.of (cfg : FrameConfig) (entry : Kraken.Label) (opts : FnOptions) (parts : List FnPart) :
    Ctx :=
  { leaf := cfg.leaf, moveRsp := cfg.dynamic, tail := nothingToTearDown cfg, keep := keeps cfg,
    entry, fail := if cfg.stackProtector then some (opts.fail entry) else none,
    defs := Std.HashSet.ofList (bodyLabels parts) }

/-- An expression with its explicit zero addends folded away (`e + 0`, `0 + e`, `e - 0` are `e`),
the same value: GNU `as` assembles `l+0` to the relocation of `l`. -/
def stripZero : ConstExpr → ConstExpr
  | .add e z =>
    if z == .int64 0 then stripZero e else if e == .int64 0 then stripZero z else .add e z
  | .sub e z => if z == .int64 0 then stripZero e else .sub e z
  | e => e

/-- Where a branch or call goes, as the body's checks classify its operand (`Target.ofOperand`):
exactly a label (`label`: `l` or `l@PLT`, up to zero addends), a name's GOT slot (`got`:
`*l@GOTPCREL(%rip)` at the 64-bit address size, which reaches `l`'s binding as `l@PLT` does), an
indirect target (`indirect`: a register or any other memory operand, where it goes is the
caller's contract or, for a jump, a dispatch part's), or a direct target that is none of these
(`unknown`: a nonzero addend, a difference, a number), which no rule accepts. -/
inductive Target where
  | label (l : Kraken.Label)
  | got (l : Kraken.Label)
  | indirect
  | unknown
  deriving DecidableEq, Repr

/-- The label a target names, if it names one (`label` or `got`). -/
def Target.name? : Target → Option Kraken.Label
  | .label l | .got l => some l
  | _ => none

/-- The target of a direct operand `e` (`.rel e`, Kraken's `e`, the displacement `e - .`). -/
def Target.ofRel (e : ConstExpr) : Target :=
  match stripZero e with
  | .sub x .after_current_instruction =>
    match stripZero x with
    | .label l | .sym .plt l => .label l
    | _ => .unknown
  | _ => .unknown

/-- The target of a memory operand at address size `as`: a name's GOT slot
(`*l@GOTPCREL(%rip)`, up to zero addends) at the 64-bit address size, else indirect (at a 32-bit
address size the slot's address is truncated, as for `Hardening.gotCallTarget`). -/
def Target.ofMem (as : Width) (a : AddrExpr) : Target :=
  match a with
  | { base := some .rip, idx := none, seg := none, disp } =>
    match stripZero disp with
    | .sub x .after_current_instruction =>
      match stripZero x with
      | .sym .got l => if as == .W64 then .got l else .indirect
      | _ => .indirect
    | _ => .indirect
  | _ => .indirect

/-- The target of a `jmp` or `call` operand at address size `as`. -/
def Target.ofOperand (as : Width) : RelRegOrMem → Target
  | .rel e => ofRel e
  | .mem a => ofMem as a
  | .reg _ => .indirect

/-- The target of a jump (`jcc`, `jrcxz`, `jmp`), if the instruction is one. -/
def jumpTarget? : _root_.Instr → Option Target
  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => some (.label l)
  | .regular as _ (.jmp t _) _ => some (.ofOperand as t)
  | _ => none

/-- The target of a call, if the instruction is one. -/
def callTarget? : _root_.Instr → Option Target
  | .regular as _ (.call t _) _ => some (.ofOperand as t)
  | _ => none

/-- The instruction is a call (direct or indirect). -/
def isCall (i : _root_.Instr) : Bool := (callTarget? i).isSome

/-- The instruction is a `ret`. -/
def isRet : _root_.Instr → Bool
  | .regular _ _ .ret _ => true
  | _ => false

/-- A problem `what` with the instruction `i`, which is printed only here, when a rule fails. -/
def err (what : String) (i : _root_.Instr) : Option String :=
  some s!"{what}: {x86_64.printInstr i}"

/-- Why a branch to `l` (or a dispatch target `l`) breaks the body's obligations: it must be a
`.L` local label the body defines, so control stays in the body, under the body's unwind row. -/
def labelProblem (cx : Ctx) (l : Kraken.Label) : Option String :=
  if !Names.isLocalLabel l then some s!"{l} is not a .L local label"
  else if !cx.defs.contains l then some s!"the body does not define {l}"
  else none

/-- A `ret`: the body leaves through the generated epilogues. -/
def retRule (i : _root_.Instr) : Option String :=
  if isRet i then err "a return in the body" i else none

/-- A call in a leaf. -/
def leafRule (cx : Ctx) (i : _root_.Instr) : Option String :=
  if cx.leaf && isCall i then err "a call in a leaf function" i else none

/-- A write to `%rsp` where the body may not move it. -/
def rspRule (cx : Ctx) (w : List Reg64) (i : _root_.Instr) : Option String :=
  if !cx.moveRsp && w.contains .rsp then
    err "a write to %rsp in the body of a frame without a dynamic area" i
  else none

/-- A write to a register the body must keep. -/
def keepRule (cx : Ctx) (w : List Reg64) (i : _root_.Instr) : Option String :=
  match cx.keep.find? (w.contains ·.1) with
  | some (_, n) => err s!"a write to %{n}, which the body must keep" i
  | none => none

/-- Why a call to `t` breaks the body's obligations: a named call (`label`, `got`) must not be
to the stack protector's failure path (entered by a jump from a canary check, not by a call),
nor to a label the body defines but the function's entry (a recursive call); a direct call must
be named (not `unknown`). Where an indirect call goes is the caller's contract. -/
def callProblem (cx : Ctx) : Target → Option String
  | .indirect => none
  | .unknown => some "a call whose target is not exactly a label"
  | .label l | .got l =>
    if cx.fail == some l then some s!"a call to {l}, the stack protector's failure path"
    else if l != cx.entry && cx.defs.contains l then
      some s!"a call to {l}, a label of the function's body"
    else none

/-- A call's problem (`callProblem`). -/
def callRule (cx : Ctx) (i : _root_.Instr) : Option String :=
  match callTarget? i with
  | none => none
  | some t => (callProblem cx t).bind (err · i)

/-- Why a jump (in a dispatch part, with `disp`) to `t` breaks the body's obligations. A direct
one must be named (not `unknown`, in every frame). Unless the frame has nothing to tear down, a
named one must be to a `.L` label the body defines, and an indirect one must be in a `dispatch`
part, whose declared targets are checked instead. In a frame with nothing to tear down
(`Ctx.tail`) a jump out is a tail call, allowed but to a `.L` label that is neither the body's
nor the entry (another function's body label, which would skip its prologue): an outgoing tail
jump must reach an ABI-compatible entry, the caller's obligation. -/
def jumpProblem (cx : Ctx) (disp : Bool) : Target → Option String
  | .unknown => some "a jump whose target is not exactly a label"
  | .indirect =>
    if cx.tail || disp then none
    else some "an indirect jump outside a dispatch part (FnPart.dispatch)"
  | .label l | .got l =>
    if cx.tail then
      if Names.isLocalLabel l && l != cx.entry && !cx.defs.contains l then
        some s!"a tail jump to {l}, a .L label the body does not define"
      else none
    else (labelProblem cx l).map (s!"a branch out of the body ({·})")

/-- A jump's problem (`jumpProblem`). -/
def jumpRule (cx : Ctx) (disp : Bool) (i : _root_.Instr) : Option String :=
  match jumpTarget? i with
  | none => none
  | some t => (jumpProblem cx disp t).bind (err · i)

/-- Why an instruction of a code part (a dispatch part, with `disp`) breaks the body's
obligations; `none` if it does not. Each rule is tried in turn, and the instruction is printed
only in the message of one that fails. -/
def instrProblem (cx : Ctx) (disp : Bool) (i : _root_.Instr) : Option String :=
  let w := Writes.ofInstr i
  (retRule i).or <| (leafRule cx i).or <| (rspRule cx w i).or <| (keepRule cx w i).or <|
    (callRule cx i).or (jumpRule cx disp i)

/-- Why a directive of a code part (a dispatch part, with `disp`) breaks the body's
obligations; `none` if it does not (see `ok`). A body may not define the failure label. -/
def directiveProblem (cx : Ctx) (disp : Bool) : _root_.Directive → Option String
  | .instr i => instrProblem cx disp i
  | .label l =>
    if cx.fail == some l then some s!"a definition of {l}, the stack protector's failure label"
    else none
  | _ => none

/-- The first problem of a code or dispatch part's fragment: a CFI directive, or a directive's
(`directiveProblem`). -/
def fragProblem (cx : Ctx) (disp : Bool) (f : Fragment) : Option String :=
  if let (_, d) :: _ := f.cfi then
    some s!"a CFI directive in a code part: {VerifiedAsm.Print.cfi d}"
  else f.prog.findSome? (directiveProblem cx disp)

/-- The first problem of a dispatch's declared targets: there must be one, and each must be a
`.L` label the body defines. -/
def targetsProblem (cx : Ctx) (ts : List Kraken.Label) : Option String :=
  if ts.isEmpty then some "a dispatch part with no targets"
  else ts.findSome? fun l => (labelProblem cx l).map (s!"a dispatch target: " ++ ·)

/-- The first problem of a part, if any. An `earlyReturn` has none. -/
def problem? (cx : Ctx) : FnPart → Option String
  | .code f => fragProblem cx false f
  | .dispatch f ts => (targetsProblem cx ts).or (fragProblem cx true f)
  | .earlyReturn => none

/-- **The body's syntactic obligations** of the function `entry` in the frame `cfg`, emitted with
the options `opts`: no part of `parts` has a problem (`problem?`) in `Ctx.of cfg entry opts
parts`. A code or dispatch part carries no CFI directive, has no `ret`, moves `%rsp` only in a
dynamic frame, writes no callee-saved register the prologue does not push (`keeps`: `%rbp` with
a frame pointer), has no call in a leaf, calls neither the failure path nor a label of the body
but the entry, does not define the failure label, and, unless the frame has nothing to tear
down, jumps directly only to `.L` labels the body defines and indirectly only in a dispatch
part, whose declared targets are such labels. -/
def okWith (cfg : FrameConfig) (entry : Kraken.Label) (opts : FnOptions) (parts : List FnPart) :
    Bool :=
  let cx := Ctx.of cfg entry opts parts
  parts.all fun p => (p.problem? cx).isNone

/-- `okWith` for the default options (`Frame.function`'s), whose failure label is
`.Lssp_fail.<entry>`. -/
def ok (cfg : FrameConfig) (entry : Kraken.Label) (parts : List FnPart) : Bool :=
  okWith cfg entry {} parts

/-- The first problem of a body, as `Frame.functionWith` reports it. -/
def check (cfg : FrameConfig) (entry : Kraken.Label) (opts : FnOptions) (parts : List FnPart) :
    Except String Unit :=
  let cx := Ctx.of cfg entry opts parts
  match parts.findSome? (problem? cx) with
  | some e => .error s!"Frame.function {entry}: {e}"
  | none => .ok ()

/-! ### What the check guarantees -/

/-- `okWith` is every part's having no problem. -/
theorem okWith_iff {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} :
    okWith cfg entry opts parts = true ↔
      ∀ p ∈ parts, p.problem? (Ctx.of cfg entry opts parts) = none := by
  simp [okWith]

/-- `check` passes exactly when `okWith` holds. -/
theorem check_eq_ok_iff {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} :
    check cfg entry opts parts = .ok () ↔ okWith cfg entry opts parts = true := by
  rw [okWith_iff, check]
  dsimp only
  split
  · rename_i e h
    simp only [reduceCtorEq, false_iff, Classical.not_forall]
    obtain ⟨p, hp, hs⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨p, hp, by simp [hs]⟩
  · rename_i h
    simp only [true_iff]
    exact List.findSome?_eq_none_iff.1 h

theorem fragProblem_eq_none {cx : Ctx} {disp : Bool} {f : Fragment}
    (h : fragProblem cx disp f = none) :
    f.cfi = [] ∧ ∀ d ∈ f.prog, directiveProblem cx disp d = none := by
  simp only [fragProblem] at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    refine ⟨?_, List.findSome?_eq_none_iff.1 h⟩
    cases e : f.cfi with
    | nil => rfl
    | cons x xs => exact absurd e (hc x.1 x.2 xs)

/-- A code or dispatch part of a body `okWith` accepts has no CFI, and none of its directives
has a problem. -/
theorem ok_frag {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} (h : okWith cfg entry opts parts = true) {p : FnPart} (hp : p ∈ parts)
    {f : Fragment} {disp : Bool} (hf : p.body? = some (f, disp)) :
    f.cfi = [] ∧ ∀ d ∈ f.prog, directiveProblem (Ctx.of cfg entry opts parts) disp d = none := by
  have hn := okWith_iff.1 h _ hp
  cases p with
  | code g =>
    simp only [body?, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact fragProblem_eq_none hn
  | dispatch g ts =>
    simp only [body?, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact fragProblem_eq_none (Option.or_eq_none_iff.1 hn).2
  | earlyReturn => simp [body?] at hf

/-- `ok_frag` for a code part. -/
theorem ok_code {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} (h : okWith cfg entry opts parts = true) {f : Fragment}
    (hf : FnPart.code f ∈ parts) :
    f.cfi = [] ∧ ∀ d ∈ f.prog, directiveProblem (Ctx.of cfg entry opts parts) false d = none :=
  ok_frag h hf rfl

theorem labelProblem_eq_none {cx : Ctx} {l : Kraken.Label} (h : labelProblem cx l = none) :
    Names.isLocalLabel l = true ∧ cx.defs.contains l = true := by
  simp only [labelProblem] at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **A dispatch part's targets**: in a body `okWith` accepts, a dispatch part declares at least
one target, each a `.L` label a code or dispatch part of the body defines. That its indirect
jumps reach only those targets is the caller's obligation (`Jump.tableCheckedPart`'s, by
`Jump.checked_runs`). -/
theorem ok_dispatch {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} (h : okWith cfg entry opts parts = true) {f : Fragment}
    {ts : List Kraken.Label} (hf : FnPart.dispatch f ts ∈ parts) :
    ts ≠ [] ∧ ∀ l ∈ ts, Names.isLocalLabel l = true ∧ l ∈ bodyLabels parts := by
  have hn := (Option.or_eq_none_iff.1 (okWith_iff.1 h _ hf)).1
  simp only [targetsProblem] at hn
  split at hn
  · exact absurd hn (by simp)
  rename_i hne
  refine ⟨by simpa using hne, fun l hl => ?_⟩
  have := List.findSome?_eq_none_iff.1 hn l hl
  obtain ⟨h1, h2⟩ := labelProblem_eq_none (by simpa using this)
  exact ⟨h1, by simpa [Ctx.of, Std.HashSet.contains_ofList] using h2⟩

theorem callProblem_eq_none {cx : Ctx} {t : Target} (h : callProblem cx t = none) :
    t ≠ .unknown ∧ ∀ l, t.name? = some l →
      cx.fail ≠ some l ∧ (cx.defs.contains l = true → l = cx.entry) := by
  cases t with
  | indirect => simp [Target.name?]
  | unknown => simp [callProblem] at h
  | label l | got l =>
    simp only [callProblem] at h
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    rename_i h1 h2
    refine ⟨by simp, fun l' hl => ?_⟩
    simp only [Target.name?, Option.some.injEq] at hl
    subst hl
    refine ⟨by simpa using h1, fun hd => ?_⟩
    simp only [hd, Bool.and_true] at h2
    simpa using h2

theorem jumpProblem_eq_none {cx : Ctx} {disp : Bool} {t : Target}
    (h : jumpProblem cx disp t = none) :
    t ≠ .unknown ∧ (cx.tail = false → t = .indirect → disp = true) ∧
      ∀ l, t.name? = some l →
        (cx.tail = false → Names.isLocalLabel l = true ∧ cx.defs.contains l = true) ∧
        (Names.isLocalLabel l = true → l = cx.entry ∨ cx.defs.contains l = true) := by
  cases t with
  | unknown => simp [jumpProblem] at h
  | indirect =>
    refine ⟨by simp, fun ht _ => ?_, by simp [Target.name?]⟩
    simp only [jumpProblem, ht, Bool.false_or] at h
    split at h
    · rename_i hd; simpa using hd
    · exact absurd h (by simp)
  | label l | got l =>
    refine ⟨by simp, by simp, fun l' hl => ?_⟩
    simp only [Target.name?, Option.some.injEq] at hl
    subst hl
    cases htl : cx.tail with
    | true =>
      simp only [jumpProblem, htl, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hc
      refine ⟨by simp, fun hl => ?_⟩
      simp only [hl, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true, not_and, Bool.not_eq_false] at hc
      by_cases he : l = cx.entry
      · exact .inl he
      · exact .inr (hc he)
    | false =>
      simp only [jumpProblem, htl, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
      have := labelProblem_eq_none h
      exact ⟨fun _ => this, fun _ => .inr this.2⟩

/-- What an instruction `instrProblem` accepts does: it is no `ret`, no call in a leaf, no write
to `%rsp` unless the body may move it, no write to a register the body must keep; a call is
indirect or named (`Target`), and a named one is not to the failure label, and to a label the
body defines only if it is the entry; a jump is indirect or named; unless the frame has nothing
to tear down, a named jump's target is a `.L` label the body defines, and an indirect jump is in
a dispatch part; and in every frame, a named jump to a `.L` label is to the entry or to one the
body defines. -/
theorem instrProblem_eq_none {cx : Ctx} {disp : Bool} {i : _root_.Instr}
    (h : instrProblem cx disp i = none) :
    isRet i = false ∧ (cx.leaf = true → isCall i = false) ∧
      (cx.moveRsp = false → (Writes.ofInstr i).contains .rsp = false) ∧
      (∀ r ∈ cx.keep, (Writes.ofInstr i).contains r.1 = false) ∧
      (∀ t, callTarget? i = some t → t ≠ .unknown ∧ ∀ l, t.name? = some l →
        cx.fail ≠ some l ∧ (cx.defs.contains l = true → l = cx.entry)) ∧
      (∀ t, jumpTarget? i = some t → t ≠ .unknown ∧
        (cx.tail = false → t = .indirect → disp = true) ∧
        ∀ l, t.name? = some l →
          (cx.tail = false → Names.isLocalLabel l = true ∧ cx.defs.contains l = true) ∧
          (Names.isLocalLabel l = true → l = cx.entry ∨ cx.defs.contains l = true)) := by
  simp only [instrProblem, Option.or_eq_none_iff] at h
  obtain ⟨hret, hleaf, hrsp, hkeep, hcall, hjump⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [retRule] at hret; split at hret
    · exact absurd hret (by simp [err])
    · rename_i hc; simpa using hc
  · intro hl; simp only [leafRule, hl, Bool.true_and] at hleaf; split at hleaf
    · exact absurd hleaf (by simp [err])
    · rename_i hc; simpa using hc
  · intro hm; simp only [rspRule, hm, Bool.not_false, Bool.true_and] at hrsp; split at hrsp
    · exact absurd hrsp (by simp [err])
    · rename_i hc; simpa using hc
  · intro r hr
    simp only [keepRule] at hkeep
    split at hkeep
    · exact absurd hkeep (by simp [err])
    · rename_i hn
      simpa using List.find?_eq_none.1 hn r hr
  · intro t ht
    simp only [callRule, ht] at hcall
    refine callProblem_eq_none ?_
    cases e : callProblem cx t with
    | none => rfl
    | some m => rw [e] at hcall; exact absurd hcall (by simp [err])
  · intro t ht
    simp only [jumpRule, ht] at hjump
    refine jumpProblem_eq_none ?_
    cases e : jumpProblem cx disp t with
    | none => rfl
    | some m => rw [e] at hjump; exact absurd hjump (by simp [err])

/-- **The body's guarantees**: every instruction of a code or dispatch part (`disp` for a
dispatch) of a body `okWith` accepts (so of every body `Frame.functionWith` emits,
`ok_of_functionWith`) is no `ret`, no call in a leaf, writes `%rsp` only in a dynamic frame and
no callee-saved register the prologue does not push (`keeps`: `%rbp` with a frame pointer).
Every call and jump target is indirect or named (`Target`: exactly a label or `l@PLT`, or a
name's GOT slot, up to zero addends). A named call is never to the protector's failure label
(`opts.fail entry` in a protected frame), and to a label of the body only if it is the entry.
Unless the frame has nothing to tear down (`nothingToTearDown`), a named jump is to a `.L` label
the body's code and dispatch parts define and an indirect one is in a dispatch part; in every
frame, a named jump to a `.L` label is to the entry or to one the body defines (an outgoing tail
jump, in a frame with nothing to tear down, must reach an ABI-compatible entry: the caller's
obligation). No such part has CFI (`ok_frag`), and a dispatch's targets are labels of the body
(`ok_dispatch`). -/
theorem ok_instr {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} (h : okWith cfg entry opts parts = true) {p : FnPart} (hp : p ∈ parts)
    {f : Fragment} {disp : Bool} (hf : p.body? = some (f, disp))
    {i : _root_.Instr} (hi : .instr i ∈ f.prog) :
    isRet i = false ∧ (cfg.leaf = true → isCall i = false) ∧
      (cfg.dynamic = false → (Writes.ofInstr i).contains .rsp = false) ∧
      (∀ r ∈ keeps cfg, (Writes.ofInstr i).contains r.1 = false) ∧
      (∀ t, callTarget? i = some t → t ≠ .unknown ∧ ∀ l, t.name? = some l →
        (cfg.stackProtector = true → l ≠ opts.fail entry) ∧
        (l ∈ bodyLabels parts → l = entry)) ∧
      (∀ t, jumpTarget? i = some t → t ≠ .unknown ∧
        (nothingToTearDown cfg = false → t = .indirect → disp = true) ∧
        ∀ l, t.name? = some l →
          (nothingToTearDown cfg = false → Names.isLocalLabel l = true ∧ l ∈ bodyLabels parts) ∧
          (Names.isLocalLabel l = true → l = entry ∨ l ∈ bodyLabels parts)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := instrProblem_eq_none ((ok_frag h hp hf).2 _ hi)
  refine ⟨h1, h2, h3, h4, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hu, hn⟩ := h5 t ht
    refine ⟨hu, fun l hl => ?_⟩
    obtain ⟨hfl, hd⟩ := hn l hl
    refine ⟨fun hsp he => hfl (by simp [Ctx.of, hsp, he]), fun hm => hd ?_⟩
    simpa [Ctx.of, Std.HashSet.contains_ofList] using hm
  · obtain ⟨hu, hind, hn⟩ := h6 t ht
    refine ⟨hu, hind, fun l hl => ?_⟩
    obtain ⟨ha, hb⟩ := hn l hl
    refine ⟨fun hk => ?_, fun hloc => ?_⟩
    · obtain ⟨x, y⟩ := ha hk
      exact ⟨x, by simpa [Ctx.of, Std.HashSet.contains_ofList] using y⟩
    · rcases hb hloc with e | e
      · exact .inl e
      · exact .inr (by simpa [Ctx.of, Std.HashSet.contains_ofList] using e)

/-- A body whose parts' fragments have no CFI has none. -/
theorem expand_cfi_nil (early : Fragment) (parts : List FnPart)
    (h : ∀ p ∈ parts, (p.frag early).cfi = []) : (expand early parts).cfi = [] := by
  rw [expand_eq]
  suffices ∀ (acc : Fragment), acc.cfi = [] →
      (parts.foldl (fun acc p => acc ++ p.frag early) acc).cfi = [] from this _ rfl
  induction parts with
  | nil => intro acc ha; exact ha
  | cons p ps ih =>
    intro acc ha
    refine ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _ ?_
    show (Fragment.append _ _).cfi = []
    simp [Fragment.append, ha, h p List.mem_cons_self]

/-- **The body's CFI is the early epilogues'**: in a body `okWith` accepts, no part but an
`earlyReturn` has CFI, so one with no `earlyReturn` has none, and the unwind row through it is
the one the prologue leaves (each `earlyReturn`'s epilogue is bracketed by
`.cfi_remember_state`/`.cfi_restore_state`, `epilogue`). -/
theorem ok_cfi {cfg : FrameConfig} {entry : Kraken.Label} {opts : FnOptions}
    {parts : List FnPart} (h : okWith cfg entry opts parts = true) (early : Fragment)
    (hr : FnPart.earlyReturn ∉ parts) : (expand early parts).cfi = [] :=
  expand_cfi_nil early parts fun p hp => match p, hp with
    | .code _, hp => (ok_frag h hp rfl).1
    | .dispatch _ _, hp => (ok_frag h hp rfl).1
    | .earlyReturn, hp => absurd hp hr

end FnPart

/-- A whole function as program items, with options (`FnOptions`), after checking the
configuration (`FrameConfig.checked`) and the body (`FnPart.check`, `FnPart.ok`): `name:`,
`.cfi_startproc`, `endbr64` (if `endbr`), the prologue (with the canary store if protected), the
body (each `earlyReturn` replaced by `epilogue c (last := false)`, or by `protectedEpilogue c
(opts.fail name) (last := false)` if protected), the final epilogue (with the canary check if
protected) and `ret`, the failure call if protected (with the body's unwind rows, by
`.cfi_remember_state`/`.cfi_restore_state` around the final epilogue), `.cfi_endproc`. -/
def functionWith (cfg : FrameConfig) (name : String) (parts : List FnPart) (opts : FnOptions) :
    Except String (List Item) := do
  let c ← cfg.checked
  FnPart.check cfg name opts parts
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

/-- **A body `Frame.function` emits passes the check**: `functionWith` (so `function`) succeeds
only on a body `FnPart.okWith` accepts for its options, whose guarantees are `FnPart.ok_frag`,
`FnPart.ok_instr`, `FnPart.ok_dispatch` and `FnPart.ok_cfi`. -/
theorem FnPart.ok_of_functionWith {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} {items : List Item} (h : functionWith cfg name parts opts = .ok items) :
    FnPart.okWith cfg name opts parts = true := by
  refine FnPart.check_eq_ok_iff.1 ?_
  unfold functionWith at h
  cases hc : cfg.checked with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    cases hk : FnPart.check cfg name opts parts with
    | error e => simp [hc, hk, bind, Except.bind] at h
    | ok u => rfl

/-- `FnPart.ok_of_function`: `FnPart.ok_of_functionWith` with the default options. -/
theorem FnPart.ok_of_function {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {items : List Item} (h : function cfg name parts = .ok items) :
    FnPart.ok cfg name parts = true :=
  FnPart.ok_of_functionWith h

end X86Asm.Frame
