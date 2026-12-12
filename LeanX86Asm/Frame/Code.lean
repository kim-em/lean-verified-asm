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
            subq $N, %rsp                          (unless N = 0 or in the red zone)
            andq $-A, %rsp                         (over-aligned slots: realign)
    leave:  addq $N, %rsp                          (or leaq -8p(%rbp), %rsp with realignment
                                                    or a dynamic area; p = pushes)
            popq %r  for each r in `pushes`, reversed
            popq %rbp                              (frame pointer)
    ret

Kraken has `leave`, but with saved registers below `%rbp` it does not apply.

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
/-- The allocation, if any. -/
def allocProg : _root_.Program := if cfg.allocates then subRsp cfg.frameSize else []
/-- The realignment, if any. -/
def realignProg : _root_.Program := if cfg.realign then andRsp cfg.maxLog2Align else []

/-- The prologue. -/
def enterProg : _root_.Program :=
  cfg.fpProg ++ (pushesProg cfg.pushes ++ (cfg.allocProg ++ cfg.realignProg))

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
  let allocAt := base + cfg.pushes.length + cfg.allocProg.length
  let allocCfi := if cfg.fp || !cfg.allocates then [] else
    [(allocAt, CfiDirective.defCfaOffset (8 + cfg.frameBytes))]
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

end FrameConfig

/-- The prologue fragment. -/
def enter (cfg : FrameConfig) : Fragment where
  prog := cfg.enterProg
  cfi := cfg.enterCfi
  clobbers := cfg.enterClobbers

/-- The epilogue fragment, without the `ret`. -/
def leave (cfg : FrameConfig) : Fragment where
  prog := cfg.leaveProg
  cfi := cfg.leaveCfi
  clobbers := cfg.leaveClobbers

/-- The epilogue and `ret`. Unless it is the function's last, the unwind state is saved before
it and restored after it, so the code that follows it unwinds as the body does. -/
def epilogue (cfg : FrameConfig) (last : Bool := true) : Fragment :=
  let f := leave cfg ++ { prog := retInstr }
  if last then f
  else { f with cfi := (0, .rememberState) :: f.cfi ++ [(f.prog.length, .restoreState)] }

/-- A whole function as program items: `name:`, `.cfi_startproc`, the prologue, the body, the
final epilogue and `ret`, `.cfi_endproc`. The body may contain further epilogues
(`epilogue cfg (last := false)`). -/
def function (cfg : FrameConfig) (name : String) (body : Fragment) : List (Item x86_64) :=
  [Item.kraken (A := x86_64) (.label name), .cfi .startproc] ++
    (enter cfg ++ body ++ epilogue cfg).items ++ [.cfi .endproc]

/-! ## The dynamic area (unverified, TODO for milestone 8)

These require a frame pointer (`cfg.dynamic`) and no realignment. Static slots must then be
addressed from `%rbp` (`FrameConfig.rbpOffset`), outgoing arguments from `%rsp`. -/

/-- `Frame.mark`: save `%rsp` in slot `i`. -/
def mark (cfg : FrameConfig) (i : Nat) : Fragment where
  prog := ⸨prog| movq %rsp, ❰.int64 (.ofInt (cfg.rbpOffset i))❱(%rbp) ⸩

/-- `Frame.release`: restore `%rsp` from the mark in slot `i`, freeing everything allocated
since. -/
def release (cfg : FrameConfig) (i : Nat) : Fragment where
  prog := ⸨prog| movq ❰.int64 (.ofInt (cfg.rbpOffset i))❱(%rbp), %rsp ⸩
  clobbers := { gprs := [.rsp] }

/-- The bytes at the bottom of the frame for outgoing arguments, rounded to 16. -/
def outgoingArea (cfg : FrameConfig) : Nat :=
  alignUp (((List.range cfg.slots.length).filter fun i =>
    (slotAt cfg.slots i).purpose == .outgoingArgs).foldl
      (fun m i => max m (cfg.offset i + (slotAt cfg.slots i).size)) 0) 16

/-- The page size assumed for stack probing. -/
def probeInterval : Nat := 4096

/-- `Frame.dynAlloc`: allocate `%size` bytes (a register, unchanged), 16-byte aligned, and
leave the address of the block in `%dst` (which must differ from `%size` and `%rsp`). `%rsp`
moves down by at least `%size` plus the outgoing-argument area `O` (rounded to 16), and the
block is at the new `%rsp + O`: above the new outgoing-argument area, so calls made after the
allocation see their arguments at `%rsp` and stay 16-byte aligned, and below the old `%rsp`, so
it overlaps no slot (slots other than outgoing arguments may start within the first 16 bytes
above `%rsp`). Every page between the old and the new `%rsp` is touched,
from the top, for stack-clash protection. `lbl` must be a fresh label prefix. -/
def dynAlloc (cfg : FrameConfig) (size dst : Reg64) (lbl : String) : Fragment where
  prog :=
    let d : Reg .W64 := .low dst .W64
    let loop := lbl ++ "_probe"
    let done := lbl ++ "_done"
    ⸨prog|
      leaq ❰.int64 (.ofNat (outgoingArea cfg))❱(%❰size❱), %❰d❱
    ❰loop❱:
      cmpq $❰.int64 (.ofNat probeInterval)❱, %❰d❱
      jb ❰done❱
      subq $❰.int64 (.ofNat probeInterval)❱, %rsp
      orq $0, (%rsp)
      subq $❰.int64 (.ofNat probeInterval)❱, %❰d❱
      jmp ❰RelRegOrMem.rel (.label loop)❱
    ❰done❱:
      subq %❰d❱, %rsp
      andq $-16, %rsp
      orq $0, (%rsp)
      leaq ❰.int64 (.ofNat (outgoingArea cfg))❱(%rsp), %❰d❱
    ⸩
  clobbers := { gprs := [.rsp, dst], flags := true }

end LeanX86Asm.Frame
