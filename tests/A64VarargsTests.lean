/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Call.Varargs
import AArch64Asm.Interface

/-!
# AArch64 `va_start` (milestone 17, step 17.7)

`#guard`s, run at build time (and so by `lake test`), on `AArch64Asm.Varargs`:
`Start.ofSignature` and `FrameConfig.ofSignature` for the plan's signatures (one named argument;
seven, eight and nine named `long`s; a named 16-aligned composite and an `__int128` on the stack
after eight `long`s; `__int128` after a `long`), the `va_list` that `Frame.vaOps`'s operands give
in `onePush`, `twoStep`, `noRecord` and `realigned` frames (Codex's `onePush` case included), as
offsets from the entry `sp` `E`, `__vr_top = E − alignUp G 16` at NGRN 1, 7 and 8 and
`__vr_offs = 0`, that a frame's `VaStart` has the frame's `Start` (Codex's mismatched-`Start`
case cannot be written) and its cursor is the save area's start, the code on the immediate path at displacement 16352 and through the
address scratch at 16360, for a far slot and for a negative `x29` displacement, and every
refusal. The `va` rows of the GCC probe tables are checked against the same model by
`A64AbiTsvTests`. `vaProgram`, every shape of `va_start`'s code in one program, passes
`AArch64Asm.check` here, and `tests/aarch64/printed.sh` assembles it with GNU `as`.
-/

open VerifiedAsm VerifiedAsm.Call VerifiedAsm.Frame AArch64Asm AArch64Asm.Frame AArch64Asm.Varargs
open Kraken.AArch64

namespace A64VarargsTests

/-- A variadic signature with these named parameters. -/
def sig (ps : List CType) (ret : Option CType := none) : Signature :=
  { ret, params := ps, variadic := true }

def startOf (ps : List CType) : Option Start := (Start.ofSignature (sig ps)).toOption
def longs (n : Nat) : List CType := List.replicate n .long
/-- `struct { _Alignas(16) long a; long b; }` (the probes' `s_m16`). -/
def sM16 : CType := Layout.struct .aapcs64 [.field .long 16, .field .long]

/-! ## `Start.ofSignature` -/

-- One named argument: NGRN 1, a 56-byte save area, `__gr_offs = −56`.
#guard startOf [.int] == some ⟨1, 0⟩
#guard (startOf [.int]).map (fun s => (s.gpSize, s.grOffs)) == some (56, -56)
-- Seven and eight named `long`s take no stack, nine take 8 bytes (`__stack = CFA + 8`).
#guard startOf (longs 7) == some ⟨7, 0⟩ && startOf (longs 8) == some ⟨8, 0⟩
#guard startOf (longs 9) == some ⟨8, 8⟩
#guard (startOf (longs 7)).map (·.grOffs) == some (-8) && (startOf (longs 8)).map (·.grOffs) == some 0
-- A named 16-aligned composite, or an `__int128`, on the stack after eight `long`s: 16 bytes.
#guard startOf (longs 8 ++ [sM16]) == some ⟨8, 16⟩
#guard startOf (longs 8 ++ [.int128]) == some ⟨8, 16⟩
-- The `__int128` after one `long` takes x2–x3 (C.10): NGRN 4.
#guard startOf [.long, .int128] == some ⟨4, 0⟩
#guard (startOf [.long, .int128]).map (·.grOffs) == some (-32)
-- No named parameters: NGRN 0, the whole 64-byte area.
#guard startOf [] == some ⟨0, 0⟩
-- A by-reference composite takes one register; an indirect result's `x8` takes none, and an
-- FP result is not classified (it takes no argument register).
#guard startOf [Layout.struct .aapcs64 [.field (.array .long 3 0)]] == some ⟨1, 0⟩
#guard (Start.ofSignature (sig [.int] (some (Layout.struct .aapcs64 [.field (.array .long 3 0)])))).toOption ==
  some ⟨1, 0⟩
#guard (Start.ofSignature (sig [.int] (some .double))).toOption == some ⟨1, 0⟩
-- Refusals: an FP or HFA named parameter (milestone 18), an x87 one.
#guard !(Start.ofSignature (sig [.int, .double])).toBool
#guard !(Start.ofSignature (sig [Layout.struct .aapcs64 [.field .float, .field .float]])).toBool
#guard !(Start.ofSignature (sig [.longDouble])).toBool

/-! ## `FrameConfig.ofSignature` -/

#guard (FrameConfig.ofSignature (sig [.int])).toOption.map (·.start) == some (some ⟨1, 0⟩)
#guard (FrameConfig.ofSignature { ret := none, params := [.int] }).toOption.map (·.start) == some none
#guard (FrameConfig.ofSignature (sig [.int]) { leaf := true, slots := [{ size := 32 }] }).toOption ==
  some { leaf := true, slots := [{ size := 32 }], start := some ⟨1, 0⟩ }
#guard !(FrameConfig.ofSignature (sig [.double])).toBool
-- A non-variadic function's FP parameters are not the frame's concern.
#guard (FrameConfig.ofSignature { ret := none, params := [.double] }).toBool

/-! ## The `va_list` of a frame -/

def ck (cfg : FrameConfig) : CheckedFrameConfig :=
  match cfg.checked with
  | .ok c => c
  | .error _ => default

/-- The checked frame of `base` for the named parameters `ps`. -/
def frameOf (ps : List CType) (base : FrameConfig) : CheckedFrameConfig :=
  match FrameConfig.ofSignature (sig ps) base with
  | .ok c => ck c
  | .error _ => default

def sc : Scratch := ⟨.X9, .X10⟩

/-- `va_start`'s values for the frame `c` with a `va_list` at `va`, entered with `sp = E`, as
offsets from `E`: `__stack`, `__gr_top`, `__vr_top`, then `__gr_offs` and `__vr_offs`, then the
CFA operand's. -/
def vals (c : CheckedFrameConfig) (va : Addr) (E : Nat := 1 <<< 20) : Option (List Int) := do
  let g := geometry c.cfg
  let fv ← (g.vaOps va sc).toOption
  let o := fv.ops
  let v := fv.vaList
  let regs := g.bodyRegs E
  let st ← v.stack.value regs
  let gt ← v.grTop.value regs
  let vt ← v.vrTop.value regs
  let cfa ← o.cfa.value regs
  return [st - E, gt - E, vt - E, v.grOffs, v.vrOffs, cfa - E]

/-- The 32 bytes of a `va_list` at `va` lie inside slot `i` of `c`, a local slot of alignment
at least 8: `va` is `sp`-relative, and `[va, va + 32)` is within the slot's bytes from the body
`sp` (`bodyBase + slotOff i`, its size on). -/
def vaInSlot (c : CheckedFrameConfig) (i : Nat) (va : Addr) : Bool :=
  match c.cfg.slots[i]? with
  | none => false
  | some sl =>
    let lo : Int := (c.cfg.bodyBase + c.cfg.slotOff i : Nat)
    sl.purpose == .local && sl.align ≥ 8 && va.base == .SP &&
      lo ≤ va.disp && va.disp + 32 ≤ lo + sl.size

/-- The `va_list` in slot `i` (`Geometry.slotAddr`), which must hold it (`vaInSlot`: `none`
otherwise). -/
def valsSlot (c : CheckedFrameConfig) (i : Nat) (E : Nat := 1 <<< 20) : Option (List Int) := do
  let va := (geometry c.cfg).slotAddr i
  guard (vaInSlot c i va)
  vals c va E

/-- A 32-byte `va_list` slot. -/
def vaSlot : SlotSpec := { size := 32 }

-- Codex's `onePush` case: `P = 16`, `A_b = 32`, a frame pointer. The record is at `E − 48`,
-- `x29 = E − 48` and the CFA is `x29 + 48`, which is `__gr_top` (NGRN 8: no save area).
def codexCase : CheckedFrameConfig := frameOf (longs 8) { framePointer := true, slots := [vaSlot] }
#guard codexCase.cfg.shape == .onePush && codexCase.cfg.P == 16 && codexCase.cfg.A_b == 32
#guard (geometry codexCase.cfg).cfaAddr == ⟨.reg .X29, 48⟩
#guard (geometry codexCase.cfg).gpAddr == ⟨.reg .X29, 48⟩
#guard (geometry codexCase.cfg).bodyRegs 4096 (.reg .X29) == some (4096 - 48)
#guard valsSlot codexCase 0 4096 == some [0, 0, 0, 0, 0, 0]
-- The slot is `sp + 16` (above the record), and the stores are direct.
#guard slotAddr codexCase 0 == ⟨.SP, 16⟩

-- `onePush` at NGRN 1: `P = 80` (56 bytes of save area, padding, the record), `N = 112`, the CFA
-- `x29 + 112`.
def onePush1 : CheckedFrameConfig := frameOf [.int] { framePointer := true, slots := [vaSlot] }
#guard onePush1.cfg.shape == .onePush && onePush1.cfg.N == 112
#guard (geometry onePush1.cfg).cfaAddr == ⟨.reg .X29, 112⟩
#guard (geometry onePush1.cfg).gpAddr == ⟨.reg .X29, 56⟩
#guard valsSlot onePush1 0 == some [0, 0, -64, -56, 0, 0]

-- `twoStep`, with a frame pointer (`x29 + P`) and without one (`sp + N`): a non-leaf with an
-- outgoing area, at NGRN 1.
def twoFp : CheckedFrameConfig :=
  frameOf [.int] { framePointer := true, slots := [{ size := 8, purpose := .outgoingArgs }, vaSlot] }
def twoNoFp : CheckedFrameConfig :=
  frameOf [.int] { slots := [{ size := 8, purpose := .outgoingArgs }, vaSlot] }
#guard twoFp.cfg.shape == .twoStep && twoNoFp.cfg.shape == .twoStep
#guard twoFp.cfg.P == 80 && twoFp.cfg.N == 128
#guard (geometry twoFp.cfg).cfaAddr == ⟨.reg .X29, 80⟩
#guard (geometry twoNoFp.cfg).cfaAddr == ⟨.SP, 128⟩
#guard (geometry twoNoFp.cfg).gpAddr == ⟨.SP, 72⟩
#guard valsSlot twoFp 1 == some [0, 0, -64, -56, 0, 0]
#guard valsSlot twoNoFp 1 == some [0, 0, -64, -56, 0, 0]
-- The slot is above the outgoing area's room (`outPad`, the 8-byte area rounded up to 16).
-- Slot 0, the 8-byte outgoing area, cannot hold the `va_list`: `vaInSlot` refuses it, so these
-- checks fail if they use the wrong slot.
#guard twoFp.cfg.outPad == 16 && slotAddr twoFp 1 == ⟨.SP, 16⟩
#guard valsSlot twoFp 0 == none && valsSlot twoNoFp 0 == none
#guard !vaInSlot twoFp 0 (slotAddr twoFp 0) && vaInSlot twoFp 1 (slotAddr twoFp 1)
-- Nor does a destination that runs past the slot's end, or one in another slot.
#guard !vaInSlot twoFp 1 ⟨.SP, 24⟩ && !vaInSlot twoFp 1 (slotAddr twoFp 0)

-- `noRecord`: a leaf without a frame pointer, `sp + N`.
def leaf7 : CheckedFrameConfig := frameOf (longs 7) { leaf := true, slots := [vaSlot] }
#guard leaf7.cfg.shape == .noRecord && (geometry leaf7.cfg).cfaAddr == ⟨.SP, leaf7.cfg.N⟩
#guard valsSlot leaf7 0 == some [0, 0, -16, -8, 0, 0]

-- `realigned`: a 64-aligned slot forces a frame pointer; the CFA is `x29 + P` whatever the gap.
def realigned : CheckedFrameConfig :=
  frameOf [.int] { leaf := true, slots := [{ size := 32, log2Align := 6 }] }
#guard realigned.cfg.shape == .realigned
#guard (geometry realigned.cfg).cfaAddr == ⟨.reg .X29, realigned.cfg.P⟩
#guard [4096, 4096 + 16, 4096 + 32, 4096 + 48].all fun E => valsSlot realigned 0 E == some [0, 0, -64, -56, 0, 0]

-- `__vr_top = E − alignUp G 16`: E − 64 at NGRN 1, E − 16 at NGRN 7, E at NGRN 8 (probe 2's
-- values), and `__vr_offs = 0`, in every shape.
#guard [(codexCase, 0), (onePush1, 0), (twoFp, 1), (twoNoFp, 1), (leaf7, 0), (realigned, 0)].all
    fun (c, i) =>
  match c.cfg.start, valsSlot c i with
  | some s, some [_, _, vr, _, vro, _] =>
    vr == -((VerifiedAsm.Frame.alignUp s.gpSize 16 : Nat) : Int) && vro == 0
  | _, _ => false
#guard (valsSlot (frameOf [.int] { leaf := true, slots := [vaSlot] }) 0).map (·[2]!) == some (-64)
#guard (valsSlot (frameOf (longs 7) { leaf := true, slots := [vaSlot] }) 0).map (·[2]!) == some (-16)
#guard (valsSlot (frameOf (longs 8) { leaf := true, slots := [vaSlot] }) 0).map (·[2]!) == some 0
-- An even NGRN pads nothing: NGRN 2, G = 48, `__vr_top = E − 48`.
#guard (valsSlot (frameOf [.long, .long] { leaf := true, slots := [vaSlot] }) 0).map (·[2]!) == some (-48)

-- `__stack = CFA + stackOffset`: nine named `long`s, and the 16-aligned composite after eight.
#guard valsSlot (frameOf (longs 9) { leaf := true, slots := [vaSlot] }) 0 == some [8, 0, 0, 0, 0, 0]
#guard valsSlot (frameOf (longs 8 ++ [sM16]) { framePointer := true, slots := [vaSlot] }) 0 ==
  some [16, 0, 0, 0, 0, 0]

/-! ## The frame's `Start` -/

-- The frame path takes its `Start` from the frame: `VaStart g` holds `g.start`, and its
-- operands' save area and CFA are `g`'s. Codex's mismatch (a frame that saved `x1`–`x7`, and
-- `va_start` given NGRN 8, so `__gr_offs = 0` with `__gr_top = CFA − 56`) cannot be written:
-- no `VaStart` of such a frame holds `⟨8, 0⟩`.
def onePush1Cfg : FrameConfig := { framePointer := true, slots := [vaSlot], start := some ⟨1, 0⟩ }
#guard onePush1.cfg == onePush1Cfg
theorem onePush1_start (v : VaStart (geometry onePush1Cfg)) : v.start = ⟨1, 0⟩ :=
  v.start_unique rfl
theorem onePush1_no_ngrn8 (v : VaStart (geometry onePush1Cfg)) : v.start ≠ ⟨8, 0⟩ := by
  rw [onePush1_start v]; decide

-- In every frame, the `VaStart`'s `Start` is the frame's, `__gr_offs` is minus the save area's
-- size, and the cursor `__gr_top + __gr_offs` is the save area's start (`VaStart.cursor_eq_save`).
#guard [(codexCase, 0), (onePush1, 0), (twoFp, 1), (twoNoFp, 1), (leaf7, 0),
    (realigned, 0)].all fun (c, i) =>
  let g := geometry c.cfg
  match g.vaOps (g.slotAddr i) sc with
  | .ok v =>
    let regs := g.bodyRegs (1 <<< 20)
    some v.start == c.cfg.start && v.vaList.grOffs == -(g.gpFromE : Int) &&
      (v.vaList.grTop.offset v.vaList.grOffs).value regs == g.gpAddr.value regs &&
      g.gpAddr.value regs == some ((1 <<< 20 : Int) - (8 * (8 - v.start.ngrn) : Nat))
  | .error _ => false
-- The NGRN 1 frame: `__gr_offs = −56`, and the cursor is the save area's start, `x29 + 56`.
#guard match (geometry onePush1.cfg).vaOps (slotAddr onePush1 0) sc with
  | .ok v => v.vaList.grOffs == -56 && v.vaList.grTop.offset v.vaList.grOffs == ⟨.reg .X29, 56⟩
  | .error _ => false

/-! ## The code -/

def text (c : AArch64Asm.Code) : List String := c.map toString

/-- `StartOps.check`'s result, `default` if refused. -/
def ops (va save cfa : Addr) (s : Scratch := sc) : StartOps :=
  match StartOps.check va save cfa s with
  | .ok o => o
  | .error _ => default

-- The immediate path at the largest displacement, 16352: the last store is `[sp, #16380]`.
def at16352 : StartOps := ops ⟨.SP, 16352⟩ ⟨.reg .X29, 40⟩ ⟨.reg .X29, 96⟩
#guard at16352.va.direct && !at16352.usesAddr && at16352.clobbers == { xregs := [.X9] }
#guard text (Varargs.start ⟨1, 8⟩ at16352) ==
  ["add x9, x29, #104", "str x9, [sp, #16352]",
   "add x9, x29, #96", "str x9, [sp, #16360]",
   "add x9, x29, #32", "str x9, [sp, #16368]",
   "movn w9, #55, lsl #0", "str w9, [sp, #16376]",
   "str wzr, [sp, #16380]"]
-- At 16360 the 32-bit stores would need `#16384`: the address goes into `T` first, and the
-- stores are relative to it.
def at16360 : StartOps := ops ⟨.SP, 16360⟩ ⟨.reg .X29, 40⟩ ⟨.reg .X29, 96⟩
#guard !at16360.va.direct && at16360.usesAddr && at16360.clobbers == { xregs := [.X9, .X10] }
#guard text (Varargs.start ⟨1, 8⟩ at16360) ==
  ["add x10, sp, #3, lsl #12", "add x10, x10, #4072",
   "add x9, x29, #104", "str x9, [x10]",
   "add x9, x29, #96", "str x9, [x10, #8]",
   "add x9, x29, #32", "str x9, [x10, #16]",
   "movn w9, #55, lsl #0", "str w9, [x10, #24]",
   "str wzr, [x10, #28]"]
-- A misaligned or negative displacement also goes through `T`.
#guard !(Addr.direct ⟨.SP, 4⟩) && !(Addr.direct ⟨.SP, -8⟩) && Addr.direct ⟨.SP, 0⟩

-- A far slot: a 20000-byte local below the `va_list`, so the slot is past 16352 from `sp`, and
-- the save area and the CFA are `sp`-relative beyond 2^12 (a leaf without a frame pointer).
def far : CheckedFrameConfig :=
  frameOf [.int] { leaf := true, slots := [{ size := 20000 }, vaSlot] }
def farVa : Option (VaStart (geometry far.cfg)) := (vaOps far (slotAddr far 1) sc).toOption
#guard slotAddr far 1 == ⟨.SP, 20000⟩ && (farVa.map (·.ops.usesAddr)) == some true
#guard far.cfg.N == 20096 && (geometry far.cfg).cfaAddr == ⟨.SP, 20096⟩
#guard (farVa.map (text ∘ vaStart)) == some
  ["add x10, sp, #4, lsl #12", "add x10, x10, #3616",
   "add x9, sp, #4, lsl #12", "add x9, x9, #3712", "str x9, [x10]",
   "add x9, sp, #4, lsl #12", "add x9, x9, #3712", "str x9, [x10, #8]",
   "add x9, sp, #4, lsl #12", "add x9, x9, #3648", "str x9, [x10, #16]",
   "movn w9, #55, lsl #0", "str w9, [x10, #24]",
   "str wzr, [x10, #28]"]
#guard valsSlot far 1 |>.isSome

-- A negative `x29` displacement (a `va_list` below the record) uses `T`, by `sub`; with a large
-- CFA displacement, `movz`/`movk` and `add … uxtx`; NGRN 8 gives `movz w9, #0`.
def negFp : StartOps := ops ⟨.reg .X29, -32⟩ ⟨.reg .X29, -70000⟩ ⟨.reg .X29, 0x123456789⟩
#guard negFp.usesAddr
#guard text (Varargs.start ⟨8, 16⟩ negFp) ==
  ["sub x10, x29, #32",
   "movz x9, #26521, lsl #0", "movk x9, #9029, lsl #16", "movk x9, #1, lsl #32",
   "add x9, x29, x9, uxtx #0", "str x9, [x10]",
   "sub x9, x29, #17, lsl #12", "sub x9, x9, #368", "str x9, [x10, #8]",
   "sub x9, x29, #17, lsl #12", "sub x9, x9, #368", "str x9, [x10, #16]",
   "movz w9, #0, lsl #0", "str w9, [x10, #24]",
   "str wzr, [x10, #28]"]
-- A large negative displacement: `movz`/`movk` and `sub … uxtx`.
#guard text (addrInto .X11 ⟨.SP, -0x1000000⟩) ==
  ["movz x11, #0, lsl #0", "movk x11, #256, lsl #16", "sub x11, sp, x11, uxtx #0"]
-- Zero, and a shifted immediate with no low part.
#guard text (addrInto .X11 ⟨.reg .X29, 0⟩) == ["add x11, x29, #0"]
#guard text (addrInto .X11 ⟨.reg .X29, 0x3000⟩) == ["add x11, x29, #3, lsl #12"]

/-! ## Many slots through one geometry -/

-- 100000 locals of 32 bytes (3.2 MB): `geometry` is computed once, and each slot's address
-- and each `va_list`'s operands are read from it (`Geometry.slotAddr` is a table lookup), so
-- resolving all of them is linear. Slot `i` is at `sp + 32 i`; the last one, far from `sp`,
-- uses the address scratch. The body area is over 64 KiB, so the leaf has a frame pointer
-- (step 21.3) and the CFA is `x29 + P`.
def manySlots : CheckedFrameConfig :=
  frameOf [.int] { leaf := true, slots := List.replicate 100000 vaSlot }
#guard manySlots.cfg.slots.length == 100000 && manySlots.cfg.shape == .twoStep
#guard
  let g := geometry manySlots.cfg
  (List.range 100000).all fun i => g.slotAddr i == ⟨.SP, 32 * i⟩
#guard
  let g := geometry manySlots.cfg
  (List.range 100000).all fun i => match g.vaOps (g.slotAddr i) sc with
    | .ok v => v.ops.cfa == ⟨.reg .X29, manySlots.cfg.P⟩ &&
        v.ops.usesAddr == decide (32 * i > 16352)
    | .error _ => false
#guard (geometry manySlots.cfg).slotAddr 99999 == slotAddr manySlots 99999

/-! ## Refusals -/

def refused (va save cfa : Addr) (s : Scratch) : Bool := !(StartOps.check va save cfa s).toBool

def spA : Addr := ⟨.SP, 0⟩
def fpA : Addr := ⟨.reg .X29, 0⟩

#guard (StartOps.check spA fpA fpA sc).toBool
-- The two scratch registers are the same.
#guard refused spA fpA fpA ⟨.X9, .X9⟩
-- A scratch register outside x9–x17: an argument register, x8, x18, a callee-saved register,
-- x29, x30.
#guard [XReg.X0, .X7, .X8, .X18, .X19, .X28, .X29, .X30].all fun r =>
  refused spA fpA fpA ⟨r, .X10⟩ && refused spA fpA fpA ⟨.X9, r⟩
#guard [XReg.X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16, .X17].all fun r =>
  r == .X9 || (StartOps.check spA fpA fpA ⟨.X9, r⟩).toBool
-- A scratch register is the base of the `va_list`, the save area or the CFA.
#guard refused ⟨.reg .X9, 0⟩ fpA fpA sc && refused ⟨.reg .X10, 0⟩ fpA fpA sc
#guard refused spA ⟨.reg .X9, 0⟩ fpA sc && refused spA ⟨.reg .X10, 0⟩ fpA sc
#guard refused spA fpA ⟨.reg .X9, 0⟩ sc && refused spA fpA ⟨.reg .X10, 0⟩ sc
-- Another register base is fine.
#guard (StartOps.check ⟨.reg .X0, 0⟩ ⟨.reg .X1, 0⟩ ⟨.reg .X2, 0⟩ sc).toBool
-- The messages.
#guard (StartOps.check spA fpA fpA ⟨.X9, .X9⟩).toOption.isNone &&
  (match StartOps.check spA fpA fpA ⟨.X9, .X9⟩ with
   | .error e => e == "Varargs.StartOps.check: the two scratch registers are the same" | _ => false)
-- `Frame.vaOps` refuses a frame that is not variadic, and passes on `check`'s refusals.
#guard !(vaOps (ck { leaf := true, slots := [vaSlot] }) (slotAddr (ck { leaf := true, slots := [vaSlot] }) 0) sc).toBool
#guard !(vaOps codexCase ⟨.reg .X9, 0⟩ sc).toBool
#guard !(vaOps codexCase (slotAddr codexCase 0) ⟨.X8, .X9⟩).toBool

/-! ## The program: every shape of `va_start`'s code -/

/-- `va_start` for each case above, one after another, in one function. -/
def vaCode : AArch64Asm.Code :=
  Varargs.start ⟨1, 8⟩ at16352 ++ Varargs.start ⟨1, 8⟩ at16360 ++ (farVa.map vaStart).getD [] ++
  Varargs.start ⟨8, 16⟩ negFp ++
  addrInto .X11 ⟨.SP, -0x1000000⟩ ++ addrInto .X11 ⟨.reg .X29, 0x3000⟩ ++
  (match vaOps codexCase (slotAddr codexCase 0) ⟨.X16, .X17⟩ with
   | .ok v => vaStart v
   | .error _ => []) ++
  [Emit.ins (.RET (.low (.reg .X30) .W64 : RegOrZr .W64))]

def vaProgram : AArch64Asm.Program :=
  { sections := [{ name := .text, items := Emit.items vaCode }], symbols := [] }

#guard vaCode.length == 9 + 11 + 14 + 15 + 3 + 1 + 9 + 1
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  (AArch64Asm.check { codeModel := cm } vaProgram) matches .ok _

end A64VarargsTests
