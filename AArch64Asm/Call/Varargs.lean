/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Call.Properties
public import AArch64Asm.Frame.Code
public import AArch64Asm.Clobbers
public import AArch64Asm.Program.CodeModel

/-!
# Variadic functions on AArch64: `va_start`

AAPCS64, appendix "Variable argument lists". `va_list` is

    struct { void *__stack;     // offset 0: the next stacked unnamed argument
             void *__gr_top;    // offset 8: the end of the general-purpose save area
             void *__vr_top;    // offset 16: the end of the FP/SIMD save area
             int   __gr_offs;   // offset 24: minus the general-purpose save area's live bytes
             int   __vr_offs; } // offset 28: minus the FP/SIMD save area's live bytes
                                // size 32, alignment 8

A variadic function's prologue stores the argument registers that may hold unnamed arguments,
`x_NGRN`–`x7`, in its general-purpose save area of `G = 8 × (8 − NGRN)` bytes, ending at the
CFA (`AArch64Asm.Frame`, `FrameConfig.G`), and `va_start` sets, `E` being the CFA (the entry
`sp`):
* `__stack` to `E + stackOffset`, just past the named stack arguments;
* `__gr_top` to `save + G`, the save area's end, which is `E`;
* `__vr_top` to `__gr_top − alignUp G 16`. Milestone 17 has no FP/SIMD save area and
  `__vr_offs` is 0, so `va_arg` never reads `__vr_top`; this is GCC's value (with
  `-mgeneral-regs-only` as without it), `E − 64` at NGRN 1, `E − 16` at NGRN 7 and `E` at NGRN
  8, a diagnostic of the probes and not an ABI requirement;
* `__gr_offs` to `−G`, with `movn`/`movz`;
* `__vr_offs` to 0, with `str wzr` (no FP/SIMD argument registers are saved until milestone 18,
  as GCC does with `-mgeneral-regs-only`).

`Start.ofSignature` classifies the named parameters once (`AArch64Asm.Call.classify`), and
`FrameConfig.ofSignature` stores the result in the frame description, from which the
prologue's general-purpose save area is sized. `Geometry.vaOps` takes that `Start` from the
frame's `Geometry`, with the save area and the CFA, into a `VaStart g`, whose fields prove all
three are `g`'s (so a `Start` other than the frame's cannot be passed, `VaStart.start_unique`),
and `vaStart` emits it. `StartOps.check va save cfa scratch` makes the raw operands (the shape
of x86-64's `X86Asm.Varargs`, with a pair of scratch registers) for `start`, which takes a
`Start` separately and does not check it against the save area;
`Geometry.slotAddr` is a `va_list` in one of the frame's slots. Both read one geometry, computed
once for every lookup; `Frame.vaOps` and `Frame.slotAddr` are their wrappers for a checked
frame, each computing its geometry.

**The code.** `start s o` (and so `vaStart`) materialises each field's value in the value scratch `S` and stores
it. When the five stores cannot all use `o.va`'s base and displacement as an unsigned
immediate (`Addr.direct`: an 8-aligned displacement in `[0, 16352]`, since the 32-bit fields
need multiples of 4 up to 16380 and the 64-bit ones multiples of 8 up to 32760), the address
scratch `T` is first set to the `va_list`'s address, and the stores are relative to `T`. A
value or address `base + d` is computed by `addrInto` in the classes of `Frame.Adjust`: one
`add`/`sub` immediate below `2^12`, a shifted immediate and a second one below `2^24`, and
otherwise `movz`/`movk` and an extended-register `add`/`sub` (`uxtx`), all modulo `2^64`.
It writes `S`, and `T` when it uses it (`StartOps.clobbers`), and the 32 bytes of the
`va_list`; it does not set the flags.

Proved here, for every signature and every valid frame: `grOffs_eq` and `stackOffset_eq` (the
`Start` is the classification's NGRN and NSAA), `ofSignature_start` (`FrameConfig.ofSignature`
stores it, and the result passes the frame check's NGRN and named-stack conditions),
`gpArea_end_aligned` (the save area ends at the CFA, and `__gr_top` and `__vr_top` are 16-byte
aligned), `vaList_offs` (`__gr_offs = −G`, `__vr_offs = 0`), and, for every frame's
`VaStart` in every shape, `VaStart.cursor_eq_save` (`G` is the `VaStart`'s own `8 × (8 − NGRN)`,
and `__gr_top + __gr_offs` is the save area's start), `grTop_eq_cfa` (`__gr_top` and the CFA operand are both `E`, and `__stack` is
`E + stackOffset`) and `vrTop_eq` (`__vr_top = E − alignUp G 16`). `direct_iff` and
`direct_offsets` give the stores' offsets, all encodable. That `start` writes those values is
proved in milestone 19 (`start_correct` and `frameStart_correct`, in
`AArch64Asm.Frame.Proof.Varargs`); the calls harness tests it against GCC's `va_arg` (step 17.9).
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Call

namespace AArch64Asm.Varargs

/-! ## The initial state, from a signature -/

/-- `va_start`'s state for a variadic function of signature `sig`: the classification of its
named parameters (`AArch64Asm.Call.classify`), NGRN and NSAA after the last one. The result
takes no argument register (an indirect result's `x8` is not counted in NGRN), so it is not
classified. Refused when a named parameter is floating point or an HFA (milestone 18), or an
x87 type. -/
def Start.ofSignature (sig : Signature) : Except String Start :=
  match AArch64Asm.Call.classify { ret := none, params := sig.params } with
  | .ok l => .ok ⟨l.ngrn, l.stackSize⟩
  | .error .fp =>
    .error "Varargs.Start.ofSignature: a floating-point or HFA named parameter (milestone 18)"
  | .error .x87 =>
    .error "Varargs.Start.ofSignature: an x87 long double named parameter, which AAPCS64 lacks"

/-! ## `va_list` and its operands -/

/-- A memory address `base + disp`, `base` being `sp` or a general-purpose register. -/
structure Addr where
  base : XRegOrSp
  disp : Int
  deriving DecidableEq, Repr

instance : Inhabited Addr := ⟨⟨.SP, 0⟩⟩

/-- `a + d`. -/
def Addr.offset (a : Addr) (d : Int) : Addr := ⟨a.base, a.disp + d⟩

/-- The value of `a`, given the values of the registers (`none` for a base with no value). -/
def Addr.value (regs : XRegOrSp → Option Int) (a : Addr) : Option Int :=
  (regs a.base).map (· + a.disp)

/-- The initial `va_list`: the three pointer fields as addresses, and the two offsets. -/
structure VaList where
  stack : Addr
  grTop : Addr
  vrTop : Addr
  grOffs : Int
  vrOffs : Int
  deriving DecidableEq, Repr

namespace VaList

/-- The size and alignment of `va_list`, and its fields' offsets (AAPCS64, "Variable argument
lists"; the probes' `layout va_list` rows). -/
def size : Nat := 32
def align : Nat := 8
def stackField : Nat := 0
def grTopField : Nat := 8
def vrTopField : Nat := 16
def grOffsField : Nat := 24
def vrOffsField : Nat := 28

end VaList

/-- `start`'s two scratch registers: `val`, `S`, which holds each value before it is stored,
and `addr`, `T`, which holds the `va_list`'s address when a field's offset is not encodable
from its base. -/
structure Scratch where
  val : XReg
  addr : XReg
  deriving DecidableEq, Repr

/-- The registers a scratch may be: `x9`–`x17`. Not `x0`–`x7` (arguments), `x8` (an indirect
result's buffer), `x18` (the platform register), the callee-saved `x19`–`x28`, or `x29` and
`x30` (the frame record). -/
def scratchRegs : List XReg := [.X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16, .X17]

/-- Why `va`, `save`, `cfa` and `scratch` are not valid operands of `start`, if they are not:
`S` and `T` must be distinct registers of `scratchRegs`, and neither may be the base of `va`,
`save` or `cfa` (which `start` reads after writing them). -/
def problem (va save cfa : Addr) (sc : Scratch) : Option String :=
  if sc.val = sc.addr then some "Varargs.StartOps.check: the two scratch registers are the same"
  else if !scratchRegs.contains sc.val then
    some "Varargs.StartOps.check: the value scratch is not one of x9-x17"
  else if !scratchRegs.contains sc.addr then
    some "Varargs.StartOps.check: the address scratch is not one of x9-x17"
  else if va.base = .reg sc.val ∨ va.base = .reg sc.addr then
    some "Varargs.StartOps.check: a scratch register is the va_list's base register"
  else if save.base = .reg sc.val ∨ save.base = .reg sc.addr then
    some "Varargs.StartOps.check: a scratch register is the save area's base register"
  else if cfa.base = .reg sc.val ∨ cfa.base = .reg sc.addr then
    some "Varargs.StartOps.check: a scratch register is the CFA's base register"
  else none

/-- The operands of `start`: the `va_list` at `va` (the contract's precondition: 8-byte
aligned, its 32 bytes writable and disjoint from the frame's live data, as a `Geometry.slotAddr`
of a 32-byte, 8-aligned local slot is, by `areas_disjoint`), the general-purpose save area's
start `save`, the CFA `cfa`, and the scratch registers. Build one with `StartOps.check`, or
from a frame with `Geometry.vaOps` (as a `VaStart`). -/
structure StartOps where
  va : Addr
  save : Addr
  cfa : Addr
  scratch : Scratch
  ok : problem va save cfa scratch = none

/-- A `va_list` at `sp`, everything else at `sp` too, with `x9` and `x10`. -/
instance : Inhabited StartOps := ⟨⟨default, default, default, ⟨.X9, .X10⟩, by decide⟩⟩

/-- The checked constructor of `StartOps` (`problem`). -/
def StartOps.check (va save cfa : Addr) (scratch : Scratch) : Except String StartOps :=
  match h : problem va save cfa scratch with
  | none => .ok ⟨va, save, cfa, scratch, h⟩
  | some e => .error e

theorem check_ok {va save cfa : Addr} {sc : Scratch} {o : StartOps}
    (h : StartOps.check va save cfa sc = .ok o) :
    o.va = va ∧ o.save = save ∧ o.cfa = cfa ∧ o.scratch = sc := by
  unfold StartOps.check at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

theorem check_ok' {va save cfa : Addr} {sc : Scratch} {o : StartOps}
    (h : StartOps.check va save cfa sc = .ok o) : o.save = save ∧ o.cfa = cfa :=
  ⟨(check_ok h).2.1, (check_ok h).2.2.1⟩

/-- The five stores can use `a`'s base and displacement as their unsigned immediates: `str x`
at `disp`, `disp + 8` and `disp + 16` (multiples of 8 up to 32760) and `str w` at `disp + 24`
and `disp + 28` (multiples of 4 up to 16380), so `disp` is a multiple of 8 in `[0, 16352]`. -/
def Addr.direct (a : Addr) : Bool := decide (0 ≤ a.disp ∧ a.disp ≤ 16352 ∧ a.disp % 8 = 0)

namespace StartOps

/-- `start` stores through `T` (the `va_list`'s address is not `direct`). -/
def usesAddr (o : StartOps) : Bool := !o.va.direct

/-- The registers `start` writes: `S`, and `T` when it uses it. -/
def clobbers (o : StartOps) : Clobbers :=
  { xregs := o.scratch.val :: (if o.usesAddr then [o.scratch.addr] else []) }

/-- The `va_list` `start` stores for the named parameters `s`: `__stack = cfa + stackOffset`,
`__gr_top = save + G`, `__vr_top = __gr_top − alignUp G 16`, `__gr_offs = −G` and
`__vr_offs = 0`, with `G = s.gpSize`. -/
def vaList (s : Start) (o : StartOps) : VaList where
  stack := o.cfa.offset s.stackOffset
  grTop := o.save.offset s.gpSize
  vrTop := o.save.offset ((s.gpSize : Int) - (VerifiedAsm.Frame.alignUp s.gpSize 16 : Nat))
  grOffs := s.grOffs
  vrOffs := 0

/-- The base and displacement of the stores: `va`'s on the direct path, else `T` and 0. -/
def storeBase (o : StartOps) : XRegOrSp × Int :=
  if o.va.direct then (o.va.base, o.va.disp) else (.reg o.scratch.addr, 0)

end StartOps

/-! ## The code -/

open Emit (ins)

/-- `r` as a 64-bit register-or-`sp` operand. -/
def rs (r : XRegOrSp) : RegOrSp .W64 := .low r .W64

/-- `add`/`sub d, s, #n` (`lsl #12` when `hi`). -/
def addSubImm (sub : Bool) (d s : XRegOrSp) (n : Nat) (hi : Bool := false) :
    Kraken.AArch64.Directive :=
  let i : ExtOrImmReg := .imm { imm := .int64 (.ofNat n), shift := if hi then .S12 else .S0 }
  if sub then ins (.SUB_e (rs d) (rs s) i) else ins (.ADD_e (rs d) (rs s) i)

/-- `r := a.base + a.disp` (modulo `2^64`), in the classes of `Frame.Adjust.of |disp|`: `add r,
base, #0` for 0; one `add`/`sub` immediate; a shifted one, then `add`/`sub r, r, #lo` unless
`lo = 0`; or `movz`/`movk r` and `add`/`sub r, base, r, uxtx`. `r` must not be `a`'s base
when the last class is used (`problem` ensures it). -/
def addrInto (r : XReg) (a : Addr) : Code :=
  let sub := decide (a.disp < 0)
  match Frame.Adjust.of a.disp.natAbs with
  | .none => [addSubImm false (.reg r) a.base 0]
  | .imm n => [addSubImm sub (.reg r) a.base n]
  | .shifted hi lo =>
    addSubImm sub (.reg r) a.base hi true :: (if lo = 0 then [] else [addSubImm sub (.reg r) (.reg r) lo])
  | .reg n =>
    let e : ExtOrImmReg :=
      .ext { reg := ⟨.W64, .low (.reg r) .W64⟩, ext := { type := .UXTX, amount := .E0 } }
    Frame.movInto r n ++ [if sub then ins (.SUB_e (rs (.reg r)) (rs a.base) e)
      else ins (.ADD_e (rs (.reg r)) (rs a.base) e)]

/-- `[b, #off]`. -/
def mem (b : XRegOrSp) (off : Int) : AddrExpr :=
  { base := rs b, off := .imm { imm := .int64 (.ofInt off), index := none } }

/-- `str x_r, [b, #off]`. -/
def strX (r : XReg) (b : XRegOrSp) (off : Int) : Kraken.AArch64.Directive :=
  ins (.STR (.low (.reg r) .W64 : RegOrZr .W64) (mem b off))

/-- `str w_r, [b, #off]` (`wzr` for `none`). -/
def strW (r : Option XReg) (b : XRegOrSp) (off : Int) : Kraken.AArch64.Directive :=
  ins (.STR (.low (match r with | some r => .reg r | none => .XZR) .W32 : RegOrZr .W32) (mem b off))

/-- `w_r := −g` for `0 ≤ g ≤ 2^16`: `movz w_r, #0` for 0, else `movn w_r, #(g − 1)`. -/
def movNegW (r : XReg) (g : Nat) : Kraken.AArch64.Directive :=
  if g = 0 then ins (.MOVZ (.low (.reg r) .W32 : RegOrZr .W32) (.int64 0) .LSL0)
  else ins (.MOVN (.low (.reg r) .W32 : RegOrZr .W32) (.int64 (.ofNat (g - 1))) .LSL0)

/-- **`va_start`**: initialise the `va_list` at `o.va` for a function whose named
parameters are `s`, whose general-purpose save area starts at `o.save` and whose CFA is `o.cfa`.
Writes the 32 bytes at `o.va` and `StartOps.clobbers o`. Each use initialises its `va_list`
independently. Nothing ties `s` to the save area here: that `o.save` holds `x_NGRN`–`x7` is
the caller's to ensure. For a frame, use `Frame.vaStart`, whose `Start` is the frame's own. -/
def start (s : Start) (o : StartOps) : Kraken.AArch64.Program :=
  let S := o.scratch.val
  let v := StartOps.vaList s o
  let (b, d) := o.storeBase
  (if o.va.direct then [] else addrInto o.scratch.addr o.va) ++
  addrInto S v.stack ++ [strX S b (d + VaList.stackField)] ++
  addrInto S v.grTop ++ [strX S b (d + VaList.grTopField)] ++
  addrInto S v.vrTop ++ [strX S b (d + VaList.vrTopField)] ++
  [movNegW S v.grOffs.natAbs, strW (some S) b (d + VaList.grOffsField),
   strW none b (d + VaList.vrOffsField)]

end AArch64Asm.Varargs

/-! ## From a frame -/

namespace AArch64Asm.Frame

open Varargs

/-- The frame description of a function of signature `sig`, from `cfg` (by default `{}`): for a
variadic one, `start` is the named parameters' `Start.ofSignature` (refused as it is), which
sizes the prologue's general-purpose save area; otherwise `none`. `Geometry.vaOps` takes the
same `Start` from the frame. -/
def FrameConfig.ofSignature (sig : Signature) (cfg : FrameConfig := {}) :
    Except String FrameConfig :=
  if sig.variadic then do
    let s ← Start.ofSignature sig
    return { cfg with start := some s }
  else return { cfg with start := none }

namespace Geometry

/-- The CFA as an address in the body: `x29 + fpToCfa` with a frame pointer, else `sp + N`
(without a frame pointer there is no realignment, so `sp` is `E − N`). -/
def cfaAddr (g : Geometry) : Addr :=
  match g.fpToCfa with
  | some f => ⟨.reg .X29, f⟩
  | none => ⟨.SP, g.N⟩

/-- The general-purpose save area's start in the body, `G` below the CFA. -/
def gpAddr (g : Geometry) : Addr := g.cfaAddr.offset (-(g.gpFromE : Int))

/-- The values of `sp` and `x29` in the body of a frame entered with `sp = E` (`none` for every
other register, and for `x29` without a frame pointer). -/
def bodyRegs (g : Geometry) (E : Nat) : XRegOrSp → Option Int
  | .SP => some ((g.bodyFromE E : Nat) : Int)
  | .reg .X29 => g.fpToCfa.map fun (f : Nat) => (E : Int) - (f : Int)
  | .reg _ => none

end Geometry

/-- **`va_start` for a frame of geometry `g`**: the frame's own `Start` (the one its prologue's
save area is sized by) and operands whose save area and CFA are the geometry's. The fields
`start_eq`, `save_eq` and `cfa_eq` tie both to `g`, so the `Start` cannot differ from the
frame's (`VaStart.start_unique`). Build one with `Geometry.vaOps`. -/
structure VaStart (g : Geometry) where
  start : Start
  ops : StartOps
  start_eq : g.start = some start
  save_eq : ops.save = g.gpAddr
  cfa_eq : ops.cfa = g.cfaAddr

/-- The `va_list` a `VaStart` stores. -/
def VaStart.vaList {g : Geometry} (v : VaStart g) : VaList := StartOps.vaList v.start v.ops

/-- **`va_start` in a frame**: `Varargs.start` with the frame's `Start` and operands. -/
def vaStart {g : Geometry} (v : VaStart g) : Code := Varargs.start v.start v.ops

namespace Geometry

/-- **`va_start` for a frame of geometry `g`**, the `va_list` at `va`: the frame's `Start`
(`g.start`), the general-purpose save area and the CFA from the geometry (`gpAddr`, `cfaAddr`,
valid in the body), and `scratch`. Refused for a frame that is not variadic (`start = none`),
and as `StartOps.check` refuses. Computing the geometry once and passing it here and to
`slotAddr` resolves every slot, and the operands, from one offset table. -/
def vaOps (g : Geometry) (va : Addr) (scratch : Scratch) : Except String (VaStart g) :=
  match hs : g.start with
  | none => .error "Frame.vaOps: the frame is not variadic (no FrameConfig.start)"
  | some s =>
    match hc : StartOps.check va g.gpAddr g.cfaAddr scratch with
    | .ok o => .ok ⟨s, o, hs, (check_ok' hc).1, (check_ok' hc).2⟩
    | .error e => .error e

/-- Slot `i` as an address in the body, read from the geometry's tables (constant work per
slot): `sp + bodyBase + slotOff i`, except for a slot of a dynamic frame, whose body moves `sp`,
that is not an outgoing-argument slot (by its purpose, `Geometry.slotOut`): that one is
`x29 − (A_b − slotOff i)`, a dynamic frame's record being right above its body area
(`Geometry.markFromFp`). An outgoing-argument slot, even one of no bytes, stays relative to the
current `sp`, where a call reads its stack arguments. For a `va_list`, the slot must be a local
one of at least 32 bytes and alignment at least 8. -/
def slotAddr (g : Geometry) (i : Nat) : Addr :=
  if g.dynamic && !g.slotOut i then
    ⟨.reg .X29, -((g.A_b - g.slotOff i : Nat) : Int)⟩
  else ⟨.SP, (g.bodyBase + g.slotOff i : Nat)⟩

end Geometry

/-- `Geometry.vaOps` of a checked frame's geometry. To resolve several slots as well, compute
`geometry c.cfg` once and use `Geometry.vaOps` and `Geometry.slotAddr` on it. -/
def vaOps (c : CheckedFrameConfig) (va : Addr) (scratch : Scratch) :
    Except String (VaStart (geometry c.cfg)) :=
  (geometry c.cfg).vaOps va scratch

/-- `Geometry.slotAddr` of a checked frame's geometry, for a single lookup. -/
def slotAddr (c : CheckedFrameConfig) (i : Nat) : Addr := (geometry c.cfg).slotAddr i

end AArch64Asm.Frame

/-! ## Theorems -/

namespace AArch64Asm.Varargs

open Frame

section
variable {sig : Signature} {s : Start}

theorem ofSignature_ok (h : Start.ofSignature sig = .ok s) :
    ∃ l, AArch64Asm.Call.classify { ret := none, params := sig.params } = .ok l ∧
      s = ⟨l.ngrn, l.stackSize⟩ := by
  unfold Start.ofSignature at h
  split at h
  · rename_i l hl
    simp only [Except.ok.injEq] at h
    exact ⟨l, hl, h.symm⟩
  · cases h
  · cases h

/-- **`__gr_offs`** is minus 8 times the general-purpose argument registers the named
parameters leave free: `−8 × (8 − NGRN)`, NGRN being the classification's, at most 8. -/
theorem grOffs_eq (h : Start.ofSignature sig = .ok s) :
    ∃ l, AArch64Asm.Call.classify { ret := none, params := sig.params } = .ok l ∧
      s.ngrn = l.ngrn ∧ s.ngrn ≤ 8 ∧ s.grOffs = -8 * ((8 - l.ngrn : Nat) : Int) ∧
      -64 ≤ s.grOffs ∧ s.grOffs ≤ 0 := by
  obtain ⟨l, hl, rfl⟩ := ofSignature_ok h
  have hn := (AArch64Asm.Call.classify_gpRegs hl).2
  refine ⟨l, hl, rfl, hn, ?_, ?_, ?_⟩ <;> simp only [Start.grOffs, Start.gpSize] <;> omega

/-- **`__stack`'s offset** from the CFA is the named parameters' NSAA, a multiple of 8. -/
theorem stackOffset_eq (h : Start.ofSignature sig = .ok s) :
    ∃ l, AArch64Asm.Call.classify { ret := none, params := sig.params } = .ok l ∧
      s.stackOffset = l.stackSize ∧ s.stackOffset % 8 = 0 := by
  obtain ⟨l, hl, rfl⟩ := ofSignature_ok h
  exact ⟨l, hl, rfl, AArch64Asm.Call.stackSize_mod8 hl⟩

/-- **`FrameConfig.ofSignature` stores the `Start`**: for a variadic signature, the frame's
`start` (and its geometry's) is `Start.ofSignature sig`, and the frame is refused exactly when
that is; for any other, `start` is `none`. Nothing else of `cfg` changes, and the frame passes
`FrameConfig.check`'s NGRN and named-stack conditions. -/
theorem ofSignature_start (cfg : FrameConfig) :
    (sig.variadic = true → ∀ s, Start.ofSignature sig = .ok s →
      FrameConfig.ofSignature sig cfg = .ok { cfg with start := some s }) ∧
    (sig.variadic = true → ∀ e, Start.ofSignature sig = .error e →
      FrameConfig.ofSignature sig cfg = .error e) ∧
    (sig.variadic = false → FrameConfig.ofSignature sig cfg = .ok { cfg with start := none }) ∧
    (∀ c, FrameConfig.ofSignature sig cfg = .ok c →
      c = { cfg with start := c.start } ∧ (geometry c).start = c.start ∧
      c.ngrn ≤ 8 ∧ c.namedStack % 8 = 0) := by
  refine ⟨fun hv s hs => ?_, fun hv e he => ?_, fun hv => ?_, fun c hc => ?_⟩
  · simp [FrameConfig.ofSignature, hv, hs]; rfl
  · simp [FrameConfig.ofSignature, hv, he]; rfl
  · simp [FrameConfig.ofSignature, hv]; rfl
  · unfold FrameConfig.ofSignature at hc
    split at hc
    · cases hs : Start.ofSignature sig with
      | error e => rw [hs] at hc; cases hc
      | ok s =>
        rw [hs] at hc
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc
        subst hc
        obtain ⟨l, hl, hn, hn8, -⟩ := grOffs_eq hs
        obtain ⟨-, -, -, hm⟩ := stackOffset_eq hs
        exact ⟨rfl, rfl, by simpa [FrameConfig.ngrn] using hn8, by simpa [FrameConfig.namedStack] using hm⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hc
      subst hc
      exact ⟨rfl, rfl, by simp [FrameConfig.ngrn], by simp [FrameConfig.namedStack]⟩

end


/-- What `Geometry.vaOps` gives: the `va_list` at `va`, the geometry's save area and CFA, and
the scratch registers; and the frame is variadic. (`Frame.vaOps c` is
`(geometry c.cfg).vaOps`, so this and the theorems below apply to it as well.) -/
theorem vaOps_ok {g : Geometry} {va : Addr} {sc : Scratch} {v : VaStart g}
    (h : g.vaOps va sc = .ok v) :
    g.start = some v.start ∧ v.ops.va = va ∧ v.ops.save = g.gpAddr ∧ v.ops.cfa = g.cfaAddr ∧
      v.ops.scratch = sc := by
  refine ⟨v.start_eq, ?_, v.save_eq, v.cfa_eq, ?_⟩ <;>
  · unfold Geometry.vaOps at h
    split at h
    · cases h
    · split at h
      · rename_i o hc
        simp only [Except.ok.injEq] at h
        subst h
        first | exact (check_ok hc).1 | exact (check_ok hc).2.2.2
      · cases h

/-- **A frame's `VaStart` has the frame's `Start`**: there is one `Start` a `VaStart g` can
hold, `g`'s. A `Start` other than the one the prologue's save area is sized by (say NGRN 8 for
a frame that saved `x1`–`x7`) cannot be passed to `vaStart`. -/
theorem _root_.AArch64Asm.Frame.VaStart.start_unique {g : Geometry} (v : VaStart g) {s : Start} (h : g.start = some s) :
    v.start = s := by
  have := v.start_eq; rw [h] at this; cases this; rfl

theorem vaOps_eq (c : CheckedFrameConfig) (va : Addr) (sc : Scratch) :
    vaOps c va sc = (geometry c.cfg).vaOps va sc := rfl

theorem slotAddr_eq (c : CheckedFrameConfig) (i : Nat) :
    slotAddr c i = if c.cfg.dynamic && (slotAt c.cfg.slots i).purpose != .outgoingArgs then
      ⟨.reg .X29, -((c.cfg.A_b - c.cfg.slotOff i : Nat) : Int)⟩
    else ⟨.SP, (c.cfg.bodyBase + c.cfg.slotOff i : Nat)⟩ := by
  simp [slotAddr, Geometry.slotAddr]

/-- Without a dynamic area, slot `i` is `sp + bodyBase + slotOff i`. -/
theorem slotAddr_static {g : Geometry} (h : g.dynamic = false) (i : Nat) :
    g.slotAddr i = ⟨.SP, (g.bodyBase + g.slotOff i : Nat)⟩ := by
  simp [Geometry.slotAddr, h]

/-- Without a frame pointer the body's `sp` is `E − N`: there is no realignment. -/
theorem bodyFromE_noFp {cfg : FrameConfig} (h : cfg.fpToCfa = none) (E : Nat) :
    cfg.bodyFromE E = E - cfg.N := by
  have hfp : cfg.fp = false := by
    cases hf : cfg.fp
    · rfl
    · simp [FrameConfig.fpToCfa, hf, FrameConfig.recordFromE, cfg.fp_record hf] at h
  have hre : cfg.realign = false := by
    cases hr : cfg.realign
    · rfl
    · rw [cfg.realign_fp hr] at hfp; cases hfp
  exact cfg.bodyFromE_static hre E

/-- The CFA operand is the CFA, `E`, in the body of a frame entered with `sp = E` (`N ≤ E`),
in every shape. -/
theorem cfaAddr_value (cfg : FrameConfig) {E : Nat} (hE : cfg.N ≤ E) :
    (geometry cfg).cfaAddr.value ((geometry cfg).bodyRegs E) = some (E : Int) := by
  unfold Geometry.cfaAddr
  split
  · rename_i f hf
    simp only [Addr.value, Geometry.bodyRegs, hf, Option.map_some]
    congr 1; omega
  · rename_i hf
    rw [geometry_fpToCfa] at hf
    simp only [Addr.value, Geometry.bodyRegs, geometry_bodyFromE, bodyFromE_noFp hf,
      Option.map_some, geometry_N]
    congr 1; omega

theorem value_offset (regs : XRegOrSp → Option Int) (a : Addr) (d : Int) :
    (a.offset d).value regs = (a.value regs).map (· + d) := by
  simp only [Addr.value, Addr.offset, Option.map_map]
  congr 1; funext x; simp only [Function.comp]; omega

section
variable {cfg : FrameConfig} {E : Nat}

/-- **`__gr_top` is the CFA**, for `Geometry.vaOps`'s (and `Frame.vaOps`'s) operands in every
shape: in the body of a frame entered with `sp = E`, the CFA operand and `__gr_top = save + G` both evaluate to `E`
(`x29 + fpToCfa` with a frame pointer, `sp + N` without one); and `__stack` to
`E + stackOffset`. -/
theorem grTop_eq_cfa (v : VaStart (geometry cfg)) (hE : cfg.N ≤ E) :
    let regs := (geometry cfg).bodyRegs E
    v.ops.cfa.value regs = some (E : Int) ∧ v.vaList.grTop.value regs = some (E : Int) ∧
      v.vaList.stack.value regs = some ((E : Int) + v.start.stackOffset) := by
  have hs := v.start_eq
  rw [geometry_start] at hs
  have hv := cfaAddr_value cfg hE
  have hG : (geometry cfg).gpFromE = v.start.gpSize := by
    simp [FrameConfig.G, hs]
  refine ⟨by rw [v.cfa_eq]; exact hv, ?_, ?_⟩
  · simp only [VaStart.vaList, StartOps.vaList, v.save_eq, Geometry.gpAddr, value_offset, hv,
      hG, Option.map_some]
    congr 1; omega
  · simp only [VaStart.vaList, StartOps.vaList, v.cfa_eq, value_offset, hv, Option.map_some]

/-- **`__vr_top = E − alignUp G 16`**, for `Geometry.vaOps`'s (and `Frame.vaOps`'s) operands in
every shape: `E − 64` at NGRN 1, `E − 16` at NGRN 7, `E` at NGRN 8. -/
theorem vrTop_eq (v : VaStart (geometry cfg)) (hE : cfg.N ≤ E) :
    v.vaList.vrTop.value ((geometry cfg).bodyRegs E) =
      some ((E : Int) - (VerifiedAsm.Frame.alignUp v.start.gpSize 16 : Nat)) := by
  have hs := v.start_eq
  rw [geometry_start] at hs
  have hv := cfaAddr_value cfg hE
  have hG : (geometry cfg).gpFromE = v.start.gpSize := by
    simp [FrameConfig.G, hs]
  simp only [VaStart.vaList, StartOps.vaList, v.save_eq, Geometry.gpAddr, value_offset, hv, hG, Option.map_some]
  congr 1; omega

end

/-- **The frame path's cursors are the frame's save area**: for a frame's `VaStart`, the save
area is `G = 8 × (8 − NGRN)` bytes for the `VaStart`'s own NGRN (`gpFromE`), and the first
general-purpose cursor `__gr_top + __gr_offs` is the save area's start `gpAddr`, where the
prologue stored `x_NGRN` (under any register values). -/
theorem _root_.AArch64Asm.Frame.VaStart.cursor_eq_save {cfg : FrameConfig} (v : VaStart (geometry cfg))
    (regs : XRegOrSp → Option Int) :
    (geometry cfg).gpFromE = 8 * (8 - v.start.ngrn) ∧ v.vaList.grOffs = -((geometry cfg).gpFromE : Int) ∧
      (v.vaList.grTop.offset v.vaList.grOffs).value regs = (geometry cfg).gpAddr.value regs := by
  have hs := v.start_eq
  rw [geometry_start] at hs
  have hG : (geometry cfg).gpFromE = v.start.gpSize := by simp [FrameConfig.G, hs]
  refine ⟨hG, by simp only [VaStart.vaList, StartOps.vaList, Start.grOffs, hG], ?_⟩
  simp only [VaStart.vaList, StartOps.vaList, v.save_eq, Start.grOffs, value_offset,
    Option.map_map]
  cases (geometry cfg).gpAddr.value regs <;> simp <;> omega

/-- **The general-purpose save area ends at a 16-byte aligned address**: in a frame entered
with a 16-aligned `sp = E`, the area `[E − G, E)` (`G = gpSize`, a multiple of 8 up to 64) ends
at `E`, so `__gr_top` is 16-aligned, and `__vr_top = E − alignUp G 16` is 16-aligned and at most
8 bytes below the area's start. -/
theorem gpArea_end_aligned (cfg : FrameConfig) (s : Start) (hs : cfg.start = some s) {E : Nat}
    (hE16 : E % 16 = 0) (hN : cfg.N ≤ E) :
    (geometry cfg).gpFromE = s.gpSize ∧ s.gpSize ≤ 64 ∧ s.gpSize % 8 = 0 ∧
      s.gpSize ≤ E ∧ (E - s.gpSize) + s.gpSize = E ∧ E % 16 = 0 ∧
      ((E : Int) - (VerifiedAsm.Frame.alignUp s.gpSize 16 : Nat)) % 16 = 0 ∧
      s.gpSize ≤ VerifiedAsm.Frame.alignUp s.gpSize 16 ∧ VerifiedAsm.Frame.alignUp s.gpSize 16 ≤ s.gpSize + 8 := by
  have hG : (geometry cfg).gpFromE = s.gpSize := by simp [FrameConfig.G, hs]
  have h64 := s.gpSize_le
  have h8 := s.gpSize_mod8
  have hP := cfg.P_ge
  have hGc : cfg.G = s.gpSize := by simp [FrameConfig.G, hs]
  have hNP : cfg.N = cfg.P + cfg.A_b := rfl
  refine ⟨hG, h64, h8, by omega, by omega, hE16, ?_, ?_, ?_⟩ <;> simp only [VerifiedAsm.Frame.alignUp] <;>
    omega

/-- **`__gr_offs = −G` and `__vr_offs = 0`**: the offsets `start` stores (`__gr_offs` by
`movNegW` of its magnitude, at most 64). -/
theorem vaList_offs (s : Start) (o : StartOps) :
    (StartOps.vaList s o).grOffs = -(s.gpSize : Int) ∧
      (StartOps.vaList s o).grOffs.natAbs = s.gpSize ∧ s.gpSize ≤ 64 ∧
      (StartOps.vaList s o).vrOffs = 0 := by
  have := s.gpSize_le
  refine ⟨rfl, ?_, this, rfl⟩
  simp [StartOps.vaList, Start.grOffs]

/-- **The immediate path's offsets are encodable**: with a `direct` `va_list` address, the
64-bit stores' offsets are multiples of 8 in `[0, 32760]` and the 32-bit stores' multiples of 4
in `[0, 16380]` (Arm ARM, STR (immediate), unsigned offset). Through `T` the offsets are the
fields' own, 0 to 28. -/
theorem direct_offsets (o : StartOps) :
    let d := o.storeBase.2
    (∀ f ∈ [VaList.stackField, VaList.grTopField, VaList.vrTopField],
      0 ≤ d + f ∧ d + f ≤ 32760 ∧ (d + f) % 8 = 0) ∧
    (∀ f ∈ [VaList.grOffsField, VaList.vrOffsField],
      0 ≤ d + f ∧ d + f ≤ 16380 ∧ (d + f) % 4 = 0) := by
  simp only [StartOps.storeBase]
  split
  · rename_i h
    simp only [Addr.direct, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      VaList.stackField, VaList.grTopField, VaList.vrTopField, VaList.grOffsField,
      VaList.vrOffsField]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      VaList.stackField, VaList.grTopField, VaList.vrTopField, VaList.grOffsField,
      VaList.vrOffsField]
    omega

/-- `direct` holds exactly for 8-aligned displacements in `[0, 16352]`. -/
theorem direct_iff (a : Addr) : a.direct = true ↔ 0 ≤ a.disp ∧ a.disp ≤ 16352 ∧ a.disp % 8 = 0 := by
  simp [Addr.direct]

end AArch64Asm.Varargs
