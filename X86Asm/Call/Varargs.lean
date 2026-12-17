/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Call.Properties
public import Kraken.X64.Syntax
public import X86Asm.Verified

/-!
# Variadic functions: the register save area and `va_start`

System V psABI section 3.5.7. A variadic function's prologue stores the argument registers
that may hold unnamed arguments in a 176-byte *register save area*: `%rdi, %rsi, %rdx, %rcx,
%r8, %r9` at offsets 0, 8, …, 40, then `%xmm0`–`%xmm7` at 48, 64, …, 160 (16 bytes each).
`va_list` is a one-element array of

    struct { unsigned int gp_offset;      // offset 0
             unsigned int fp_offset;      // offset 4
             void *overflow_arg_area;     // offset 8
             void *reg_save_area; }       // offset 16; size 24, alignment 8

and `va_start` sets `reg_save_area` to the save area, `gp_offset` to 8 times the INTEGER
registers taken by named parameters (including a hidden return pointer), `fp_offset` to 48
plus 16 times the SSE registers taken by named parameters, and `overflow_arg_area` to the
address just past the named stack arguments, `CFA + stackSize`. Seven and eight named `long`s
both fill the six INTEGER registers (`gp_offset = 48`), but leave 8 and 16 bytes of named
stack arguments, so `overflow_arg_area` is `CFA + 8` and `CFA + 16` respectively.

`spill` is the save-area prologue and `start` is `va_start`, as Kraken instructions.
Their contracts are proved in milestone 8; the varargs harness tests them against GCC's
`va_arg`.
-/

@[expose] public section

open VerifiedAsm
namespace X86Asm.Varargs

open X86Asm.Call VerifiedAsm.Call

/-- The size of the register save area: 6 × 8 bytes of INTEGER registers, then 8 × 16 bytes
of SSE registers. -/
def saveAreaSize : Nat := 176

/-- Offset in the save area of the `i`-th INTEGER argument register. -/
def gpSlot (i : Nat) : Nat := 8 * i

/-- Offset in the save area of `%xmmi`. -/
def xmmSlot (i : Nat) : Nat := 48 + 16 * i

/-- `va_list` field offsets, size and alignment. -/
def gpOffsetField : Nat := 0
def fpOffsetField : Nat := 4
def overflowArgAreaField : Nat := 8
def regSaveAreaField : Nat := 16
def vaListSize : Nat := 24
def vaListAlign : Nat := 8

/-- The initial `va_list` state, from the named parameters. -/
structure Start where
  gpOffset : Nat
  fpOffset : Nat
  /-- `overflow_arg_area` is `CFA + overflowOffset`: the first unnamed stack argument, if
  any, is at or (after alignment) above it. -/
  overflowOffset : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `va_start`'s state for the callee of `sig`, from the classification of its named
parameters. It never fails (`Start.ofSignature_ok`); the `Except` is the common shape of both
architectures' entry point (AArch64's refuses floating-point named parameters). -/
def Start.ofSignature (sig : Signature) : Except String Start :=
  let l := classify sig
  .ok ⟨8 * l.gpUsed, 48 + 16 * l.sseUsed, l.stackSize⟩

theorem Start.ofSignature_ok (sig : Signature) :
    Start.ofSignature sig =
      .ok ⟨8 * (classify sig).gpUsed, 48 + 16 * (classify sig).sseUsed, (classify sig).stackSize⟩ :=
  rfl

/-- Named INTEGER and SSE registers, recovered from the offsets. -/
def Start.namedGp (s : Start) : Nat := s.gpOffset / 8
def Start.namedSse (s : Start) : Nat := (s.fpOffset - 48) / 16

theorem Start.offsets_bounded {sig : Signature} {s : Start} (h : Start.ofSignature sig = .ok s) :
    s.gpOffset ≤ 48 ∧ s.fpOffset ≤ 176 := by
  have hg := (classify_gpRegs sig []).2
  have hs := (classify_xmmRegs sig []).2
  rw [Start.ofSignature_ok] at h
  cases h
  dsimp only
  omega

/-! ## Instructions -/

/-- A memory location `disp(%base)`. -/
structure Addr where
  base : Reg64
  disp : Int
  deriving Repr, DecidableEq

def Addr.at (a : Addr) (off : Int) : AddrExpr :=
  { base := some (.reg a.base), idx := none, disp := .int64 (Int64.ofInt (a.disp + off)) }

/-- Kraken's register for an INTEGER argument register. -/
def _root_.X86Asm.Call.Gpr.toReg64 : Gpr → Reg64
  | .rdi => .rdi | .rsi => .rsi | .rdx => .rdx | .rcx => .rcx | .r8 => .r8 | .r9 => .r9
  | .rax => .rax

/-- `%xmmi` for `i < 8`. -/
def xmmReg : Nat → RegMm
  | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3 | 4 => .mm4 | 5 => .mm5 | 6 => .mm6
  | _ => .mm7

/-- `movq %r, a`. -/
def storeQ (r : Reg64) (a : AddrExpr) : Instr :=
  .regular .W64 .W64 (.mov (.mem a) (.reg (.low r .W64))) false

/-- `movl $n, a`. -/
def storeImmL (n : Nat) (a : AddrExpr) : Instr :=
  .regular .W64 .W32 (.mov (.mem a) (.imm (.int64 (Int64.ofNat n)))) false

/-- `leaq a, %r`. -/
def leaQ (a : AddrExpr) (r : Reg64) : Instr :=
  .regular .W64 .W64 (.lea (.low r .W64) a) false

/-- `movaps %xmmi, a`. -/
def storeXmm (i : Nat) (a : AddrExpr) : Instr :=
  .avx .W64 .W128 (.movaps (.mem a) (.avx (.xmm (xmmReg i))))

/-- `testb %al, %al`. -/
def testAl : Instr := .regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.reg (.low .rax .W8))) false

/-- `je l`. -/
def je (l : String) : Instr := .regular .W64 .W64 (.jcc .z l) false

/-- The save-area prologue, run on entry before anything changes the argument registers or
`%al`. It stores the INTEGER argument registers not taken by named parameters into their
slots of the save area at `save`, then, unless `%al` is 0 (the caller passed no vector
registers), the SSE argument registers not taken by named parameters, with `movaps`:
`save` must be 16-byte aligned. Registers holding named parameters are not stored, since
`va_arg` never reads their slots. `skip` is a fresh local label. Only memory is written;
flags are clobbered when the SSE part is present. -/
def spill (s : Start) (save : Addr) (skip : String) : _root_.Program :=
  let gps := (List.range' s.namedGp (6 - s.namedGp)).map fun i =>
    Kraken.Directive.instr (storeQ (intArgReg i).toReg64 (save.at (gpSlot i)))
  let xmms := (List.range' s.namedSse (8 - s.namedSse)).map fun i =>
    Kraken.Directive.instr (storeXmm i (save.at (xmmSlot i)))
  gps ++ if xmms.isEmpty then [] else
    [.instr testAl, .instr (je skip)] ++ xmms ++ [.label skip]

/-- The operands of `start`: the `va_list` at `va`, the register save area at `save`, the CFA
(the address just above the return address, where the first stack argument is) at `cfa`,
and a `scratch` register. `start` writes `scratch` before it last uses the bases of `va` and
`save`, so `scratch` must be neither; nor `%rsp`. (It may be the base of `cfa`, which is
used first.) Build one with `StartOps.check`, or directly with `by decide` proofs. -/
structure StartOps where
  va : Addr
  save : Addr
  cfa : Addr
  scratch : Reg64
  scratch_ne_va : scratch ≠ va.base
  scratch_ne_save : scratch ≠ save.base
  scratch_ne_rsp : scratch ≠ .rsp

/-- The checked constructor of `StartOps`: rejects a `scratch` that aliases the base of `va`
or `save`, or is `%rsp`. -/
def StartOps.check (va save cfa : Addr) (scratch : Reg64) : Except String StartOps :=
  if h1 : scratch = va.base then .error "Varargs.start: scratch is the va_list's base register"
  else if h2 : scratch = save.base then
    .error "Varargs.start: scratch is the save area's base register"
  else if h3 : scratch = .rsp then .error "Varargs.start: scratch is %rsp"
  else .ok ⟨va, save, cfa, scratch, h1, h2, h3⟩

/-- The registers `start` writes: `scratch`. -/
def StartOps.clobbers (o : StartOps) : Clobbers := { gprs := [o.scratch] }

/-- `va_start`: initialise the `va_list` at `o.va` for a function whose register save area is
at `o.save` and whose CFA is `o.cfa`. Clobbers `o.scratch` (`StartOps.clobbers`); writes the
24 bytes at `o.va`. Each use initialises its `va_list` independently. -/
def start (s : Start) (o : StartOps) : _root_.Program :=
  [ .instr (storeImmL s.gpOffset (o.va.at gpOffsetField)),
    .instr (storeImmL s.fpOffset (o.va.at fpOffsetField)),
    .instr (leaQ (o.cfa.at s.overflowOffset) o.scratch),
    .instr (storeQ o.scratch (o.va.at overflowArgAreaField)),
    .instr (leaQ (o.save.at 0) o.scratch),
    .instr (storeQ o.scratch (o.va.at regSaveAreaField)) ]

end X86Asm.Varargs
