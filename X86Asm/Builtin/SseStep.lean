/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Step
public import X86Asm.Sse.Step
public import X86Asm.Feasibility.Float

/-!
# Stepping scalar SSE and the integer instructions of the floating-point builtins

As `X86Asm.Step`: each lemma steps one register-to-register instruction at index `k` of any
program, with symbolic registers, and describes the next state with `RegZmms.set512`,
`Reg64s.set64`, `legacyLow` (a legacy scalar write: the low `n` bits of a vector register
replaced, bits 511:n kept) and the lean-hardware-float operation Kraken uses. The scalar lanes are
read as `(s.zmms.get512 r).extractLsb' 0 n` (`lane`).

These are the steps of `fmin`/`fmax` (`X86Asm.Builtin.MinMax`) and of the unsigned conversions
(`X86Asm.Builtin.Convert`). The scalar SSE ones (`ucomiss`/`ucomisd`, the generic `scalar` and
`movScalar`, `cvtsi2ssq`/`cvtsi2sdq`, `cvttss2siq`/`cvttsd2siq`, with `lane` and `sseI`) are
`X86Asm.Sse.Step`'s, re-exported here, which also has their memory-source forms and imports no
builtin. This module adds `orps`, `jmp` to a label and a label directive; and `movl %src32,
%dst32`, `andl` with an immediate, `addq`/`orq`/`xorq` between registers, `shrq $1` and `testq`.
-/

open Kraken (WellFormedLayout Labels label!)
open X86Asm.Feasibility.Float (legacyLow take_get_xmm setLegacyLow)

@[expose] public section

namespace X86Asm

namespace Step

open Regs

variable {p : _root_.Program} [WellFormedLayout p] {k : Nat} {post : MachineState → Prop}
  {s : MachineData}

/-- `orps %xmm{src}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become their OR with those of
`%xmm{src}`; bits 511:128 are unchanged. The flags are unchanged. -/
theorem orps {dst src : RegMm}
    (hk : p[k]? = some (sseI (.orps (.avx (.xmm dst)) (.avx (.xmm src)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 ||| (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `jmp l`. -/
theorem jmp {l : Kraken.Label}
    (hk : p[k]? = some (.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label l) .after_current_instruction)) false) false)))
    (h : Eventually (step1 p.toExecutable) post ⟨s, @label! p.toExecutable.labels l⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  have e : ∀ a b : Int64, a + (b - a) = b := fun a b => by grind
  simp_all [Kraken.Effects.All]

/-- A label directive does nothing. -/
theorem label {l : Kraken.Label} (hk : p[k]? = some (.label l))
    (h : Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Kraken.Effects.All]
  exact h

/-- `movl %src32, %dst32` (bits 63:32 of `dst` cleared; the flags are unchanged). -/
theorem movRR32 {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op .W32
      (.mov (.reg (.low dst .W32)) (.regOrMem (.reg (.low src .W32))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (((s.regs.get64 src).setWidth 32).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, Kraken.Effects.All, MachineData.setReg, set_low, get_low,
    mergeLow]
  exact h

/-- `andl $c, %dst32` (bits 63:32 cleared; the flags are clobbered). -/
theorem andImm32 {dst : Reg64} {c : Int64}
    (hk : p[k]? = some (Builtin.op .W32 (.and (.reg (.low dst .W32)) (.imm (.int64 c)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst
            (((s.regs.get64 dst).setWidth 32 &&& c.toBitVec.setWidth 32).zeroExtend 64),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, ConstExpr.interp!, Kraken.Effects.All, MachineData.setReg,
    set_low, get_low, BitVec.truncate, mergeLow]
  intro _
  exact h _

/-- `addq %src, %dst` (the flags are clobbered). -/
theorem addRR64 {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op .W64
      (.add (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64))))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (s.regs.get64 src + s.regs.get64 dst),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, Kraken.Effects.All, MachineData.setReg, set_low, get_low,
    mergeLow]
  have e : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => BitVec.setWidth_eq x
  simp only [e]
  exact h _

/-- `orq %src, %dst` (the flags are clobbered). -/
theorem orRR64 {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op .W64
      (.or (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64))))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (s.regs.get64 dst ||| s.regs.get64 src),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, Kraken.Effects.All, MachineData.setReg, set_low, get_low,
    mergeLow]
  have e : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => BitVec.setWidth_eq x
  simp only [e]
  intro _
  exact h _

/-- `xorq %src, %dst` (the flags are clobbered). -/
theorem xorRR64 {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op .W64
      (.xor (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64))))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (s.regs.get64 dst ^^^ s.regs.get64 src),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, Kraken.Effects.All, MachineData.setReg, set_low, get_low,
    mergeLow]
  have e : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => BitVec.setWidth_eq x
  simp only [e]
  intro _
  exact h _

/-- `shrq $1, %dst` (the flags are clobbered). -/
theorem shr1 {dst : Reg64}
    (hk : p[k]? = some (Builtin.op .W64 (.shr (.reg (.low dst .W64)) (.imm8 (.int64 1)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst >>> 1), status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.set, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
    Kraken.Effects.All, MachineData.setReg, set_low, get_low, mergeLow]
  have e1 : ((Int64.toBitVec 1).take 8).toNat &&& 63 = 1 := by decide
  have e : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => BitVec.setWidth_eq x
  simp only [e1, e, Width.bits]
  intro _
  exact h _

/-- The status flags of `test` with result `v` (CF and OF cleared, AF given). -/
def testFlags (v : BitVec 64) (af : Bool) : StatusFlags :=
  StatusFlags.from_result v { cf := false, af, of := false }

/-- `testq %src, %src`: SF, ZF and PF from `src` (CF and OF cleared, AF undefined). -/
theorem testRR64 {src : Reg64}
    (hk : p[k]? = some (Builtin.op .W64
      (.test (.reg (.low src .W64)) (.regOrMem (.reg (.low src .W64))))))
    (h : ∀ af : Bool, Eventually (step1 p.toExecutable) post
      ⟨{ s with status := testFlags (s.regs.get64 src &&& s.regs.get64 src) af },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, Kraken.Effects.All, get_low]
  have e : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => BitVec.setWidth_eq x
  simp only [e]
  exact h

end Step

end X86Asm
