/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import Kraken.X64.OmniSemantics
public import LeanX86Asm.Builtin

/-!
# Stepping instructions with symbolic registers

`kstep` unfolds `Reg64s.get64`/`set64` into a 16-way `match` when the register is a variable
(`docs/KRAKEN.md`, frames gap 13, and milestone-6 gap B1). These lemmas step one
register-to-register instruction at index `k` of any program, for any registers and (where
the instruction allows) any operand width, and describe the next state with `Reg64s.set64` and
`mergeLow`, so later reads reduce by `get64_set64_self`/`get64_set64_ne`. Each is proved once
from Kraken's `step_at` and the instruction's interpretation.

Flags that an instruction leaves undefined or that a block clobbers are quantified over
(`∀ st : StatusFlags`): the lemma then asks the continuation for every flag state, which
covers the one the instruction produces.
-/

open Kraken (WellFormedLayout Labels label!)

@[expose] public section

namespace LeanX86Asm

/-! ## Registers -/

namespace Regs

theorem get64_set64_self (r : Reg64s) (x : Reg64) (v : BitVec 64) :
    (r.set64 x v).get64 x = v := by
  cases x <;> rfl

theorem get64_set64_ne (r : Reg64s) {x y : Reg64} (v : BitVec 64) (h : y ≠ x) :
    (r.set64 x v).get64 y = r.get64 y := by
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

theorem get64_set64 (r : Reg64s) (x y : Reg64) (v : BitVec 64) :
    (r.set64 x v).get64 y = if y = x then v else r.get64 y := by
  split
  · subst_vars; exact get64_set64_self ..
  · exact get64_set64_ne _ _ ‹_›

/-- A write to the low `w` bits of a register. -/
theorem set_low (r : Reg64s) (x : Reg64) (w : Width) (v : BitVec w.bits) :
    r.set (.low x w) v = r.set64 x (mergeLow w (r.get64 x) v) := by
  cases w <;> rfl

/-- A read of the low `w` bits of a register. -/
theorem get_low (r : Reg64s) (x : Reg64) (w : Width) :
    r.get (.low x w) = (r.get64 x).setWidth w.bits := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  ext i hi
  simp

theorem replaceLow_get (old : BitVec 64) {n : Nat} (v : BitVec n) (hn : n ≤ 64) (i : Nat)
    (hi : i < 64) :
    (old.replaceLow v)[i] = if i < n then v.getLsbD i else old.getLsbD i := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.getElem_setWidth, BitVec.append_eq,
    BitVec.getLsbD_append]
  split
  · rfl
  · simp only [BitVec.getLsbD_extractLsb']
    simp [show i - n < 64 - n by omega, show n + (i - n) = i by omega]

theorem setWidth_mergeLow (w : Width) (old : BitVec 64) (v : BitVec w.bits) (hw : w ≠ .W8) :
    (mergeLow w old v).setWidth w.bits = v := by
  ext i hi
  rw [BitVec.getElem_setWidth]
  cases w
  · exact absurd rfl hw
  · simp only [mergeLow]
    rw [BitVec.getLsbD_eq_getElem (by simp at hi ⊢; omega),
      replaceLow_get _ _ (by decide) _ (by simp at hi ⊢; omega), ite_eq_left hi,
      BitVec.getLsbD_eq_getElem hi]
  · simp only [mergeLow, BitVec.getLsbD_setWidth]
    simp only [Width.bits] at hi
    simp [hi, BitVec.getLsbD_eq_getElem]
    omega
  · simp only [mergeLow, BitVec.getLsbD_eq_getElem hi]

theorem mergeLow_mergeLow (w : Width) (old : BitVec 64) (v v' : BitVec w.bits) :
    mergeLow w (mergeLow w old v) v' = mergeLow w old v' := by
  cases w
  case W32 => rfl
  case W64 => rfl
  all_goals
    ext i hi
    simp only [mergeLow]
    rw [replaceLow_get _ _ (by decide) _ hi, replaceLow_get _ _ (by decide) _ hi]
    split
    · rfl
    · rw [BitVec.getLsbD_eq_getElem hi, replaceLow_get _ _ (by decide) _ hi, ite_eq_right ‹_›]

theorem get512_set512_self (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r = v := by
  cases r <;> rfl

theorem get512_set512_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 512) (h : r' ≠ r) :
    (z.set512 r v).get512 r' = z.get512 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

end Regs

open Regs

/-! ## Instruction steps -/

namespace Step

variable {p : _root_.Program} [WellFormedLayout p] {k : Nat} {post : MachineState → Prop}
  {s : MachineData}

/-- `bsr %src, %dst`: ZF is set exactly when the source is zero, and then `dst` is unchanged;
otherwise `dst` gets the index of the highest set bit. The other flags are undefined. -/
theorem bsr {w : Width} {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op w (.bsr (.low dst w) (.reg (.low src w)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := if (s.regs.get64 src).setWidth w.bits = 0 then s.regs else
            s.regs.set64 dst (mergeLow w (s.regs.get64 dst)
              (BitVec.ofNat _ (w.bits - 1) - ((s.regs.get64 src).setWidth w.bits).clz)),
          status := { st with zf := (s.regs.get64 src).setWidth w.bits == 0 } },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All, get_low]
  intro st
  have h' := h st
  by_cases hz : (s.regs.get64 src).setWidth w.bits = 0
  · rw [ite_eq_left hz] at h'
    rw [ite_eq_left (beq_iff_eq.mpr hz)]
    exact h'
  · rw [ite_eq_right hz] at h'
    rw [ite_eq_right (fun e => hz (beq_iff_eq.mp e))]
    simp only [MachineData.setReg, set_low]
    exact h'

/-- `bsf %src, %dst`: ZF is set exactly when the source is zero, and then `dst` is unchanged;
otherwise `dst` gets the index of the lowest set bit. The other flags are undefined. -/
theorem bsf {w : Width} {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op w (.bsf (.low dst w) (.reg (.low src w)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := if (s.regs.get64 src).setWidth w.bits = 0 then s.regs else
            s.regs.set64 dst (mergeLow w (s.regs.get64 dst)
              ((s.regs.get64 src).setWidth w.bits).ctz),
          status := { st with zf := (s.regs.get64 src).setWidth w.bits == 0 } },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All, get_low]
  intro st
  have h' := h st
  by_cases hz : (s.regs.get64 src).setWidth w.bits = 0
  · rw [ite_eq_left hz] at h'
    rw [ite_eq_left (beq_iff_eq.mpr hz)]
    exact h'
  · rw [ite_eq_right hz] at h'
    rw [ite_eq_right (fun e => hz (beq_iff_eq.mp e))]
    simp only [MachineData.setReg, set_low]
    exact h'

/-- `lzcnt %src, %dst` (the flags are clobbered). -/
theorem lzcnt {w : Width} {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op w (.lzcnt (.low dst w) (.reg (.low src w)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (mergeLow w (s.regs.get64 dst)
              ((s.regs.get64 src).setWidth w.bits).clz),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All, get_low, MachineData.setReg, set_low]
  intro st
  exact h _

/-- `tzcnt %src, %dst` (the flags are clobbered). -/
theorem tzcnt {w : Width} {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op w (.tzcnt (.low dst w) (.reg (.low src w)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (mergeLow w (s.regs.get64 dst)
              ((s.regs.get64 src).setWidth w.bits).ctz),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All, get_low, MachineData.setReg, set_low]
  intro st
  exact h _

/-- `cmov<cc> %src, %dst`: the selected value is written even when the condition fails (so a
32-bit `cmov` always clears bits 63:32). The flags are unchanged. -/
theorem cmov {w : Width} {cc : CondCode} {dst src : Reg64}
    (hk : p[k]? = some (Builtin.op w (.cmovcc cc (.low dst w) (.reg (.low src w)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (mergeLow w (s.regs.get64 dst)
              (if cc.interp s.status then (s.regs.get64 src).setWidth w.bits
                else (s.regs.get64 dst).setWidth w.bits)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All, get_low, MachineData.setReg, set_low]
  exact h

/-- `movl $c, %dst32` (bits 63:32 cleared; the flags are unchanged). -/
theorem movImm32 {dst : Reg64} {c : Int64}
    (hk : p[k]? = some (Builtin.op .W32 (.mov (.reg (.low dst .W32)) (.imm (.int64 c)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((c.toBitVec.setWidth 32).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    MachineData.set, ConstExpr.interp!, Kraken.Effects.All, MachineData.setReg, set_low,
    mergeLow, BitVec.truncate]
  exact h

/-- `xor $c, %dst` (the flags are clobbered). -/
theorem xorImm {w : Width} {dst : Reg64} {c : Int64}
    (hk : p[k]? = some (Builtin.op w (.xor (.reg (.low dst w)) (.imm (.int64 c)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (mergeLow w (s.regs.get64 dst)
            ((s.regs.get64 dst).setWidth w.bits ^^^ c.toBitVec.setWidth w.bits)),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, ConstExpr.interp!, Kraken.Effects.All, MachineData.setReg,
    set_low, get_low, BitVec.truncate]
  intro _
  exact h _

/-- `rolw $8, %r16` (CF and OF are clobbered; the other flags are unchanged, which this lemma
does not record). -/
theorem rol8 {r : Reg64}
    (hk : p[k]? = some (Builtin.op .W16 (.rol (.reg (.low r .W16)) (.imm8 (.int64 8)))))
    (h : ∀ st : StatusFlags, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 r (mergeLow .W16 (s.regs.get64 r)
            (((s.regs.get64 r).setWidth 16).rotateLeft 8)),
          status := st },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.set, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
    Kraken.Effects.All, MachineData.setReg, set_low, get_low]
  have e8 : (((8 : Int64).toBitVec.take 8).toNat &&& 0x1f) = 8 := by decide
  simp only [e8]
  intro _
  exact h _

/-- `bswap %r32`. The flags are unchanged. -/
theorem bswap32 {r : Reg64}
    (hk : p[k]? = some (Builtin.op .W32 (.bswap (.low r .W32))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 r (mergeLow .W32 (s.regs.get64 r)
            (Builtin.byteSwap .w32 ((s.regs.get64 r).setWidth 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setReg, set_low, get_low]
  refine cast (congrArg _ ?_) h
  congr

/-- `bswap %r64`. The flags are unchanged. -/
theorem bswap64 {r : Reg64}
    (hk : p[k]? = some (Builtin.op .W64 (.bswap (.low r .W64))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 r (Builtin.byteSwap .w64 (s.regs.get64 r)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setReg, set_low, get_low, mergeLow]
  refine cast (congrArg _ ?_) h
  congr

/-- `movaps %src, %dst` between registers: bits 127:0 of `%xmm{dst}` get those of
`%xmm{src}`; bits 511:128 of `%zmm{dst}` are unchanged (legacy SSE). The flags are unchanged. -/
theorem movaps {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movaps (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst
            ((s.zmms.get512 dst).replaceLow ((s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `movq $c, %dst` (a sign-extended 32-bit immediate; the flags are unchanged). -/
theorem movImm64 {dst : Reg64} {c : Int64}
    (hk : p[k]? = some (Builtin.op .W64 (.mov (.reg (.low dst .W64)) (.imm (.int64 c)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst c.toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    MachineData.set, ConstExpr.interp!, Kraken.Effects.All, MachineData.setReg, set_low,
    mergeLow, BitVec.truncate, BitVec.setWidth_eq]
  exact h

/-- `movd %src32, %xmm{dst}` (`n = W32`) or `movq %src, %xmm{dst}` (`n = W64`): bits 127:0 of
`%xmm{dst}` get the low `n` bits of `src`, zero-extended; bits 511:128 are unchanged (legacy
SSE). The flags are unchanged. -/
theorem movIn {n : Width} {dst : RegMm} {src : Reg64}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.reg (.low src n))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            (((s.regs.get64 src).setWidth n.bits).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, RegZmms.setLegacy, get_low, Kraken.Effects.All]
  exact h

/-- `andps` `%xmm{src}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become their bitwise
AND with those of `%xmm{src}`; bits 511:128 are unchanged (legacy SSE). The flags are
unchanged. -/
theorem andps {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.andps (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 &&& (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `andpd` `%xmm{src}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become their bitwise
AND with those of `%xmm{src}`; bits 511:128 are unchanged (legacy SSE). The flags are
unchanged. -/
theorem andpd {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.andpd (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 &&& (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `xorps` `%xmm{src}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become their bitwise
XOR with those of `%xmm{src}`; bits 511:128 are unchanged (legacy SSE). The flags are
unchanged. -/
theorem xorps {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.xorps (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 ^^^ (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `xorpd` `%xmm{src}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become their bitwise
XOR with those of `%xmm{src}`; bits 511:128 are unchanged (legacy SSE). The flags are
unchanged. -/
theorem xorpd {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.xorpd (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 ^^^ (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `j<cc> l`: to `l` if the condition holds, else to the next directive. -/
theorem jcc {cc : CondCode} {l : Kraken.Label}
    (hk : p[k]? = some (Builtin.op .W64 (.jcc cc l)))
    (htaken : cc.interp s.status = true →
      Eventually (step1 p.toExecutable) post ⟨s, @label! p.toExecutable.labels l⟩)
    (hnot : cc.interp s.status = false →
      Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Builtin.op, Directive.interp, Instr.interp, Operation.interp]
  cases hc : cc.interp s.status
  · simpa only [Bool.false_eq_true, ite_false, Kraken.Effects.All] using hnot hc
  · simpa only [ite_true, Kraken.Effects.All] using htaken hc

end Step

end LeanX86Asm
