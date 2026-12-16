/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Select
public import X86Asm.Builtin.Spec

/-!
# Select: the contracts

For every condition code, width and registers (no case analysis on any of them), at every
layout:

* `gpr_spec`: `cmov<cc> %src, %dst` leaves in `dst`'s low `w` bits those of `src` if `cc` holds
  on the flags before, else its own; it writes `dst` as a `w`-bit register either way, so at 32
  bits bits 63:32 are cleared even when the condition fails, and at 16 bits they are kept. Only
  `dst` changes; the flags do not.
* `xmm_spec`: `j<!cc> skip; movaps %src, %dst; skip:` replaces bits 127:0 of `%xmm{dst}` with
  those of `%xmm{src}` if `cc` holds, and otherwise changes nothing. Bits 511:128 of
  `%zmm{dst}` are kept (legacy SSE `movaps`). Only `dst` changes; the flags do not.

`CondCode.negate_interp` (the branch's condition is the negation) is proved by cases on the
condition code.
-/

open Kraken (WellFormedLayout)

@[expose] public section

theorem CondCode.negate_interp (cc : CondCode) (f : StatusFlags) :
    cc.negate.interp f = !cc.interp f := by
  obtain ⟨cf, pf, af, zf, sf, of⟩ := f
  cases cc <;> cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of <;> rfl

open VerifiedAsm
namespace X86Asm.Select

open Regs Builtin
open Feasibility.ConstPool (LegacyXmm)

/-- What `gpr` changes: `dst`. -/
def gprClobbers (dst : Reg64) : Clobbers := { gprs := [dst] }

/-- What `xmm` changes: `dst`. -/
def xmmClobbers (dst : RegMm) : Clobbers := { vecs := [dst] }

/-- The value `cmov<cc>` leaves in `dst`'s low `w` bits. -/
def gprValue (cc : CondCode) (w : OpWidth) (dst src : Reg64) (s : MachineData) :
    BitVec w.bits :=
  if cc.interp s.status then lowBits w (s.regs.get64 src) else lowBits w (s.regs.get64 dst)

theorem gpr_spec (cc : CondCode) (w : OpWidth) (dst src : Reg64)
    [WellFormedLayout (gprProg cc w dst src)] :
    FragmentSpec (gprProg cc w dst src) (fun _ => True)
      (fun s s' => Result w dst (gprValue cc w dst src s) s s' ∧
        (gprClobbers dst).Agree s s') := by
  intro s _
  change Eventually (step1 (gprProg cc w dst src).toExecutable) _
    ⟨s, (gprProg cc w dst src).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.cmov rfl (.done _ ⟨rfl, ⟨get64_set64_self .., rfl⟩, fun r h => ?_, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
  exact get64_set64_ne _ _ (by simpa [gprClobbers] using h)

/-- The 512-bit value `xmm` leaves in `%zmm{dst}`. -/
def xmmValue (cc : CondCode) (dst src : RegMm) (s : MachineData) : BitVec 512 :=
  if cc.interp s.status then
    (s.zmms.get512 dst).replaceLow ((s.zmms.get512 src).setWidth 128)
  else s.zmms.get512 dst

theorem xmm_spec (cc : CondCode) (dst src : RegMm) (skip : Kraken.Label)
    [l : WellFormedLayout (xmmProg cc dst src skip)] :
    FragmentSpec (xmmProg cc dst src skip) (fun _ => True)
      (fun s s' => (s'.zmms.get512 dst = xmmValue cc dst src s ∧ s'.dmem = s.dmem) ∧
        (xmmClobbers dst).Agree s s') := by
  intro s _
  change Eventually (step1 (xmmProg cc dst src skip).toExecutable) _
    ⟨s, (xmmProg cc dst src skip).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  -- The end of the fragment is the address of `skip`.
  have hend : (xmmProg cc dst src skip).toExecutable.addrOf 3 =
      (xmmProg cc dst src skip).toExecutable.addrOf 2 := by
    have := Kraken.Executable.addrOf_succ (e := (xmmProg cc dst src skip).toExecutable) (n := 2)
      (c := { directive := .label skip, size := 0 })
      rfl
    simpa using this
  have hskip : @Kraken.Labels.label! (xmmProg cc dst src skip).toExecutable.labels skip =
      (xmmProg cc dst src skip).toExecutable.addrOf 2 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by simp [xmmProg, Builtin.op, List.findIdx?_cons, Kraken.Directive.isLabel]))
  refine Step.jcc rfl (fun ht => ?_) (fun hn => ?_)
  · rw [CondCode.negate_interp, Bool.not_eq_true'] at ht
    rw [hskip]
    refine .done _ ⟨hend.symm, ⟨by simp [xmmValue, ht], rfl⟩, Clobbers.Agree.refl _ _⟩
  · rw [CondCode.negate_interp, Bool.not_eq_false'] at hn
    refine Step.movaps rfl (.done _ ⟨hend.symm, ⟨?_, rfl⟩, fun _ _ => rfl, fun v hv => ?_,
      fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
    · simp only [xmmValue, hn, ite_true, get512_set512_self]
    · exact get512_set512_ne _ _ (by simpa [xmmClobbers] using hv)

/-! ## As `Verified` fragments -/

/-- `dst := cc ? src : dst` between general-purpose registers, at width `w`. -/
def gpr (cc : CondCode) (w : OpWidth) (dst src : Reg64) : Verified Unit where
  prog := gprProg cc w dst src
  clobbers := gprClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result w dst (gprValue cc w dst src s) s s'
  closed := closed_of_nil rfl
  spec l _ := @gpr_spec cc w dst src l

/-- `%xmm{dst} := cc ? %xmm{src} : %xmm{dst}` (bits 127:0), with the local label `skip`. -/
def xmm (cc : CondCode) (dst src : LegacyXmm) (skip : Kraken.Label) : Verified Unit where
  prog := xmmProg cc dst.1 src.1 skip
  clobbers := xmmClobbers dst.1
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 dst.1 = xmmValue cc dst.1 src.1 s ∧ s'.dmem = s.dmem
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    have hu : (xmmProg cc dst.1 src.1 skip).usedLabels = [skip] := rfl
    have hl : Kraken.Program.labels (xmmProg cc dst.1 src.1 skip) = [skip] := rfl
    rw [hu, hl]
    exact List.Subset.refl _
  spec l _ := @xmm_spec cc dst.1 src.1 skip l

end X86Asm.Select
