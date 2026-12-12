/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep

open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)
open Kraken.X64.Parser

public section

/-!
# Loading a constant-pool entry into an `xmm` register

`vmovq .LC0(%rip), %xmmN` loads the 64-bit pattern of the `.quad` at `.LC0` and clears the rest of
the register. (Kraken has no scalar SSE `movsd`/`movq` load yet; `vmovq` is the VEX form.)
The pool's bytes being in memory at the label's address is an explicit hypothesis. Kraken has no
sections, so the pool sits in the code, behind a `jmp`.
-/

namespace LeanX86Asm.Feasibility.ConstPool

-- `kstep` does not unfold AVX instructions on this Kraken.
attribute [kstep] AvxOperation.interp

/-- Load the constant `c` into `%xmm{r}` from a one-entry pool. -/
def constLoad (r : RegMm) (c : Int64) : Program := ⸨prog|
start:
  vmovq .LC0(%rip), %❰AvxReg.xmm r❱
  jmp done
.LC0:
  .quad ❰.int64 c❱
done:
⸩

set_option exponentiation.threshold 512 in
/-- Writing an `xmm` register and reading it back gives the value written. -/
theorem get_setAvxReg_xmm (s : MachineData) (r : RegMm) (v : BitVec 128) :
    (s.setAvxReg (.xmm r) v).zmms.get (.xmm r) = v := by
  have h : ∀ x : BitVec 128, (x.zeroExtend 512).take 128 = x := fun x => by
    ext i hi; simp [BitVec.take, show i < 512 by omega, BitVec.getLsbD_eq_getElem hi]
  cases r <;> exact h v

/-- `%xmm{r}` ends up holding exactly the pool's 64 bits (zero-extended); the general-purpose
registers, flags and memory are unchanged. -/
theorem constLoad_correct (r : RegMm) (c : Int64) [WellFormedLayout (constLoad r c)]
    (R : DataMem → Prop) :
    FragmentSpec (constLoad r c)
      (fun s => let := (constLoad r c).toExecutable.labels
        s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (label! ".LC0").toBitVec) ⋆ R)
      (fun s s' =>
        s'.zmms.get (.xmm r) = c.toBitVec.setWidth 128 ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.dmem = s.dmem) := by
  intro s h_mem
  have h_addr (X Y : Int64) :
      (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
        Y.toBitVec := by
    grind
  change Eventually (step1 (constLoad r c).toExecutable) _ ⟨s, (constLoad r c).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only [AddressSize.address_size, Width.bits]
      rw [h_addr, ← Labels.label!_of_label?
        (label?_eq_some_addrOf (p := constLoad r c) (lbl := ".LC0") rfl)]
      exact h_mem
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show c.toInt = c.toBitVec.toInt from rfl, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact get_setAvxReg_xmm _ _ _
  -- `rfl` would unfold the 512-bit register update; the record update leaves these fields alone.
  all_goals simp only [MachineData.setAvxReg]

end LeanX86Asm.Feasibility.ConstPool
