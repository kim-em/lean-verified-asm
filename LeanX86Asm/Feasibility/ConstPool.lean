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

@[expose] public section

/-!
# Loading a constant-pool entry into an `xmm` register

`movsd .LC0(%rip), %xmmN` (legacy SSE2, `F2 0F 10 /r`) loads the 64-bit pattern of the `.quad` at
`.LC0`. For the memory-source form the Intel SDM specifies: bits 63:0 of `%xmmN` get the memory
operand, bits 127:64 are cleared, and (legacy SSE encoding) bits `MAXVL-1:128` of the
corresponding `%ymmN`/`%zmmN` are unchanged. This is the load `Const.loadFloat` will use for
doubles. The legacy encoding reaches only `%xmm0`–`%xmm15` (no EVEX), so the destination is
restricted to those (`LegacyXmm`); Kraken's `RegMm` also has `mm16`–`mm31`.

The pool's bytes being in memory at the label's address is an explicit hypothesis. Kraken has no
sections, so the pool sits in the code, behind a `jmp`.
-/

namespace LeanX86Asm.Feasibility.ConstPool

-- `kstep` does not unfold SSE/AVX instructions on this Kraken.
attribute [kstep] AvxOperation.interp MachineData.movScalar

/-- The vector registers a legacy SSE (non-EVEX) encoding can name: `%xmm0`–`%xmm15`. -/
def isLegacyXmm : RegMm → Bool
  | .mm0 | .mm1 | .mm2 | .mm3 | .mm4 | .mm5 | .mm6 | .mm7
  | .mm8 | .mm9 | .mm10 | .mm11 | .mm12 | .mm13 | .mm14 | .mm15 => true
  | _ => false

/-- A register `%xmm0`–`%xmm15`, the only ones legacy `movsd` can encode. -/
abbrev LegacyXmm := { r : RegMm // isLegacyXmm r = true }

/-- The pool load for any vector register index; `constLoad` restricts it to encodable ones. -/
def constLoadAt (r : RegMm) (c : Int64) : Program := ⸨prog|
start:
  movsd .LC0(%rip), %❰AvxReg.xmm r❱
  jmp done
.LC0:
  .quad ❰.int64 c❱
done:
⸩

/-- Writing register `r` leaves every other register alone. -/
theorem get512_set512_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 512) (h : r' ≠ r) :
    (z.set512 r v).get512 r' = z.get512 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem get512_set512_self (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r = v := by
  cases r <;> rfl

theorem replaceLow_512 {n} (o : BitVec 512) (v : BitVec n) (hn : n = 128) :
    o.replaceLow v = (o.extractLsb' 128 384 ++ (hn ▸ v)).setWidth 512 := by
  subst hn; rfl

theorem replaceLow_lo (o : BitVec 512) (v : BitVec 64) :
    (o.replaceLow (v.setWidth 128)).extractLsb' 0 64 = v := by
  rw [replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
  rw [BitVec.getLsbD_append]
  simp [hi, show i < 128 by omega, show i < 512 by omega]

theorem replaceLow_mid (o : BitVec 512) (v : BitVec 64) :
    (o.replaceLow (v.setWidth 128)).extractLsb' 64 64 = 0 := by
  rw [replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [show 64 + i < 128 by omega]

theorem replaceLow_hi (o : BitVec 512) (v : BitVec 128) :
    (o.replaceLow v).extractLsb' 128 384 = o.extractLsb' 128 384 := by
  rw [replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [hi, show 128 + i < 512 by omega]

/-- `%xmm{r}`'s bits 63:0 hold the pool's 64 bits and bits 127:64 are cleared; bits 511:128 of
`%zmm{r}` and every other vector register are unchanged; so are the general-purpose registers,
the flags, DF, the segment bases and memory. -/
theorem constLoadAt_correct (r : RegMm) (c : Int64)
    [WellFormedLayout (constLoadAt r c)] (R : DataMem → Prop) :
    FragmentSpec (constLoadAt r c)
      (fun s => let := (constLoadAt r c).toExecutable.labels
        s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (label! ".LC0").toBitVec) ⋆ R)
      (fun s s' =>
        (s'.zmms.get512 r).extractLsb' 0 64 = c.toBitVec ∧
        (s'.zmms.get512 r).extractLsb' 64 64 = 0 ∧
        (s'.zmms.get512 r).extractLsb' 128 384 = (s.zmms.get512 r).extractLsb' 128 384 ∧
        (∀ r', r' ≠ r → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  intro s h_mem
  -- Run to the exact final state first (`kstep` would unfold `extractLsb'` in the postcondition).
  refine eventually_weaken _
    (fun st => st.pc = (constLoadAt r c).toExecutable.addrOf (constLoadAt r c).length ∧
      st.data = s.setAvxLegacyReg (.xmm r) (c.toBitVec.setWidth 128)) _ _ ?_ ?_
  · rintro ⟨_, _⟩ ⟨hpc, rfl⟩
    refine ⟨hpc, ?_, ?_, ?_, fun r' h => get512_set512_ne _ _ h, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only [MachineData.setAvxLegacyReg, RegZmms.setLegacy, get512_set512_self]
    · exact replaceLow_lo ..
    · exact replaceLow_mid ..
    · exact replaceLow_hi ..
  have h_addr (X Y : Int64) :
      (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
        Y.toBitVec := by
    grind
  change Eventually (step1 (constLoadAt r c).toExecutable) _
    ⟨s, (constLoadAt r c).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only [AddressSize.address_size, Width.bits]
      rw [h_addr, ← Labels.label!_of_label?
        (label?_eq_some_addrOf (p := constLoadAt r c) (lbl := ".LC0") rfl)]
      exact h_mem
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rw [show c.toInt = c.toBitVec.toInt from rfl, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- Load the constant `c` into `%xmm{r}` (`%xmm0`–`%xmm15`) from a one-entry pool. -/
def constLoad (r : LegacyXmm) (c : Int64) : Program := constLoadAt r.1 c

/-- `constLoad` loads exactly the constant's bits: bits 63:0 of `%xmm{r}` hold `c`, bits 127:64
are cleared, bits 511:128 and every other register, flag and memory byte are unchanged. -/
theorem constLoad_correct (r : LegacyXmm) (c : Int64)
    [l : WellFormedLayout (constLoad r c)] (R : DataMem → Prop) :
    FragmentSpec (constLoad r c)
      (fun s => let := (constLoad r c).toExecutable.labels
        s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (label! ".LC0").toBitVec) ⋆ R)
      (fun s s' =>
        (s'.zmms.get512 r.1).extractLsb' 0 64 = c.toBitVec ∧
        (s'.zmms.get512 r.1).extractLsb' 64 64 = 0 ∧
        (s'.zmms.get512 r.1).extractLsb' 128 384 = (s.zmms.get512 r.1).extractLsb' 128 384 ∧
        (∀ r', r' ≠ r.1 → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) :=
  @constLoadAt_correct r.1 c l R

end LeanX86Asm.Feasibility.ConstPool
