/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep
public import X86Asm.Feasibility.ConstPool
public import X86Float.C
import X86Float.Theory.ToIntBasic

open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)
open Kraken.X64.Parser
open X86Asm.Feasibility.ConstPool (LegacyXmm get512_set512_ne get512_set512_self replaceLow_512)

@[expose] public section

/-!
# Scalar SSE arithmetic and conversion

Kraken gives the legacy SSE/SSE2 scalar instructions their meaning through lean-hardware-float's
default-environment functions (`X86Float.F64.add`, `X86Float.F64.cvtt32`, …): round to nearest
even, no flush-to-zero or denormals-are-zero, exceptions masked. The MXCSR register is not
modelled, so these theorems hold for that environment only, the one the System V ABI sets up at
process start.

* `addsd %xmm{x}, %xmm{d}`, `addsd .LC0(%rip), %xmm{d}` and `addss %xmm{x}, %xmm{d}`: the low
  lane of `%xmm{d}` becomes the sum (`X86Float.F64.add` / `X86Float.F32.add` of the two low
  lanes), the rest of `%xmm{d}` (and, legacy encoding, of `%zmm{d}`) is unchanged.
  The public statements (`addsdReg_correct`, `addssReg_correct`, `addsdPool_correct`) range
  over `%xmm0`–`%xmm15` (`ConstPool.LegacyXmm`), the registers the legacy encoding can name
  (the lowering refuses `%xmm16`–`%xmm31`); the `…At` forms over Kraken's `RegMm` are the
  proofs.
* `cvttsd2si %xmm0, %eax`: when the C conversion `(int32_t) d` is defined
  (`X86Float.C.Double.toInt32? d = some n`), `%eax` holds `n` and bits 63:32 of `%rax` are zero.
-/

namespace X86Asm.Feasibility.Float

attribute [kstep] AvxOperation.interp MachineData.sseScalar AvxRegOrMem.interpScalar

/-! ## Bit lemmas -/

/-- The low `m` bits of `%xmm{r}` are the low `m` bits of `%zmm{r}`. -/
theorem take_get_xmm (z : RegZmms) (r : RegMm) (m : Nat) (hm : m ≤ 128) :
    (z.get (AvxReg.xmm r)).take m = (z.get512 r).extractLsb' 0 m := by
  ext i hi
  simp [RegZmms.get, AvxReg.base, BitVec.take, AvxWidth.bits, show i < 128 by omega]

/-- Replace the low `m` bits of the low 128 of `o` with `v`, writing back with legacy semantics. -/
abbrev legacyLow (o : BitVec 512) {m : Nat} (v : BitVec m) : BitVec 512 :=
  o.replaceLow ((o.setWidth 128).replaceLow v)

theorem getLsbD_legacyLow (o : BitVec 512) {m : Nat} (v : BitVec m) (hm : m ≤ 128) (i : Nat) :
    (legacyLow o v).getLsbD i = if i < m then v.getLsbD i else o.getLsbD i := by
  simp only [legacyLow, BitVec.replaceLow, BitVec.append_eq, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.drop, BitVec.getLsbD_extractLsb']
  by_cases him : i < m
  · simp [him, show i < 128 by omega, show i < 512 by omega]
  · by_cases h128 : i < 128
    · simp [him, h128, show i < 512 by omega, show m + (i - m) = i by omega]
      omega
    · by_cases h512 : i < 512
      · simp [him, h128, h512, show 128 + (i - 128) = i by omega]
        omega
      · simp [him, h128, h512, BitVec.getLsbD_of_ge o i (by omega)]

theorem legacyLow_lo (o : BitVec 512) {m : Nat} (v : BitVec m) (hm : m ≤ 128) :
    (legacyLow o v).extractLsb' 0 m = v := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add]
  rw [getLsbD_legacyLow _ _ hm]
  simp [hi]

theorem legacyLow_hi (o : BitVec 512) {m : Nat} (v : BitVec m) (hm : m ≤ 128) :
    (legacyLow o v).extractLsb' m (512 - m) = o.extractLsb' m (512 - m) := by
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [getLsbD_legacyLow _ _ hm]
  simp

/-- The vector registers after a legacy scalar write of `v` to the low lane of `%xmm{d}`. -/
theorem setLegacyLow (z : RegZmms) (d : RegMm) {m : Nat} (v : BitVec m) :
    z.setLegacy (AvxReg.xmm d) ((z.get (AvxReg.xmm d)).replaceLow v) =
      z.set512 d (legacyLow (z.get512 d) v) := by
  simp only [RegZmms.setLegacy, RegZmms.get, AvxReg.base, legacyLow, BitVec.take]
  congr 3

/-! ## `addsd` and `addss` -/

/-- `addsd %xmm{x}, %xmm{d}`. -/
def addsdRegAt (d x : RegMm) : Program := ⸨prog|
  addsd %❰AvxReg.xmm x❱, %❰AvxReg.xmm d❱
⸩

/-- `addsd %xmm{x}, %xmm{d}` puts the binary64 sum of the two low lanes in bits 63:0 of
`%xmm{d}`; bits 511:64 of `%zmm{d}`, every other vector register, the general-purpose registers,
the flags and memory are unchanged. -/
theorem addsdRegAt_correct (d x : RegMm) [WellFormedLayout (addsdRegAt d x)] :
    FragmentSpec (addsdRegAt d x) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 d).extractLsb' 0 64 =
          (X86Float.F64.add (.ofBits ((s.zmms.get512 d).extractLsb' 0 64))
            (.ofBits ((s.zmms.get512 x).extractLsb' 0 64))).toBits ∧
        (s'.zmms.get512 d).extractLsb' 64 448 = (s.zmms.get512 d).extractLsb' 64 448 ∧
        (∀ r', r' ≠ d → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  intro s _
  refine eventually_weaken _
    (fun st => st.pc = (addsdRegAt d x).toExecutable.addrOf (addsdRegAt d x).length ∧
      st.data = s.setAvxLegacyReg (.xmm d) ((s.zmms.get (.xmm d)).replaceLow
        (X86Float.F64.add (.ofBits ((s.zmms.get (.xmm d)).take 64))
          (.ofBits ((s.zmms.get (.xmm x)).take 64))).toBits)) _ _ ?_ ?_
  · rintro ⟨_, _⟩ ⟨hpc, rfl⟩
    simp only [MachineData.setAvxLegacyReg, setLegacyLow, get512_set512_self]
    refine ⟨hpc, ?_, legacyLow_hi _ _ (by decide), fun r' h => get512_set512_ne _ _ h, ?_⟩
    · rw [legacyLow_lo _ _ (by decide), take_get_xmm _ _ _ (by decide),
        take_get_xmm _ _ _ (by decide)]
    · simp
  change Eventually (step1 (addsdRegAt d x).toExecutable) _
    ⟨s, (addsdRegAt d x).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- `addss %xmm{x}, %xmm{d}`. -/
def addssRegAt (d x : RegMm) : Program := ⸨prog|
  addss %❰AvxReg.xmm x❱, %❰AvxReg.xmm d❱
⸩

/-- `addss %xmm{x}, %xmm{d}` puts the binary32 sum of the two low lanes in bits 31:0 of
`%xmm{d}`; bits 511:32 of `%zmm{d}` and everything else are unchanged. -/
theorem addssRegAt_correct (d x : RegMm) [WellFormedLayout (addssRegAt d x)] :
    FragmentSpec (addssRegAt d x) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 d).extractLsb' 0 32 =
          (X86Float.F32.add (.ofBits ((s.zmms.get512 d).extractLsb' 0 32))
            (.ofBits ((s.zmms.get512 x).extractLsb' 0 32))).toBits ∧
        (s'.zmms.get512 d).extractLsb' 32 480 = (s.zmms.get512 d).extractLsb' 32 480 ∧
        (∀ r', r' ≠ d → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  intro s _
  refine eventually_weaken _
    (fun st => st.pc = (addssRegAt d x).toExecutable.addrOf (addssRegAt d x).length ∧
      st.data = s.setAvxLegacyReg (.xmm d) ((s.zmms.get (.xmm d)).replaceLow
        (X86Float.F32.add (.ofBits ((s.zmms.get (.xmm d)).take 32))
          (.ofBits ((s.zmms.get (.xmm x)).take 32))).toBits)) _ _ ?_ ?_
  · rintro ⟨_, _⟩ ⟨hpc, rfl⟩
    simp only [MachineData.setAvxLegacyReg, setLegacyLow, get512_set512_self]
    refine ⟨hpc, ?_, legacyLow_hi _ _ (by decide), fun r' h => get512_set512_ne _ _ h, ?_⟩
    · rw [legacyLow_lo _ _ (by decide), take_get_xmm _ _ _ (by decide),
        take_get_xmm _ _ _ (by decide)]
    · simp
  change Eventually (step1 (addssRegAt d x).toExecutable) _
    ⟨s, (addssRegAt d x).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- `addsd .LC0(%rip), %xmm{d}` with the constant `c` in a one-entry pool. -/
def addsdPoolAt (d : RegMm) (c : Int64) : Program := ⸨prog|
start:
  addsd .LC0(%rip), %❰AvxReg.xmm d❱
  jmp done
.LC0:
  .quad ❰.int64 c❱
done:
⸩

/-- `addsd .LC0(%rip), %xmm{d}` puts the binary64 sum of the low lane of `%xmm{d}` and the pool
constant in bits 63:0 of `%xmm{d}`; bits 511:64 of `%zmm{d}` and everything else are unchanged.
The pool's bytes being in memory at the label's address is a hypothesis, as in
`ConstPool.constLoad_correct`. -/
theorem addsdPoolAt_correct (d : RegMm) (c : Int64)
    [WellFormedLayout (addsdPoolAt d c)] (R : DataMem → Prop) :
    FragmentSpec (addsdPoolAt d c)
      (fun s => let := (addsdPoolAt d c).toExecutable.labels
        s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (label! ".LC0").toBitVec) ⋆ R)
      (fun s s' =>
        (s'.zmms.get512 d).extractLsb' 0 64 =
          (X86Float.F64.add (.ofBits ((s.zmms.get512 d).extractLsb' 0 64)) (.ofBits c.toBitVec)).toBits ∧
        (s'.zmms.get512 d).extractLsb' 64 448 = (s.zmms.get512 d).extractLsb' 64 448 ∧
        (∀ r', r' ≠ d → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  intro s h_mem
  refine eventually_weaken _
    (fun st => st.pc = (addsdPoolAt d c).toExecutable.addrOf (addsdPoolAt d c).length ∧
      st.data = s.setAvxLegacyReg (.xmm d) ((s.zmms.get (.xmm d)).replaceLow
        (X86Float.F64.add (.ofBits ((s.zmms.get (.xmm d)).take 64)) (.ofBits c.toBitVec)).toBits)) _ _ ?_ ?_
  · rintro ⟨_, _⟩ ⟨hpc, rfl⟩
    simp only [MachineData.setAvxLegacyReg, setLegacyLow, get512_set512_self]
    refine ⟨hpc, ?_, legacyLow_hi _ _ (by decide), fun r' h => get512_set512_ne _ _ h, ?_⟩
    · rw [legacyLow_lo _ _ (by decide), take_get_xmm _ _ _ (by decide)]
    · simp
  have h_addr (X Y : Int64) :
      (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
        Y.toBitVec := by
    grind
  change Eventually (step1 (addsdPoolAt d c).toExecutable) _
    ⟨s, (addsdPoolAt d c).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only [AddressSize.address_size, Width.bits]
      rw [h_addr, ← Labels.label!_of_label?
        (label?_eq_some_addrOf (p := addsdPoolAt d c) (lbl := ".LC0") rfl)]
      exact h_mem
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rw [show c.toInt = c.toBitVec.toInt from rfl, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-! ## `cvttsd2si` -/

/-- `cvttsd2si %xmm0, %eax`. -/
def cvttsd2siXmm0Eax : Program := ⸨prog|
  cvttsd2si %xmm0, %eax
⸩

/-- `cvttsd2si %xmm0, %eax`: when the C conversion `(int32_t) d` of the double `d` in bits 63:0 of
`%xmm0` is defined, with value `n`, `%eax` holds `n` and bits 63:32 of `%rax` are zero. The other
general-purpose registers, the vector registers, the flags and memory are unchanged. -/
theorem cvttsd2siXmm0Eax_correct (n : Int32) [WellFormedLayout cvttsd2siXmm0Eax] :
    FragmentSpec cvttsd2siXmm0Eax
      (fun s => X86Float.C.Double.toInt32? (.ofBits ((s.zmms.get512 .mm0).extractLsb' 0 64)) = some n)
      (fun s s' =>
        (s'.regs.get64 .rax).extractLsb' 0 32 = n.toBitVec ∧
        (s'.regs.get64 .rax).extractLsb' 32 32 = 0 ∧
        (∀ r, r ≠ .rax → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  intro s h
  refine eventually_weaken _
    (fun st => st.pc = cvttsd2siXmm0Eax.toExecutable.addrOf cvttsd2siXmm0Eax.length ∧
      st.data = s.setReg (.low .rax .W32) n.toBitVec) _ _ ?_ ?_
  · rintro ⟨_, _⟩ ⟨hpc, rfl⟩
    refine ⟨hpc, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · ext i hi
      simp [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64, hi]
      omega
    · ext i hi
      simp [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64]
    · intro r hr
      cases r <;> first | exact absurd rfl hr | rfl
  rw [← take_get_xmm _ _ _ (by decide)] at h
  have hc := X86Float.C.Double.cvtt32_of_toInt32? h
  change Eventually (step1 cvttsd2siXmm0Eax.toExecutable) _
    ⟨s, cvttsd2siXmm0Eax.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  have hc' : (X86Float.F64.cvtt32 (.ofBits (BitVec.ofNat 64 (s.zmms.get (AvxReg.xmm .mm0)).toNat))).toBitVec =
      n.toBitVec := by
    rw [← hc, BitVec.ofNat_toNat]
    congr 1
  simp only [Width.cvttsd2si, hc']

/-! ## The public statements, over `%xmm0`–`%xmm15` -/

/-- `addsd %xmm{x}, %xmm{d}`, `d` and `x` in `%xmm0`–`%xmm15`. -/
def addsdReg (d x : LegacyXmm) : Program := addsdRegAt d.1 x.1

/-- `addsdReg` puts the binary64 sum of the two low lanes in bits 63:0 of `%xmm{d}`; bits
511:64 of `%zmm{d}`, every other vector register, the general-purpose registers, the flags and
memory are unchanged. -/
theorem addsdReg_correct (d x : LegacyXmm) [l : WellFormedLayout (addsdReg d x)] :
    FragmentSpec (addsdReg d x) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 d.1).extractLsb' 0 64 =
          (X86Float.F64.add (.ofBits ((s.zmms.get512 d.1).extractLsb' 0 64))
            (.ofBits ((s.zmms.get512 x.1).extractLsb' 0 64))).toBits ∧
        (s'.zmms.get512 d.1).extractLsb' 64 448 = (s.zmms.get512 d.1).extractLsb' 64 448 ∧
        (∀ r', r' ≠ d.1 → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) :=
  @addsdRegAt_correct d.1 x.1 l

/-- `addss %xmm{x}, %xmm{d}`, `d` and `x` in `%xmm0`–`%xmm15`. -/
def addssReg (d x : LegacyXmm) : Program := addssRegAt d.1 x.1

/-- `addssReg` puts the binary32 sum of the two low lanes in bits 31:0 of `%xmm{d}`; bits
511:32 of `%zmm{d}` and everything else are unchanged. -/
theorem addssReg_correct (d x : LegacyXmm) [l : WellFormedLayout (addssReg d x)] :
    FragmentSpec (addssReg d x) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 d.1).extractLsb' 0 32 =
          (X86Float.F32.add (.ofBits ((s.zmms.get512 d.1).extractLsb' 0 32))
            (.ofBits ((s.zmms.get512 x.1).extractLsb' 0 32))).toBits ∧
        (s'.zmms.get512 d.1).extractLsb' 32 480 = (s.zmms.get512 d.1).extractLsb' 32 480 ∧
        (∀ r', r' ≠ d.1 → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) :=
  @addssRegAt_correct d.1 x.1 l

/-- `addsd .LC0(%rip), %xmm{d}`, `d` in `%xmm0`–`%xmm15`, with the constant `c` in a one-entry
pool. -/
def addsdPool (d : LegacyXmm) (c : Int64) : Program := addsdPoolAt d.1 c

/-- `addsdPool` puts the binary64 sum of the low lane of `%xmm{d}` and the pool constant in bits
63:0 of `%xmm{d}`; bits 511:64 of `%zmm{d}` and everything else are unchanged. The pool's bytes
being in memory at the label's address is a hypothesis, as in `ConstPool.constLoad_correct`. -/
theorem addsdPool_correct (d : LegacyXmm) (c : Int64)
    [l : WellFormedLayout (addsdPool d c)] (R : DataMem → Prop) :
    FragmentSpec (addsdPool d c)
      (fun s => let := (addsdPool d c).toExecutable.labels
        s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (label! ".LC0").toBitVec) ⋆ R)
      (fun s s' =>
        (s'.zmms.get512 d.1).extractLsb' 0 64 =
          (X86Float.F64.add (.ofBits ((s.zmms.get512 d.1).extractLsb' 0 64)) (.ofBits c.toBitVec)).toBits ∧
        (s'.zmms.get512 d.1).extractLsb' 64 448 = (s.zmms.get512 d.1).extractLsb' 64 448 ∧
        (∀ r', r' ≠ d.1 → s'.zmms.get512 r' = s.zmms.get512 r') ∧
        s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) :=
  @addsdPoolAt_correct d.1 c l R

end X86Asm.Feasibility.Float
