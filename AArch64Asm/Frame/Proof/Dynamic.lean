/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Dynamic
public import AArch64Asm.Frame.Proof.Enter
import Kraken.SeparationTactics

/-!
# The AArch64 dynamic area: the contracts

The contracts of the dynamic-area code of `AArch64Asm.Frame.Dynamic` (milestone 21, step 21.4),
x86-64's `X86Asm.Frame.Dynamic` on AArch64. Every run is an aligned run (`alignedStep`): `sp` is
16-byte aligned before every instruction. `C` is the `sp` the code starts from, `N` the size
(`DynSize.value`), `D = dynBlock C N k` the block (`C − N` rounded down to `2^k`) and
`T = dynTarget C N k O = D − O` the new `sp`, below the padded outgoing area `O`.

* The arithmetic: `dynBlock_le` (`D + N ≤ C`), `dynBlock_gt` (less than `2^k` is wasted),
  `dynBlock_aligned` (`D` a multiple of `2^k`), `dynTarget_toNat` and `dynTarget_aligned`
  (`T` a multiple of 16 for `k ≥ 4` and `O` a multiple of 16); `dynMask_encodable` (every mask
  `-2^k`, `4 ≤ k ≤ 12`, is a logical immediate) and `pageMask_encodable` (`0xfff`).
* The flags: `subsE_sp_carry` (`subs x16, sp, xN, uxtx` sets the carry to `N ≤ sp`, so `b.lo`
  is taken exactly when `C − N` would wrap), `ls_subs` (`b.ls` after `cmp sp, x16`).
* The checks (`dynCheck_run`): either both hold and `x16 = T` at their end, or the run reaches
  the trap's `brk` (`dynTrap_brk`); `sp` and memory are unchanged either way, and no
  instruction of the checks writes `sp` at all (`dynCheck_noSp`).
* The probes (`dynProbeAddrs`): within the block (`dynProbeAddrs_within`), each at most a page
  below the one before, the first at most a page below `C` (`dynProbeAddrs_chain`), the last at
  `T` (`dynProbeAddrs_last`), none for a zero distance (`dynProbeAddrs_zero`).
* The descent (`dynDescent_run`): from `sp = C` and `x16 = T`, `sp` reaches `T`, probing each
  address of `dynProbeAddrs C (C − T)`, with only `x16`, `x17` and `sp` changed.
* **`dynAllocProg_spec`** (over `Reserve d C ⋆ F`, with the target in it; `dynAllocProg_run` at
  any index): `sp = T`, memory unchanged, only `x16`, `x17`, `sp` and NZCV changed
  (`OnlyChanges dynAllocClobbers`). **`dynAlloc_trap`**: if `N > C` or `O > D`, the run reaches
  the `brk` with `sp` unchanged. **`dynResult_spec`**: `dst := sp + O`. **`dynAlloc_spec`**:
  what `Frame.dynAlloc` builds (`dynAlloc_ok`) ends with `sp = T` and `dst = D`, only its
  clobbers changed.
* Marks: `mark_run` (the mark's cell holds `sp`), `release_run` (with the mark `v ≥ sp`,
  `sp := v`; else to the trap), **`release_trap`** (every mark value numerically below `sp`,
  aligned or not, traps with `sp` unchanged: a release never moves `sp` down; only those
  marks trap, LIFO liveness being a contract matter for step 21.5a), `mark_ok` and
  `release_ok` (what the builders build). **`mark_dynAlloc_release`**: a mark, an allocation
  and the release leave `sp` as it was and memory as it was but for the mark's cell
  (`storeInt` of the old `sp` there), `dst` holding the block.
* **`FrameInvD`**, the frame invariant with a dynamic area (`sp` anywhere aligned in the
  callees' reservation below `B`), `FrameInvS.toD` (the body starts with an empty dynamic area)
  and **`FrameInvD.dynAllocProg`** (the allocation keeps it, `sp` at the target, provided the
  target stays in the reservation).

The relation between a mark slot's `x29` offset (`Geometry.markFromFp`) and its address in the
body area, the ownership split of the live blocks, and the bodies and calls with a dynamic area
are step 21.5a's.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

open Emit (ins)

/-! ## One instruction -/

section

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

theorem getRegOrZr64_xz (rs : Reg64s) (r : XReg) :
    rs.getRegOrZr64 (xz r).base = (rs.getXReg r).toBitVec := by
  simp [xz, RegOrZr.base]

/-- `subs d, sp, m, uxtx`: `d := sp − m`, and the flags of the subtraction. -/
theorem subsSpX_interp (d m : XReg) (s : MachineData) {L : Kraken.Labels} {R : SymbolResolver}
    (q : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (P : MachineState → Prop) :
    (@Directive.interp L R (ins (.SUBS_e (xz d) spReg (extX m))) s q next jmp).All P =
      (next { s with
        regs := s.regs.setXReg d (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec),
        status := StatusFlags.subs (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec)
          s.regs.SP.toBitVec (s.regs.getXReg m).toBitVec }).All P := by
  rw [Emit.ins, extX, Interp.subs_ext]
  simp only [apply_extend_uxtx, getRegOrZr64_xz]
  simp [xz, spReg]

/-- **`subs` from an `sp` source sets the carry to "no borrow"** (`subs d, sp, m, uxtx`): `d`
gets `sp − m`, and the flags are those of the subtraction, whose carry is `m ≤ sp` unsigned and
whose zero flag is `m = sp`. So `b.lo` after it is taken exactly when `sp < m` (`cc_subs`). -/
theorem subsE_sp_carry (d m : XReg) (s : MachineData) :
    ∃ st : StatusFlags,
      st.c = decide ((s.regs.getXReg m).toNat ≤ s.regs.SP.toNat) ∧
      st.z = decide (s.regs.SP = s.regs.getXReg m) ∧
      ∀ {L : Kraken.Labels} {R : SymbolResolver} q (next : MachineData → Effects)
        (jmp : Int64 → MachineData → Effects) (P : MachineState → Prop),
        (@Directive.interp L R (ins (.SUBS_e (xz d) spReg (extX m))) s q next jmp).All P =
          (next { s with
            regs := s.regs.setXReg d (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec),
            status := st }).All P := by
  refine ⟨StatusFlags.subs (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec)
    s.regs.SP.toBitVec (s.regs.getXReg m).toBitVec, ?_, ?_, fun q next jmp P => ?_⟩
  · rw [subs_c]; rfl
  · rw [subs_z]
    simp only [decide_eq_decide]
    exact ⟨fun h => UInt64.toBitVec_inj.mp h, fun h => h ▸ rfl⟩
  · exact subsSpX_interp d m s q next jmp P

/-- `subs d, sp, m, uxtx`, as a run. -/
theorem subsSpX_run {d m : XReg} (hk : p[k]? = some (ins (.SUBS_e (xz d) spReg (extX m))))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg d (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec),
        status := StatusFlags.subs (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec)
          s.regs.SP.toBitVec (s.regs.getXReg m).toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => subsSpX_interp ..) h

/-- `cmp sp, m` (`subs xzr, sp, m, uxtx`): the flags of `sp − m`. -/
theorem cmpSpX_run {m : XReg}
    (hk : p[k]? = some (ins (.SUBS_e (.low .XZR .W64) spReg (extX m)))) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        status := StatusFlags.subs (s.regs.SP.toBitVec - (s.regs.getXReg m).toBitVec)
          s.regs.SP.toBitVec (s.regs.getXReg m).toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha (fun _ _ _ => ?_) h
  rw [extX, Interp.cmp_ext]
  simp only [apply_extend_uxtx, getRegOrZr64_xz]
  simp [spReg]

/-- `subs d, n, m, uxtx`. -/
theorem subsX_run {d n m : XReg} (hk : p[k]? = some (ins (.SUBS_e (xz d) (xs n) (extX m))))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg d ((s.regs.getXReg n).toBitVec - (s.regs.getXReg m).toBitVec),
        status := StatusFlags.subs ((s.regs.getXReg n).toBitVec - (s.regs.getXReg m).toBitVec)
          (s.regs.getXReg n).toBitVec (s.regs.getXReg m).toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha (fun _ _ _ => ?_) h
  rw [extX, Interp.subs_ext]
  simp only [apply_extend_uxtx, getRegOrZr64_xz]
  simp [xz, xs]

/-- `subs d, n, #c` (`c < 2^12`). -/
theorem subsImm_run {d n : XReg} {c : Nat} (hc : c < 2 ^ 12)
    (hk : p[k]? = some (ins (.SUBS_e (xz d) (xs n) (imm12 c)))) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg d ((s.regs.getXReg n).toBitVec - .ofNat 64 c),
        status := StatusFlags.subs ((s.regs.getXReg n).toBitVec - .ofNat 64 c)
          (s.regs.getXReg n).toBitVec (.ofNat 64 c) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha (fun _ _ _ => ?_) h
  have hv := immValue_imm12 hc false
  simp only [Bool.false_eq_true, ↓reduceIte] at hv
  rw [imm12, Interp.subs_imm]
  simp only [Bool.false_eq_true, ↓reduceIte, hv]
  simp [xz, xs]

/-- `and d, n, #c` (a logical immediate). -/
theorem andImm_run {d n : XReg} {c : Int64}
    (hk : p[k]? = some (ins (.AND_i (xs d) (xz n) (.int64 c)))) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg d ((s.regs.getXReg n).toBitVec &&& BitVec.ofInt 64 c.toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha (fun _ _ _ => ?_) h
  rw [Interp.and_imm]
  simp [xz, xs]

/-- `ubfm d, n, #12, #63` (`lsr d, n, #12`). -/
theorem lsr12_run {d n : XReg} (hk : p[k]? = some (ins (.UBFM (xz d) (xz n) 12 63)))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg d (evalUBFM (w := .W64) (s.regs.getXReg n).toBitVec 12 63) },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha (fun _ _ _ => ?_) h
  rw [Interp.ubfm]
  simp only [xz, getRegOrZr_low_reg, setRegOrZr_low_reg, BitVec.setWidth_eq]

/-- `b.cc lbl`, with `lbl` defined at `j`: to `j` if the condition holds, on otherwise. -/
theorem bcond_run {cc : CondCode} {lbl : Kraken.Label} {j : Nat}
    (hj : p[j]? = some (.label lbl))
    (hk : p[k]? = some (ins (.B_cond cc (.label lbl)))) (ha : SpAligned s)
    (htaken : cc.interp s.status = true → ARun R p post ⟨s, p.toExecutable.addrOf j⟩)
    (hnot : cc.interp s.status = false → ARun R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases hc : cc.interp s.status
  · refine alignedStep_at hk ha (fun _ _ _ => ?_) (hnot hc)
    rw [Interp.b_cond, hc]; rfl
  · refine .step _ (· = ⟨s, p.toExecutable.addrOf j⟩) ⟨ha, ?_⟩ (fun _ h' => h' ▸ htaken hc)
    rw [Step.step1_at R hk, Interp.b_cond, hc, label_target hj]
    rfl

/-- `cbz r, lbl`, with `lbl` defined at `j`: to `j` if `r = 0`, on otherwise. -/
theorem cbz_run {r : XReg} {lbl : Kraken.Label} {j : Nat} (hj : p[j]? = some (.label lbl))
    (hk : p[k]? = some (ins (.CBZ (xz r) (.label lbl)))) (ha : SpAligned s)
    (htaken : s.regs.getXReg r = 0 → ARun R p post ⟨s, p.toExecutable.addrOf j⟩)
    (hnot : s.regs.getXReg r ≠ 0 → ARun R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hv : s.regs.getRegOrZr (xz r) = (s.regs.getXReg r).toBitVec := by simp [xz]
  by_cases hz : s.regs.getXReg r = 0
  · refine .step _ (· = ⟨s, p.toExecutable.addrOf j⟩) ⟨ha, ?_⟩ (fun _ h' => h' ▸ htaken hz)
    rw [Step.step1_at R hk, Interp.cbz, hv, label_target hj, hz]
    rfl
  · refine alignedStep_at hk ha (fun _ _ _ => ?_) (hnot hz)
    have : (s.regs.getXReg r).toBitVec ≠ 0 := fun h => hz (UInt64.toBitVec_inj.mp h)
    rw [Interp.cbz, hv]
    simp only [this, ↓reduceIte]

end

/-! ## The arithmetic -/

/-- The size's value in the registers `rs`: the size register, or the constant. -/
def DynSize.value : DynSize → Reg64s → BitVec 64
  | .reg r, rs => (rs.getXReg r).toBitVec
  | .imm n, _ => .ofNat 64 n

/-- The alignment mask `-2^k`. -/
def dynMask (k : Nat) : BitVec 64 := -(BitVec.ofNat 64 (2 ^ k))

/-- **The block** of `N` bytes from `sp = C`: `C − N` rounded down to a multiple of `2^k`. -/
def dynBlock (C N : BitVec 64) (k : Nat) : BitVec 64 := (C - N) &&& dynMask k

/-- **The new `sp`**: the block less the padded outgoing area `O`. -/
def dynTarget (C N : BitVec 64) (k O : Nat) : BitVec 64 := dynBlock C N k - .ofNat 64 O

theorem dynBlock_toNat (C N : BitVec 64) {k : Nat} (hk : k < 64) :
    (dynBlock C N k).toNat = alignDown (C - N).toNat (2 ^ k) :=
  and_neg_pow _ hk

/-- **The block fits below `sp`**: `D + N ≤ C`, when `N ≤ C`. -/
theorem dynBlock_le (C N : BitVec 64) (k : Nat) (hN : N.toNat ≤ C.toNat) :
    (dynBlock C N k).toNat + N.toNat ≤ C.toNat := by
  have h1 : (dynBlock C N k).toNat ≤ (C - N).toNat := by
    rw [dynBlock, BitVec.toNat_and]; exact Nat.and_le_left
  have h2 : (C - N).toNat = C.toNat - N.toNat := by
    rw [BitVec.toNat_sub]; have := C.isLt; omega
  omega

/-- The block is less than `2^k` below `C − N`: the allocation wastes less than the alignment. -/
theorem dynBlock_gt (C N : BitVec 64) {k : Nat} (hk : k < 64) (hN : N.toNat ≤ C.toNat) :
    C.toNat < (dynBlock C N k).toNat + N.toNat + 2 ^ k := by
  rw [dynBlock_toNat C N hk, alignDown]
  have h2 : (C - N).toNat = C.toNat - N.toNat := by
    rw [BitVec.toNat_sub]; have := C.isLt; omega
  have := Nat.mod_lt (C - N).toNat (Nat.two_pow_pos k)
  have := Nat.mod_le (C - N).toNat (2 ^ k)
  omega

/-- **The block is aligned** to `2^k`. -/
theorem dynBlock_aligned (C N : BitVec 64) {k : Nat} (hk : k < 64) :
    (dynBlock C N k).toNat % 2 ^ k = 0 := by
  rw [dynBlock_toNat C N hk, alignDown]
  exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm

theorem dynTarget_toNat (C N : BitVec 64) (k O : Nat) (hA : O ≤ (dynBlock C N k).toNat) :
    (dynTarget C N k O).toNat = (dynBlock C N k).toNat - O := by
  have := (dynBlock C N k).isLt
  rw [dynTarget, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : O < 2 ^ 64)]
  omega

/-- **The new `sp` is 16-byte aligned**: the alignment is at least 16, and `O` a multiple of
16. The subtraction is modular, so this holds even when `O` exceeds the block address. -/
theorem dynTarget_aligned (C N : BitVec 64) {k O : Nat} (hk4 : 4 ≤ k) (hk : k < 64)
    (hO16 : O % 16 = 0) : (dynTarget C N k O).toNat % 16 = 0 := by
  have h := dynBlock_aligned C N hk
  have h16 : (dynBlock C N k).toNat % 16 = 0 := by
    have : 2 ^ k = 2 ^ (k - 4) * 16 := by
      rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_add]; congr 1; omega
    rw [this] at h
    have h' := Nat.mod_mul_left_mod (dynBlock C N k).toNat (2 ^ (k - 4)) 16
    rw [h] at h'
    omega
  exact aligned_sub h16 hO16

/-- The mask operand of `and x16, x16, #-2^k`, as Kraken reads it. -/
theorem dynMask_operand (k : Nat) : BitVec.ofInt 64 (-(Int64.ofNat (2 ^ k))).toInt = dynMask k :=
  ofInt_neg_pow k

/-- **Every alignment mask `dynAlloc` uses is a logical immediate**: `-2^k` for `4 ≤ k ≤ 12`
(`FrameConfig.realignMask k` is its value). -/
theorem dynMask_encodable {k : Nat} (h1 : 4 ≤ k) (h2 : k ≤ 12) :
    (dynMask k).toNat = FrameConfig.realignMask k ∧
    ∃ b, Encode.encodeBitMask .W64 (FrameConfig.realignMask k) = some b ∧
      Encode.decodeBitMask .W64 b = some (FrameConfig.realignMask k) := by
  have hs : ∀ k, k < 13 → 4 ≤ k →
      (Encode.encodeBitMask .W64 (FrameConfig.realignMask k)).isSome = true := by
    unfold FrameConfig.realignMask; decide
  refine ⟨?_, ?_⟩
  · have : 0 < 2 ^ k := Nat.two_pow_pos k
    have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [dynMask, FrameConfig.realignMask, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  · have h := hs k (by omega) h1
    cases he : Encode.encodeBitMask .W64 (FrameConfig.realignMask k) with
    | none => rw [he] at h; cases h
    | some b => exact ⟨b, rfl, Encode.decodeBitMask_encodeBitMask he⟩

/-- `0xfff`, the descent's page-offset mask, is a logical immediate. -/
theorem pageMask_encodable :
    ∃ b, Encode.encodeBitMask .W64 4095 = some b ∧ Encode.decodeBitMask .W64 b = some 4095 := by
  cases he : Encode.encodeBitMask .W64 4095 with
  | none => exact absurd he (by decide)
  | some b => exact ⟨b, rfl, Encode.decodeBitMask_encodeBitMask he⟩

/-- `lsr x, #12` (`ubfm x, #12, #63`): the pages. -/
theorem ubfm_lsr12 (v : BitVec 64) :
    (evalUBFM (w := .W64) v 12 63).toNat = v.toNat / 4096 := by
  simp only [evalUBFM]
  simp [BitVec.take, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have := v.isLt
  omega

/-- `and x, #0xfff`: the rest. -/
theorem and4095 (v : BitVec 64) :
    (v &&& BitVec.ofInt 64 (Int64.ofNat 4095).toInt).toNat = v.toNat % 4096 := by
  have : BitVec.ofInt 64 (Int64.ofNat 4095).toInt = BitVec.ofNat 64 (2 ^ 12 - 1) := by decide
  rw [this, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ 12 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod]


/-! ## What the code keeps -/

/-- **From `s₀` to `s` only the clobbers `c` change**: `s` is `s₀` outside `c`, with the same
memory (known and UNKNOWN bytes). -/
def OnlyChanges (c : Clobbers) (s₀ s : MachineData) : Prop := memory s = memory s₀ ∧ c.Agree s₀ s

namespace OnlyChanges

variable {c : Clobbers} {s₀ s s' : MachineData}

theorem refl (c : Clobbers) (s : MachineData) : OnlyChanges c s s := ⟨rfl, Clobbers.Agree.refl c s⟩

theorem trans (h₁ : OnlyChanges c s₀ s) (h₂ : OnlyChanges c s s') : OnlyChanges c s₀ s' := by
  obtain ⟨m₁, g₁, p₁, f₁, e₁, u₁, a₁, t₁⟩ := h₁
  obtain ⟨m₂, g₂, p₂, f₂, e₂, u₂, a₂, t₂⟩ := h₂
  exact ⟨m₂.trans m₁, fun r hr => (g₂ r hr).trans (g₁ r hr), fun h => (p₂ h).trans (p₁ h),
    fun h => (f₂ h).trans (f₁ h), fun h => (e₂ h).trans (e₁ h), fun h => (u₂ h).trans (u₁ h),
    a₂.trans a₁, t₂.trans t₁⟩

theorem mono {c' : Clobbers} (hs : c.Sub c') (h : OnlyChanges c s₀ s) : OnlyChanges c' s₀ s :=
  ⟨h.1, h.2.mono hs⟩

theorem setXReg {r : XReg} (h : OnlyChanges c s₀ s) (hr : r ∈ c.xregs) (v : BitVec 64) :
    OnlyChanges c s₀ { s with regs := s.regs.setXReg r v } :=
  ⟨h.1, h.2.setXReg hr v⟩

theorem status (h : OnlyChanges c s₀ s) (hc : c.nzcv = true) (f : StatusFlags) :
    OnlyChanges c s₀ { s with status := f } :=
  ⟨h.1, h.2.status hc f⟩

theorem setSp (h : OnlyChanges c s₀ s) (hc : c.sp = true) (v : UInt64) :
    OnlyChanges c s₀ { s with regs := { s.regs with SP := v } } := by
  obtain ⟨m, g, p, f, e, u, a, t⟩ := h
  exact ⟨m, fun r hr => by rw [← g r hr]; simp, fun h => absurd hc (by simp [h]), f, e, u, a, t⟩

theorem sp_eq (h : OnlyChanges c s₀ s) (hc : c.sp = false) : s.regs.SP = s₀.regs.SP := h.2.2.1 hc

theorem dmem_eq (h : OnlyChanges c s₀ s) : s.dmem = s₀.dmem := dmem_of_memory h.1

theorem xreg_eq (h : OnlyChanges c s₀ s) {r : XReg} (hr : r ∉ c.xregs) :
    s.regs.getXReg r = s₀.regs.getXReg r := h.2.1 r hr

end OnlyChanges

/-- What the checks change: `x16`, `x17` and NZCV. -/
def dynCheckClobbers : Clobbers := { xregs := [.X16, .X17], nzcv := true }

/-- What the descent changes: `x16`, `x17` and `sp`. -/
def dynDescentClobbers : Clobbers := { xregs := [.X16, .X17], sp := true }

/-- What the allocation sequence changes: `x16`, `x17`, `sp` and NZCV. -/
def dynAllocClobbers : Clobbers := { xregs := [.X16, .X17], sp := true, nzcv := true }

/-! ## The checks -/

section

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

theorem arun_idx {st : MachineData} {j j' : Nat}
    (h : ARun R p post ⟨st, p.toExecutable.addrOf j⟩) (e : j = j') :
    ARun R p post ⟨st, p.toExecutable.addrOf j'⟩ :=
  e ▸ h

omit [WellFormedLayout p] in
theorem CodeAt.idx {c : Code} {k' : Nat} (h : CodeAt p k c) (e : k = k') : CodeAt p k' c :=
  e ▸ h

theorem spAligned_setXReg {s : MachineData} (ha : SpAligned s) (r : XReg) (v : BitVec 64) :
    SpAligned { s with regs := s.regs.setXReg r v } := by
  simpa [SpAligned] using ha

/-- The size's preparation: a constant put in `x17`. -/
theorem prep_run {size : DynSize} (hc : CodeAt p k size.prep) (ha : SpAligned s)
    (h : ∀ s', OnlyChanges { xregs := [.X17] } s s' → SpAligned s' →
      (s'.regs.getXReg size.src).toBitVec = size.value s.regs →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + size.prep.length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases size with
  | reg r => exact h s (OnlyChanges.refl _ s) ha rfl
  | imm n =>
    refine movInto_run hc ha ?_
    refine h _ ((OnlyChanges.refl _ s).setXReg (by simp) _) (spAligned_setXReg ha _ _) ?_
    simp [DynSize.src, DynSize.value]

/-- `subsOut O`: `x16 := x16 − O`, with the flags of the subtraction. -/
theorem subsOut_run {O : Nat} (hc : CodeAt p k (subsOut O)) (ha : SpAligned s)
    (h : ∀ s', OnlyChanges dynCheckClobbers s s' → SpAligned s' →
      (s'.regs.getXReg .X16).toBitVec = (s.regs.getXReg .X16).toBitVec - .ofNat 64 O →
      s'.status = StatusFlags.subs ((s.regs.getXReg .X16).toBitVec - .ofNat 64 O)
        (s.regs.getXReg .X16).toBitVec (.ofNat 64 O) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (subsOut O).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold subsOut at hc h
  split at hc
  · rename_i hlt
    simp only [hlt, ↓reduceIte, List.length_singleton] at h
    refine subsImm_run hlt (CodeAt.head hc) ha ?_
    refine h _ (((OnlyChanges.refl _ s).setXReg (r := .X16) (by simp [dynCheckClobbers])
      _).status rfl _) (by simpa [SpAligned] using ha) (by simp) rfl
  · rename_i hlt
    simp only [hlt, ↓reduceIte, List.length_append, List.length_singleton] at h
    refine movInto_run (CodeAt.left hc) ha ?_
    have hc' := CodeAt.head (CodeAt.right hc)
    refine subsX_run hc' (spAligned_setXReg ha _ _) ?_
    have h17 : ((s.regs.setXReg .X17 (.ofNat 64 O)).getXReg .X17).toBitVec = .ofNat 64 O := by
      simp
    have h16 : (s.regs.setXReg .X17 (.ofNat 64 O)).getXReg .X16 = s.regs.getXReg .X16 := by
      simp
    simp only [h17, h16]
    rw [Nat.add_assoc]
    refine h _ ((((OnlyChanges.refl _ s).setXReg (r := .X17) (by simp [dynCheckClobbers])
      (.ofNat 64 O)).setXReg (r := .X16) (by simp [dynCheckClobbers])
      ((s.regs.getXReg .X16).toBitVec - .ofNat 64 O)).status rfl _) ?_ ?_ ?_
    · simpa [SpAligned] using ha
    · simp
    · rfl

theorem dynCheck_length (size : DynSize) (kk O : Nat) (lbl : String) :
    (dynCheck size kk O lbl).length = size.prep.length + 3 + (subsOut O).length + 4 := by
  simp [dynCheck]; omega

/-- **The checks' run** from `sp = C` with size `N = size.value`: with `N ≤ C` and `O ≤ D`
(`D = dynBlock C N kk`), on to the end with `x16 = T = dynTarget C N kk O`; otherwise to the
trap's `brk` (at `dynTrapIdx size O`). Either way only `x16`, `x17` and NZCV changed: in
particular `sp` is unchanged. -/
theorem dynCheck_run {size : DynSize} {kk O : Nat} {lbl : String} (hO : O < 2 ^ 64)
    (hc : CodeAt p k (dynCheck size kk O lbl)) (ha : SpAligned s)
    (hok : ∀ s', OnlyChanges dynCheckClobbers s s' →
      (size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat →
      O ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) kk).toNat →
      (s'.regs.getXReg .X16).toBitVec = dynTarget s.regs.SP.toBitVec (size.value s.regs) kk O →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (dynCheck size kk O lbl).length)⟩)
    (htrap : ∀ s', OnlyChanges dynCheckClobbers s s' →
      ¬ ((size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat ∧
        O ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) kk).toNat) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + dynTrapIdx size O)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  generalize hC : s.regs.SP.toBitVec = C at hok htrap
  generalize hN : size.value s.regs = N at hok htrap
  rw [dynCheck_length] at hok
  unfold dynTrapIdx at htrap
  unfold dynCheck at hc
  have hc0 := CodeAt.left (CodeAt.left (CodeAt.left hc))
  have hc1 := CodeAt.right (CodeAt.left (CodeAt.left hc))
  have hc2 : CodeAt p (k + size.prep.length + 3) (subsOut O) :=
    (CodeAt.right (CodeAt.left hc)).idx (by simp; omega)
  have hc3 : CodeAt p (k + size.prep.length + 3 + (subsOut O).length)
      [ins (.B_cond .CS (.label (dynOk lbl))), .label (dynTrap lbl), trapInstr,
        .label (dynOk lbl)] :=
    (CodeAt.right hc).idx (by simp; omega)
  have hT := CodeAt.head (CodeAt.tail hc3)
  have hOk := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail hc3)))
  refine prep_run hc0 ha fun s1 hk1 ha1 hv1 => ?_
  have hsp1 : s1.regs.SP = s.regs.SP := hk1.sp_eq rfl
  have hk1' : OnlyChanges dynCheckClobbers s s1 :=
    hk1.mono (by simp [Clobbers.Sub, dynCheckClobbers])
  refine subsSpX_run (CodeAt.head hc1) ha1 ?_
  rw [hv1, hsp1, hC, hN]
  have hk2 := (hk1'.setXReg (r := .X16) (by simp [dynCheckClobbers]) (C - N)).status rfl
    (StatusFlags.subs (C - N) C N)
  have ha2 : SpAligned { s1 with
      regs := s1.regs.setXReg .X16 (C - N)
      status := StatusFlags.subs (C - N) C N } := by simpa [SpAligned] using ha1
  refine bcond_run hT (CodeAt.head (CodeAt.tail hc1)) ha2 (fun hcc => ?_) (fun hcc => ?_)
  · -- `N > C`: the trap
    simp only [cc_subs, decide_eq_true_eq] at hcc
    rw [← addrOf_label_succ hT]
    exact arun_idx (htrap _ hk2 (fun h => by omega)) (by omega)
  simp only [cc_subs, decide_eq_false_iff_not, Nat.not_lt] at hcc
  refine andImm_run (CodeAt.head (CodeAt.tail (CodeAt.tail hc1))) ha2 ?_
  have hk3 := hk2.setXReg (r := .X16) (by simp [dynCheckClobbers])
    ((C - N) &&& BitVec.ofInt 64 (-(Int64.ofNat (2 ^ kk))).toInt)
  refine subsOut_run hc2 (by simpa [SpAligned] using ha2) fun s4 hk4 ha4 hx4 hf4 => ?_
  have hk4' := hk3.trans hk4
  simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec, dynMask_operand] at hx4 hf4
  rw [← dynBlock] at hx4 hf4
  have hst : s4.status = StatusFlags.subs (dynBlock C N kk - .ofNat 64 O) (dynBlock C N kk)
      (.ofNat 64 O) := hf4
  refine bcond_run hOk (CodeAt.head hc3) ha4 (fun hcc' => ?_) (fun hcc' => ?_)
  · rw [hst, cs_subs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO, decide_eq_true_eq] at hcc'
    rw [← addrOf_label_succ hOk]
    exact arun_idx (hok s4 hk4' hcc hcc' (by rw [hx4]; rfl)) (by omega)
  · rw [hst, cs_subs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO, decide_eq_false_iff_not] at hcc'
    rw [← addrOf_label_succ hT]
    exact arun_idx (htrap s4 hk4' (fun h => hcc' h.2)) (by omega)

end

/-! ## The probes -/

theorem mem_dynProbeAddrs_page {C R i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ R / 4096) :
    C - 4096 * i ∈ dynProbeAddrs C R := by
  simp only [dynProbeAddrs, List.mem_append, List.mem_map, List.mem_range]
  exact .inl ⟨i - 1, by omega, by congr 2; omega⟩

theorem mem_dynProbeAddrs_last {C R : Nat} (h : R % 4096 ≠ 0) : C - R ∈ dynProbeAddrs C R := by
  simp [dynProbeAddrs, h]

/-- **A zero distance probes nothing.** -/
theorem dynProbeAddrs_zero (C : Nat) : dynProbeAddrs C 0 = [] := rfl

/-- **The probes are in the block**: each in `[C − R, C − 8]`, so a descent of `R ≤ C` bytes
reads only what it allocates. -/
theorem dynProbeAddrs_within {C R : Nat} (hR : R ≤ C) (h16 : R % 16 = 0) :
    ∀ a ∈ dynProbeAddrs C R, C - R ≤ a ∧ a + 8 ≤ C := by
  intro a ha
  simp only [dynProbeAddrs, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ha
  · have : 4096 * (i + 1) ≤ R := by
      have := Nat.div_mul_le_self R 4096
      have : (i + 1) * 4096 ≤ R / 4096 * 4096 := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · split at ha
    · simp at ha
    · simp only [List.mem_singleton] at ha
      subst ha
      omega

theorem dynProbeAddrs_length (C R : Nat) :
    (dynProbeAddrs C R).length = R / 4096 + (if R % 4096 = 0 then 0 else 1) := by
  unfold dynProbeAddrs; split <;> simp

/-- The probe at index `i`: `C − min (4096 (i + 1)) R`. -/
theorem dynProbeAddrs_getElem {C R i : Nat} (h : i < (dynProbeAddrs C R).length) :
    (dynProbeAddrs C R)[i] = C - min (4096 * (i + 1)) R := by
  have hl := dynProbeAddrs_length C R
  have hq : 4096 * (R / 4096) + R % 4096 = R := Nat.div_add_mod R 4096
  simp only [dynProbeAddrs, List.getElem_append, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  split
  · rename_i hi; congr 1; omega
  · rename_i hi
    split
    · rename_i hz; simp only [hz, ↓reduceIte] at hl; omega
    · rename_i hz
      simp only [hz, ↓reduceIte] at hl
      simp only [List.getElem_singleton]
      congr 1; omega

/-- **The probes are at most a page apart**, starting from `C`: each is below the one before (or
`C`), by at most 4096 bytes. -/
theorem dynProbeAddrs_chain {C R : Nat} (hR : R ≤ C) :
    ∀ i (h : i + 1 < (C :: dynProbeAddrs C R).length),
      (C :: dynProbeAddrs C R)[i + 1] < (C :: dynProbeAddrs C R)[i] ∧
      (C :: dynProbeAddrs C R)[i] - (C :: dynProbeAddrs C R)[i + 1] ≤ 4096 := by
  intro i h
  have hl := dynProbeAddrs_length C R
  have hq : 4096 * (R / 4096) + R % 4096 = R := Nat.div_add_mod R 4096
  have hr : R % 4096 < 4096 := Nat.mod_lt _ (by decide)
  simp only [List.length_cons] at h
  rw [List.getElem_cons_succ, dynProbeAddrs_getElem]
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero]
    split at hl <;> omega
  | succ i =>
    rw [List.getElem_cons_succ, dynProbeAddrs_getElem]
    split at hl <;> omega

/-- **The last probe is at the target**, `C − R`, for a nonzero distance. -/
theorem dynProbeAddrs_last {C R : Nat} (h : R ≠ 0) :
    (dynProbeAddrs C R).getLast? = some (C - R) := by
  have hl := dynProbeAddrs_length C R
  have hq : 4096 * (R / 4096) + R % 4096 = R := Nat.div_add_mod R 4096
  have hpos : 0 < (dynProbeAddrs C R).length := by split at hl <;> omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), dynProbeAddrs_getElem]
  congr 2
  split at hl <;> omega

/-! ## The descent -/

theorem OnlyChanges.of_regsOut {c : Clobbers} {s₀ s s' : MachineData} {sp' : BitVec 64}
    {x : XReg → UInt64} (h : OnlyChanges c s₀ s) (ho : RegsOut s sp' x s')
    (hx : ∀ r, r ∉ c.xregs → x r = s.regs.getXReg r) (hsp : c.sp = true) : OnlyChanges c s₀ s' := by
  obtain ⟨hm, g, -, f, e, u, a, t⟩ := h
  obtain ⟨hm', hst, hpa, htp, hex, -, hxr⟩ := ho
  refine ⟨hm'.trans hm, fun r hr => ?_, fun h => absurd hsp (by simp [h]), fun h => ?_,
    fun h => ?_, fun h => ?_, hpa.trans a, htp.trans t⟩
  · rw [hxr, hx r hr, g r hr]
  · rw [hst, f h]
  · rw [hex, e h]
  · rw [unknownMem_of_memory hm', u h]

theorem ofNat_toNat_sub {C : BitVec 64} {n : Nat} (h : n ≤ C.toNat) :
    BitVec.ofNat 64 (C.toNat - n) = C - .ofNat 64 n := by
  have := C.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- The descent's tail: from the label `dynRest lbl`, the rest of the distance (`x17`). -/
abbrev dynRestCode (lbl : String) : Code :=
  [.label (dynRest lbl), ins (.CBZ (xz .X17) (.label (dynDone lbl))),
   ins (.SUB_e spReg spReg (extX .X17)), probeInstr, .label (dynDone lbl)]

theorem dynDescent_eq (lbl : String) :
    dynDescent lbl = [ins (.SUB_e (xs .X17) spReg x16uxtx), ins (.UBFM (xz .X16) (xz .X17) 12 63),
      ins (.AND_i (xs .X17) (xz .X17) (.int64 (.ofNat 4095))),
      ins (.CBZ (xz .X16) (.label (dynRest lbl)))] ++ loopBody (dynLoopLabel lbl) ++
      dynRestCode lbl := rfl

theorem dynDescent_length (lbl : String) : (dynDescent lbl).length = 14 := rfl

section

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- **The rest of the distance**, `r = x17` (a multiple of 16): nothing for `r = 0`, else
`sp := sp − r` and a probe there. -/
theorem dynRest_run {lbl : String} {r : Nat} (hc : CodeAt p k (dynRestCode lbl))
    (ha : SpAligned s) (hr64 : r < 2 ^ 64) (hr16 : r % 16 = 0)
    (hx : (s.regs.getXReg .X17).toBitVec = .ofNat 64 r)
    (hread : r ≠ 0 → Readable s.dmem (s.regs.SP.toBitVec - .ofNat 64 r))
    (h : ∀ s', OnlyChanges dynDescentClobbers s s' → SpAligned s' →
      s'.regs.SP.toBitVec = s.regs.SP.toBitVec - .ofNat 64 r →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + 5)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have h0 := CodeAt.head hc
  have h1 := CodeAt.head (CodeAt.tail hc)
  have h2 := CodeAt.head (CodeAt.tail (CodeAt.tail hc))
  have h3 := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail hc)))
  have h4 := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail (CodeAt.tail hc))))
  rw [← addrOf_label_succ h0]
  refine cbz_run h4 h1 ha (fun hz => ?_) (fun hnz => ?_)
  · have hr0 : r = 0 := by
      have := congrArg BitVec.toNat (hx.symm.trans (congrArg UInt64.toBitVec hz))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64] at this
      simpa using this
    subst hr0
    rw [← addrOf_label_succ h4]
    exact h s (OnlyChanges.refl _ s) ha (by simp)
  · have hr0 : r ≠ 0 := fun h0 => hnz (UInt64.toBitVec_inj.mp (by rw [hx, h0]; rfl))
    have ha' : (s.regs.SP.toBitVec - .ofNat 64 r).toNat % 16 = 0 := aligned_sub ha hr16
    refine subUxtx_run (d := spReg) (src := spReg) (m := .X17) h2 ha ?_
    simp only [spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, hx, BitVec.setWidth_eq]
    refine probe_run h3 (by simpa [SpAligned] using ha') (by simpa using hread hr0) ?_
    rw [← addrOf_label_succ h4]
    exact h _ ((OnlyChanges.refl _ s).setSp rfl _) (by simpa [SpAligned] using ha') (by simp)

/-- **The descent's run** from `sp = C` with `x16 = T` (`T ≤ C`, `T` a multiple of 16): `sp`
down to `T` a page at a time, then the rest, probing at `dynProbeAddrs C (C − T)` (each
readable); only `x16`, `x17` and `sp` change. -/
theorem dynDescent_run {lbl : String} {T : BitVec 64} (hc : CodeAt p k (dynDescent lbl))
    (ha : SpAligned s) (hx : (s.regs.getXReg .X16).toBitVec = T)
    (hT : T.toNat ≤ s.regs.SP.toBitVec.toNat) (hT16 : T.toNat % 16 = 0)
    (hr : ∀ a ∈ dynProbeAddrs s.regs.SP.toBitVec.toNat (s.regs.SP.toBitVec.toNat - T.toNat),
      Readable s.dmem (.ofNat 64 a))
    (h : ∀ s', OnlyChanges dynDescentClobbers s s' → SpAligned s' → s'.regs.SP.toBitVec = T →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (dynDescent lbl).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  generalize hC : s.regs.SP.toBitVec = C at hT hr
  rw [dynDescent_length] at h
  rw [dynDescent_eq] at hc
  have hc0 := CodeAt.left (CodeAt.left hc)
  have hc4 : CodeAt p (k + 4) (loopBody (dynLoopLabel lbl)) :=
    (CodeAt.right (CodeAt.left hc)).idx (by simp)
  have hc9 : CodeAt p (k + 9) (dynRestCode lbl) := (CodeAt.right hc).idx (by simp)
  have hRest := CodeAt.head hc9
  have hCl := C.isLt
  have hTl := T.isLt
  have hC16 : C.toNat % 16 = 0 := by rw [← hC]; exact ha
  obtain ⟨Rn, hRn⟩ : ∃ Rn, Rn = C.toNat - T.toNat := ⟨_, rfl⟩
  rw [← hRn] at hr
  have hdiv : 4096 * (Rn / 4096) + Rn % 4096 = Rn := Nat.div_add_mod Rn 4096
  have hmod : Rn % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hR16 : Rn % 16 = 0 := by omega
  -- `x17 := C − T`, `x16 := q`, `x17 := r`
  refine subX16_run (d := xs .X17) (src := spReg) (CodeAt.head hc0) ha ?_
  simp only [xs, spReg, setRegOrSp_low_reg, getRegOrSp_low_sp, hC, hx, BitVec.setWidth_eq]
  have ha1 := spAligned_setXReg ha .X17 (C - T)
  refine lsr12_run (CodeAt.head (CodeAt.tail hc0)) ha1 ?_
  simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec]
  have ha2 := spAligned_setXReg ha1 .X16 (evalUBFM (w := .W64) (C - T) 12 63)
  refine andImm_run (CodeAt.head (CodeAt.tail (CodeAt.tail hc0))) ha2 ?_
  simp only [getXReg_setXReg, reduceCtorEq, ↓reduceIte, UInt64.toBitVec_ofBitVec]
  have hCT : (C - T).toNat = Rn := by
    rw [BitVec.toNat_sub]; omega
  obtain ⟨v16, hv16⟩ : ∃ v, v = evalUBFM (w := .W64) (C - T) 12 63 := ⟨_, rfl⟩
  obtain ⟨v17, hv17⟩ : ∃ v, v = (C - T) &&& BitVec.ofInt 64 (Int64.ofNat 4095).toInt :=
    ⟨_, rfl⟩
  rw [← hv16, ← hv17]
  show ARun R p post
    ⟨{ s with regs := ((s.regs.setXReg .X17 (C - T)).setXReg .X16 v16).setXReg .X17 v17 }, _⟩
  generalize hs3 : ({ s with
    regs := ((s.regs.setXReg .X17 (C - T)).setXReg .X16 v16).setXReg .X17 v17 } :
      MachineData) = s3
  have ha3 : SpAligned s3 := by rw [← hs3]; simpa [SpAligned] using ha
  have hk3 : OnlyChanges dynDescentClobbers s s3 := by
    rw [← hs3]
    exact (((OnlyChanges.refl _ s).setXReg (r := .X17) (by simp [dynDescentClobbers]) _).setXReg
      (r := .X16) (by simp [dynDescentClobbers]) _).setXReg (r := .X17)
      (by simp [dynDescentClobbers]) _
  have hsp3 : s3.regs.SP.toBitVec = C := by rw [← hs3, ← hC]; simp
  have hd3 : s3.dmem = s.dmem := by rw [← hs3]
  have hx16 : (s3.regs.getXReg .X16).toBitVec.toNat = Rn / 4096 := by
    rw [← hs3]
    simp only [getXReg_setXReg, reduceCtorEq, ↓reduceIte, UInt64.toBitVec_ofBitVec]
    rw [hv16, ubfm_lsr12, hCT]
  have hx17 : (s3.regs.getXReg .X17).toBitVec = .ofNat 64 (Rn % 4096) := by
    rw [← hs3]
    apply BitVec.eq_of_toNat_eq
    simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec, hv17, and4095, hCT,
      BitVec.toNat_ofNat]
    omega
  -- the rest, from the loop's exit (or with no pages)
  have rest : ∀ s4, OnlyChanges dynDescentClobbers s s4 → SpAligned s4 → s4.dmem = s.dmem →
      s4.regs.SP.toBitVec = C - .ofNat 64 (4096 * (Rn / 4096)) →
      (s4.regs.getXReg .X17).toBitVec = .ofNat 64 (Rn % 4096) →
      ARun R p post ⟨s4, p.toExecutable.addrOf (k + 9)⟩ := by
    intro s4 hk4 ha4 hd4 hsp4 hx4
    refine dynRest_run hc9 ha4 (by omega) (by omega) hx4 (fun hr0 => ?_) fun s5 hk5 ha5 hsp5 => ?_
    · rw [hd4, hsp4]
      have := hr _ (mem_dynProbeAddrs_last (C := C.toNat) hr0)
      rwa [show C - BitVec.ofNat 64 (4096 * (Rn / 4096)) - BitVec.ofNat 64 (Rn % 4096) =
        BitVec.ofNat 64 (C.toNat - Rn) by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega]
    · refine arun_idx (h s5 (hk4.trans hk5) ha5 ?_) (by omega)
      rw [hsp5, hsp4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  refine cbz_run hRest (CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail hc0)))) ha3
    (fun hz => ?_) (fun hnz => ?_)
  · have hq : Rn / 4096 = 0 := by rw [← hx16, hz]; rfl
    exact rest s3 hk3 ha3 hd3 (by rw [hsp3, hq]; simp) hx17
  · have hq : 0 < Rn / 4096 := by
      rcases Nat.eq_zero_or_pos (Rn / 4096) with h0 | h0
      · exact absurd (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by rw [hx16, h0]; rfl)))
          hnz
      · exact h0
    have hxq : s3.regs.getXReg .X16 = .ofNat (Rn / 4096) := by
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      rw [hx16, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine loopIter_run hc4 (Rn / 4096) s3 hq (by omega) ha3 hxq (fun i hi1 hi2 => ?_)
      fun s4 hs4 => ?_
    · rw [hd3, hsp3, ← ofNat_toNat_sub (by omega)]
      exact hr _ (mem_dynProbeAddrs_page hi1 hi2)
    · refine arun_idx (rest s4 (hk3.of_regsOut hs4 (fun r hr => ?_) rfl)
        (hs4.aligned ?_) ((dmem_of_memory hs4.1).trans hd3) (by rw [hs4.2.2.2.2.2.1, hsp3])
        (by rw [hs4.2.2.2.2.2.2]; simpa using hx17)) (by omega)
      · have : r ≠ .X16 := fun h => hr (by simp [h, dynDescentClobbers])
        simp [this]
      · rw [hsp3]
        exact aligned_sub hC16 (by omega)

end

/-! ## The allocation -/

section

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

theorem dynAllocProg_length (size : DynSize) (kk O : Nat) (lbl : String) :
    (dynAllocProg size kk O lbl).length = (dynCheck size kk O lbl).length + 14 := by
  simp [dynAllocProg, dynDescent_length]

/-- **The allocation sequence's run** from `sp = C` with size `N`, when neither check fails
(`N ≤ C`, `O ≤ D`): with the 8 bytes at each probe address readable, it ends with
`sp = T = dynTarget C N kk O`, memory unchanged, and only `x16`, `x17`, `sp` and NZCV changed. -/
theorem dynAllocProg_run {size : DynSize} {kk O : Nat} {lbl : String} (hkk4 : 4 ≤ kk)
    (hkk : kk < 64) (hO16 : O % 16 = 0)
    (hc : CodeAt p k (dynAllocProg size kk O lbl)) (ha : SpAligned s)
    (hN : (size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat)
    (hA : O ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) kk).toNat)
    (hr : ∀ a ∈ dynProbeAddrs s.regs.SP.toBitVec.toNat (s.regs.SP.toBitVec.toNat -
        (dynTarget s.regs.SP.toBitVec (size.value s.regs) kk O).toNat),
      Readable s.dmem (.ofNat 64 a))
    (h : ∀ s', OnlyChanges dynAllocClobbers s s' → SpAligned s' →
      s'.regs.SP.toBitVec = dynTarget s.regs.SP.toBitVec (size.value s.regs) kk O →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (dynAllocProg size kk O lbl).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  generalize hC : s.regs.SP.toBitVec = C at hN hA hr h
  generalize hNv : size.value s.regs = N at hN hA hr h
  have hT := dynTarget_toNat C N kk O hA
  have hBl := dynBlock_le C N kk hN
  have hT16 := dynTarget_aligned C N hkk4 hkk hO16
  have hO : O < 2 ^ 64 := by have := (dynBlock C N kk).isLt; omega
  refine dynCheck_run hO (CodeAt.left hc) ha (fun s1 hk1 _ _ hx1 => ?_)
    (fun _ _ hfail => absurd ⟨by rw [hC, hNv]; exact hN, by rw [hC, hNv]; exact hA⟩ hfail)
  rw [hC, hNv] at hx1
  have hsp1 : s1.regs.SP.toBitVec = C := by rw [hk1.sp_eq rfl, hC]
  have ha1 : SpAligned s1 := by show s1.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp1, ← hC]; exact ha
  refine dynDescent_run (CodeAt.right hc) ha1 hx1 (by rw [hsp1]; omega) hT16
    (fun a ha' => ?_) fun s2 hk2 ha2 hsp2 => ?_
  · rw [hk1.dmem_eq]; rw [hsp1] at ha'; exact hr a ha'
  · refine arun_idx (h s2 ((hk1.mono ?_).trans (hk2.mono ?_)) ha2 hsp2) ?_
    · simp [Clobbers.Sub, dynCheckClobbers, dynAllocClobbers]
    · simp [Clobbers.Sub, dynDescentClobbers, dynAllocClobbers]
    · simp [dynAllocProg_length, dynDescent_length, Nat.add_assoc]

omit [WellFormedLayout p] in
/-- The trap's `brk` is at `dynTrapIdx size O`. -/
theorem dynTrap_brk {size : DynSize} {kk O : Nat} {lbl : String}
    (hc : CodeAt p k (dynAllocProg size kk O lbl)) :
    p[k + dynTrapIdx size O]? = some trapInstr := by
  have hc' := CodeAt.left hc
  unfold dynCheck at hc'
  have := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.right hc')))
  rw [← this, dynTrapIdx]
  congr 1
  simp; omega

/-- **The trap** (`dynAlloc_trap`): from `sp = C` with size `N`, if `N > C` (`C − N` would wrap)
or `O > D` (the descent would), the allocation runs to its `brk` (`dynTrap_brk`, where a run
stops: `Step.brk_stuck`) with `sp`, memory and every register but `x16` and `x17` unchanged:
both checks come before any write of `sp`. -/
theorem dynAlloc_trap {size : DynSize} {kk O : Nat} {lbl : String} (hO : O < 2 ^ 64)
    (hc : CodeAt p k (dynAllocProg size kk O lbl)) (ha : SpAligned s)
    (hfail : ¬ ((size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat ∧
      O ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) kk).toNat)) :
    ARun R p (fun st => st.pc = p.toExecutable.addrOf (k + dynTrapIdx size O) ∧
      OnlyChanges dynCheckClobbers s st.data) ⟨s, p.toExecutable.addrOf k⟩ :=
  dynCheck_run hO (CodeAt.left hc) ha (fun _ _ hN hA _ => absurd ⟨hN, hA⟩ hfail)
    (fun _ hk _ => .done _ ⟨rfl, hk⟩)

/-- **The result**: `dst := sp + O`, nothing else changed. -/
theorem dynResult_run {O : Nat} {dst : XReg} (hc : CodeAt p k (dynResult O dst))
    (ha : SpAligned s)
    (h : ∀ s', OnlyChanges { xregs := [dst] } s s' → SpAligned s' →
      (s'.regs.getXReg dst).toBitVec = s.regs.SP.toBitVec + .ofNat 64 O →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (dynResult O dst).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold dynResult at hc h
  split at hc
  · rename_i hlt
    simp only [hlt, ↓reduceIte, List.length_singleton] at h
    refine addImm_run (hi := false) hlt (CodeAt.head hc) ha ?_
    simp only [xs, spReg, setRegOrSp_low_reg, getRegOrSp_low_sp, Bool.false_eq_true, ↓reduceIte,
      BitVec.setWidth_eq]
    exact h _ ((OnlyChanges.refl _ s).setXReg (by simp) _) (spAligned_setXReg ha _ _) (by simp)
  · rename_i hlt
    simp only [hlt, ↓reduceIte, List.length_append, List.length_singleton] at h
    refine movInto_run (CodeAt.left hc) ha ?_
    refine addUxtx_run (d := xs dst) (src := spReg) (m := dst) (CodeAt.head (CodeAt.right hc))
      (spAligned_setXReg ha _ _) ?_
    simp only [xs, spReg, setRegOrSp_low_reg, getRegOrSp_low_sp, getXReg_setXReg, ↓reduceIte,
      UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq, SP_setXReg']
    refine arun_idx (h _ (((OnlyChanges.refl _ s).setXReg (r := dst) (by simp) _).setXReg (r := dst)
      (by simp) (s.regs.SP.toBitVec + .ofNat 64 O)) ?_ (by simp)) (by omega)
    simpa [SpAligned] using ha

end

/-- **`dynResult_spec`**: `dst := sp + O`, and nothing else changed. -/
theorem dynResult_spec (O : Nat) (dst : XReg) [WellFormedLayout (dynResult O dst)] :
    Kraken.FragmentSpec alignedStep (dynResult O dst) SpAligned
      (fun s s' => OnlyChanges { xregs := [dst] } s s' ∧ SpAligned s' ∧
        (s'.regs.getXReg dst).toBitVec = s.regs.SP.toBitVec + .ofNat 64 O) :=
  fragmentSpec_of_run fun s ha =>
    dynResult_run (CodeAt.refl _) ha fun s' hk ha' hd => .done _ ⟨by simp, hk, ha', hd⟩

/-- **The 8 bytes at every probe address are in an owned block** `[lo, lo + n)` from below the
target `T` to `C`. -/
theorem readable_probes {m : Mem 64} {C T lo : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
    (hm : m =⋆ Owned n lo ⋆ F) (hlo : lo.toNat ≤ T.toNat) (hTC : T.toNat ≤ C.toNat)
    (hhi : C.toNat ≤ lo.toNat + n) (hn : lo.toNat + n ≤ 2 ^ 64)
    (hT16 : (C.toNat - T.toNat) % 16 = 0) :
    ∀ a ∈ dynProbeAddrs C.toNat (C.toNat - T.toNat), Readable m (.ofNat 64 a) := by
  intro a ha
  have hw := dynProbeAddrs_within (by omega) hT16 a ha
  have hCl := C.isLt
  refine Readable.sep_left hm fun x hx => Readable.of_owned_in hx ?_ ?_ hn
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_ofNat]; omega

theorem reserve_lo {C : BitVec 64} {d : Nat} (hdC : d ≤ C.toNat) :
    (C - .ofNat 64 d).toNat = C.toNat - d := by
  have := C.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **`dynAllocProg_spec`**: from `sp = C` (aligned), size `N`, `N ≤ C` and `O ≤ D`, over a
reservation `Reserve d C` the target is in, the allocation sequence ends with
`sp = dynTarget C N kk O` (aligned), memory unchanged, and only `x16`, `x17`, `sp` and NZCV
changed (`OnlyChanges dynAllocClobbers`). -/
theorem dynAllocProg_spec (size : DynSize) (kk O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg size kk O lbl)] (C N : BitVec 64) (d : Nat)
    (F : Mem 64 → Prop) (hkk4 : 4 ≤ kk) (hkk : kk < 64) (hO16 : O % 16 = 0)
    (hN : N.toNat ≤ C.toNat) (hA : O ≤ (dynBlock C N kk).toNat) (hdC : d ≤ C.toNat)
    (hTd : C.toNat - d ≤ (dynTarget C N kk O).toNat) :
    Kraken.FragmentSpec alignedStep (dynAllocProg size kk O lbl)
      (fun s => SpAligned s ∧ s.regs.SP.toBitVec = C ∧ size.value s.regs = N ∧
        (s.dmem =⋆ Reserve d C ⋆ F))
      (fun s s' => OnlyChanges dynAllocClobbers s s' ∧ SpAligned s' ∧
        s'.regs.SP.toBitVec = dynTarget C N kk O) := by
  refine fragmentSpec_of_run fun s ⟨ha, hC, hNv, hm⟩ => ?_
  have hT := dynTarget_toNat C N kk O hA
  have hBl := dynBlock_le C N kk hN
  have hT16 := dynTarget_aligned C N hkk4 hkk hO16
  have hC16 : C.toNat % 16 = 0 := by rw [← hC]; exact ha
  subst hC hNv
  refine dynAllocProg_run hkk4 hkk hO16 (CodeAt.refl _) ha hN hA
    (readable_probes hm (by rw [reserve_lo hdC]; omega) (by omega) (by rw [reserve_lo hdC]; omega)
      (by rw [reserve_lo hdC]; omega) (by omega)) fun s' hk ha' hsp => .done _ ⟨by simp, hk, ha',
      hsp⟩

/-! ## Marks -/

/-- `b.ls` after `cmp a, b`: taken exactly when `a ≤ b` unsigned. -/
theorem ls_subs (a b : BitVec 64) :
    CondCode.LS.interp (StatusFlags.subs (a - b) a b) = decide (a.toNat ≤ b.toNat) := by
  simp only [CondCode.interp, subs_c, subs_z]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
    by_cases h' : b.toNat ≤ a.toNat <;> simp [h, h'] <;> omega

/-- What a mark changes: `x16` and `x17` (and the mark's cell). -/
def markClobbers : Clobbers := { xregs := [.X16, .X17] }

/-- What a release changes: `x16`, `x17`, `sp` and NZCV. -/
def releaseClobbers : Clobbers := { xregs := [.X16, .X17], sp := true, nzcv := true }

theorem addr_fp_below (rs : Reg64s) (m : Nat) :
    rs.getRegOrSp64 (.reg .X29) + (Int64.ofInt (-(m : Int))).toBitVec =
      (rs.getXReg .X29).toBitVec - .ofNat 64 m := by
  rw [toBitVec_ofInt_neg, ← BitVec.sub_eq_add_neg]; simp

section

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {Rest : Mem 64 → Prop}

/-- `stur src, [x29, #-m]` over an owned cell: the new memory is the old with the cell
stored. -/
theorem sturFp_run {src : XReg} {m : Nat}
    (hk : p[k]? = some (ins (.STUR (xz src) ⟨xs .X29, .int64 (.ofInt (-(m : Int)))⟩)))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 ((s.regs.getXReg .X29).toBitVec - .ofNat 64 m) ⋆ Rest)
    (h : ∀ mem, mem = s.dmem.storeInt ((s.regs.getXReg .X29).toBitVec - .ofNat 64 m) 8
        (s.regs.getXReg src).toBitVec.toInt →
      (mem =⋆ Cell (s.regs.getXReg src) ((s.regs.getXReg .X29).toBitVec - .ofNat 64 m) ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := mem }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  rw [← addr_fp_below] at hm h
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.stur (b := .reg .X29) (w := .W64) (bs := bs) (xz src)
      (fun h => absurd h (by simp)) hm hl) (h _ (by simp [xz]) ?_)
  have := Mem.storeInt_sep _ 8 bs _ s.dmem ⟨hm, hl⟩ ((s.regs.getRegOrZr (xz src)).toInt)
  simpa [Cell, xz, BitVec.setWidth_eq] using this

/-- `ldur dst, [x29, #-m]` of a cell. -/
theorem ldurFp_run {dst : XReg} {m : Nat} {v : UInt64}
    (hk : p[k]? = some (ins (.LDUR (xz dst) ⟨xs .X29, .int64 (.ofInt (-(m : Int)))⟩)))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell v ((s.regs.getXReg .X29).toBitVec - .ofNat 64 m) ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg dst v.toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [← addr_fp_below] at hm
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.ldur (b := .reg .X29) (w := .W64) (xz dst)
      (fun h => absurd h (by simp)) hm (Int.toBytes_length _ _)) ?_
  simpa [xz, load_cell] using h

/-- `str src, [x17]` over an owned cell: the new memory is the old with the cell stored. -/
theorem strX17_run {src : XReg} (hk : p[k]? = some (ins (.STR (xz src) x17Addr)))
    (ha : SpAligned s) (hm : s.dmem =⋆ Owned 8 (s.regs.getXReg .X17).toBitVec ⋆ Rest)
    (h : ∀ mem, mem = s.dmem.storeInt (s.regs.getXReg .X17).toBitVec 8
        (s.regs.getXReg src).toBitVec.toInt →
      (mem =⋆ Cell (s.regs.getXReg src) (s.regs.getXReg .X17).toBitVec ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := mem }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨bs, hl, hm⟩ := Owned.elim (show s.dmem =⋆ Owned 8 (immAddr s.regs (.reg .X17) 0 none)
    ⋆ Rest by simpa using hm)
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.str (b := .reg .X17) (w := .W64) (bs := bs) (xz src) none
      (fun h => absurd h (by simp)) hm hl) (h _ (by simp [xz]) ?_)
  have := Mem.storeInt_sep _ 8 bs _ s.dmem ⟨hm, hl⟩ ((s.regs.getRegOrZr (xz src)).toInt)
  simpa [Cell, xz, BitVec.setWidth_eq] using this

/-- `ldr dst, [x17]` of a cell. -/
theorem ldrX17_run {dst : XReg} {v : UInt64}
    (hk : p[k]? = some (ins (.LDR (xz dst) (.addr x17Addr)))) (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell v (s.regs.getXReg .X17).toBitVec ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg dst v.toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.ldr (b := .reg .X17) (w := .W64) (c := 0) (xz dst) none
      (fun h => absurd h (by simp)) (by simpa using hm) (Int.toBytes_length _ _)) ?_
  simpa [xz, load_cell] using h

/-- `x17 := x29 − m`. -/
theorem fpBelowX17_run {m : Nat} (hc : CodeAt p k (fpBelowX17 m)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg .X17 ((s.regs.getXReg .X29).toBitVec - .ofNat 64 m) },
      p.toExecutable.addrOf (k + (fpBelowX17 m).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine movInto_run (CodeAt.left hc) ha ?_
  refine subUxtx_run (d := xs .X17) (src := xs .X29) (m := .X17)
    (CodeAt.head (CodeAt.right hc)) (spAligned_setXReg ha _ _) ?_
  simp only [xs, setRegOrSp_low_reg, getRegOrSp_low_reg, getXReg_setXReg, reduceCtorEq,
    ↓reduceIte, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq, setXReg_overwrite]
  exact arun_idx h (by simp [fpBelowX17, Nat.add_assoc])

/-- **A mark** (`markProg m`, `A = x29 − m`): over an owned cell at `A`, the cell then holds
`sp` (the new memory is the old with `sp` stored at `A`); only `x16` and `x17` change
otherwise. -/
theorem mark_run {m : Nat} {A : BitVec 64} {F : Mem 64 → Prop} (hc : CodeAt p k (markProg m))
    (ha : SpAligned s) (hA : (s.regs.getXReg .X29).toBitVec - .ofNat 64 m = A)
    (hm : s.dmem =⋆ Owned 8 A ⋆ F)
    (h : ∀ s', markClobbers.Agree s s' → s'.unknownMem = s.unknownMem → SpAligned s' →
      s'.dmem = s.dmem.storeInt A 8 s.regs.SP.toBitVec.toInt →
      (s'.dmem =⋆ Cell s.regs.SP A ⋆ F) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (markProg m).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine addImm_run (hi := false) (by decide) (CodeAt.head hc) ha ?_
  simp only [xs, spReg, setRegOrSp_low_reg, getRegOrSp_low_sp, Bool.false_eq_true, ↓reduceIte,
    BitVec.setWidth_eq, BitVec.add_zero]
  have ha1 := spAligned_setXReg ha .X16 s.regs.SP.toBitVec
  have hk1 := (OnlyChanges.refl markClobbers s).setXReg (r := .X16) (by simp [markClobbers])
    s.regs.SP.toBitVec
  have hc' := CodeAt.tail hc
  have hlen : (markProg m).length = 1 + (storeMark m).length := by simp [markProg]; omega
  rw [hlen, ← Nat.add_assoc] at h
  unfold storeMark at hc' h
  split at hc'
  · rename_i hm256
    simp only [hm256, ↓reduceIte, List.length_singleton] at h
    refine sturFp_run (CodeAt.head hc') ha1 (by simpa [hA] using hm) fun mem hst hmem => ?_
    refine h _ hk1.2 rfl (by simpa [SpAligned] using ha) (by simpa [hA] using hst) ?_
    simpa [hA] using hmem
  · rename_i hm256
    simp only [hm256, ↓reduceIte, List.length_append, List.length_singleton] at h
    refine fpBelowX17_run (CodeAt.left hc') ha1 ?_
    have hk2 := hk1.setXReg (r := .X17) (by simp [markClobbers])
      ((s.regs.getXReg .X29).toBitVec - .ofNat 64 m)
    refine strX17_run (CodeAt.head (CodeAt.right hc')) (spAligned_setXReg ha1 _ _)
      (by simpa [hA] using hm) fun mem hst hmem => ?_
    refine arun_idx (h _ hk2.2 rfl (by simpa [SpAligned] using ha) (by simpa [hA] using hst) ?_)
      (by omega)
    simpa [hA] using hmem

/-- **A release's run** (`releaseProg m lbl`, `A = x29 − m` holding `v`): with `sp ≤ v` (and
then `v` a multiple of 16), on to the end with `sp = v`; otherwise (`v` numerically below `sp`,
whatever its alignment) to the trap's `brk` (at `relTrapIdx m`) with `sp` unchanged. Memory is
unchanged either way. -/
theorem release_run {m : Nat} {lbl : String} {A : BitVec 64} {v : UInt64} {F : Mem 64 → Prop}
    (hc : CodeAt p k (releaseProg m lbl)) (ha : SpAligned s)
    (hA : (s.regs.getXReg .X29).toBitVec - .ofNat 64 m = A) (hm : s.dmem =⋆ Cell v A ⋆ F)
    (hv16 : s.regs.SP.toBitVec.toNat ≤ v.toBitVec.toNat → v.toBitVec.toNat % 16 = 0)
    (hok : s.regs.SP.toBitVec.toNat ≤ v.toBitVec.toNat → ∀ s', OnlyChanges releaseClobbers s s' →
      SpAligned s' → s'.regs.SP = v →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (releaseProg m lbl).length)⟩)
    (htrap : v.toBitVec.toNat < s.regs.SP.toBitVec.toNat → ∀ s',
      OnlyChanges { xregs := [.X16, .X17], nzcv := true } s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + relTrapIdx m)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  -- the load: `x16 := v`, from a state `s1` that is `s` but for `x16`, `x17`
  have tail : ∀ s1, OnlyChanges { xregs := [.X16, .X17], nzcv := true } s s1 →
      SpAligned s1 → s1.regs.getXReg .X16 = v →
      ARun R p post ⟨s1, p.toExecutable.addrOf (k + (loadMark m).length)⟩ := by
    intro s1 hk1 ha1 hx1
    have hc' := CodeAt.right hc
    have hsp1 : s1.regs.SP = s.regs.SP := hk1.sp_eq rfl
    have hOkL := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail hc')))
    refine cmpSpX_run (CodeAt.head hc') ha1 ?_
    rw [hx1, hsp1]
    have ha2 : SpAligned { s1 with
        status := StatusFlags.subs (s.regs.SP.toBitVec - v.toBitVec) s.regs.SP.toBitVec
          v.toBitVec } := ha1
    have hk2 := hk1.status rfl (StatusFlags.subs (s.regs.SP.toBitVec - v.toBitVec)
      s.regs.SP.toBitVec v.toBitVec)
    refine bcond_run hOkL (CodeAt.head (CodeAt.tail hc')) ha2 (fun hls => ?_) (fun hls => ?_)
    · rw [ls_subs, decide_eq_true_eq] at hls
      rw [← addrOf_label_succ hOkL]
      refine addImm_run (hi := false) (by decide)
        (CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail (CodeAt.tail hc'))))) ha2 ?_
      simp only [xs, spReg, setRegOrSp_low_sp, getRegOrSp_low_reg, Bool.false_eq_true,
        ↓reduceIte, BitVec.setWidth_eq, BitVec.add_zero, hx1, UInt64.ofBitVec_toBitVec]
      refine arun_idx (hok hls _ ((hk2.mono (by simp [Clobbers.Sub, releaseClobbers])).setSp rfl
        v) (hv16 hls) rfl) (by simp [releaseProg]; omega)
    · rw [ls_subs, decide_eq_false_iff_not, Nat.not_le] at hls
      exact arun_idx (htrap hls _ hk2) (by simp [relTrapIdx]; omega)
  unfold releaseProg at hc
  have hc0 := CodeAt.left hc
  unfold loadMark at hc0 tail
  split at hc0
  · rename_i hm256
    simp only [hm256, ↓reduceIte, List.length_singleton] at tail
    refine ldurFp_run (CodeAt.head hc0) ha (by rwa [hA]) ?_
    exact tail _ ((OnlyChanges.refl _ s).setXReg (r := .X16) (by simp) _)
      (spAligned_setXReg ha _ _) (by simp)
  · rename_i hm256
    simp only [hm256, ↓reduceIte, List.length_append, List.length_singleton] at tail
    refine fpBelowX17_run (CodeAt.left hc0) ha ?_
    refine ldrX17_run (CodeAt.head (CodeAt.right hc0)) (spAligned_setXReg ha _ _)
      (by simpa [hA] using hm) ?_
    refine arun_idx (tail _ (((OnlyChanges.refl _ s).setXReg (r := .X17) (by simp) _).setXReg
      (r := .X16) (by simp) _) (by simpa [SpAligned] using ha) (by simp)) (by omega)

omit [WellFormedLayout p] in
/-- The release's trap `brk` is at `relTrapIdx m`. -/
theorem relTrap_brk {m : Nat} {lbl : String} (hc : CodeAt p k (releaseProg m lbl)) :
    p[k + relTrapIdx m]? = some trapInstr := by
  have := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.right hc)))
  rw [← this, relTrapIdx]
  congr 1

/-- **A release of a mark below `sp` traps** (`release_trap`, decision 45 Q8 a): for every mark
value `v` numerically below `sp`, aligned or not, it runs to its `brk` (`relTrap_brk`) with
`sp`, memory and every register but `x16` and `x17` unchanged, so a release never moves `sp`
down. Only such marks trap: a stale mark at or above `sp` (say an inner mark whose block was
empty, after an outer release) is accepted, and keeping marks LIFO-live is a contract matter,
deferred to step 21.5a. -/
theorem release_trap {m : Nat} {lbl : String} {A : BitVec 64} {v : UInt64} {F : Mem 64 → Prop}
    (hc : CodeAt p k (releaseProg m lbl)) (ha : SpAligned s)
    (hA : (s.regs.getXReg .X29).toBitVec - .ofNat 64 m = A) (hm : s.dmem =⋆ Cell v A ⋆ F)
    (hlt : v.toBitVec.toNat < s.regs.SP.toBitVec.toNat) :
    ARun R p (fun st => st.pc = p.toExecutable.addrOf (k + relTrapIdx m) ∧
      OnlyChanges { xregs := [.X16, .X17], nzcv := true } s st.data) ⟨s, p.toExecutable.addrOf k⟩ :=
  release_run hc ha hA hm (fun hle => absurd hle (by omega)) (fun hle => absurd hle (by omega))
    (fun _ _ hk => .done _ ⟨rfl, hk⟩)

end

/-! ## Mark, allocate, release -/

/-- **`mark_dynAlloc_release`**: a mark, an allocation (with its result in `dst`) and the
release of the mark, from `sp = C`: the final memory is the initial one with `C` stored in the
mark's cell (at `A = x29 − m`) and nothing else changed, `sp` is back at `C`, `dst` holds the
block, and only `x16`, `x17`, `dst` and NZCV changed. -/
theorem mark_dynAlloc_release (m : Nat) (size : DynSize) (kk O : Nat) (lbl lbl' : String)
    (dst : XReg) [WellFormedLayout (markProg m ++ (dynAllocProg size kk O lbl ++
      (dynResult O dst ++ releaseProg m lbl')))]
    (C N A : BitVec 64) (d : Nat) (F : Mem 64 → Prop) (hsz : size.ok) (hkk4 : 4 ≤ kk)
    (hkk : kk < 64) (hO16 : O % 16 = 0) (hN : N.toNat ≤ C.toNat)
    (hA : O ≤ (dynBlock C N kk).toNat) (hdC : d ≤ C.toNat)
    (hTd : C.toNat - d ≤ (dynTarget C N kk O).toNat) (hdst : dst ≠ .X16 ∧ dst ≠ .X17)
    (hdst29 : dst ≠ .X29) :
    Kraken.FragmentSpec alignedStep (markProg m ++ (dynAllocProg size kk O lbl ++
        (dynResult O dst ++ releaseProg m lbl')))
      (fun s => SpAligned s ∧ s.regs.SP.toBitVec = C ∧ size.value s.regs = N ∧
        (s.regs.getXReg .X29).toBitVec - .ofNat 64 m = A ∧
        (s.dmem =⋆ Owned 8 A ⋆ (Reserve d C ⋆ F)))
      (fun s s' => Clobbers.Agree { xregs := [.X16, .X17, dst], nzcv := true } s s' ∧
        s'.unknownMem = s.unknownMem ∧ SpAligned s' ∧
        (s'.regs.getXReg dst).toBitVec = dynBlock C N kk ∧
        s'.dmem = s.dmem.storeInt A 8 C.toInt ∧
        (s'.dmem =⋆ Cell s.regs.SP A ⋆ (Reserve d C ⋆ F))) := by
  refine fragmentSpec_of_run fun s ⟨ha, hC, hNv, hAo, hm⟩ => ?_
  generalize hP : markProg m ++ (dynAllocProg size kk O lbl ++
    (dynResult O dst ++ releaseProg m lbl')) = P at *
  have hc : CodeAt P 0 (markProg m ++ (dynAllocProg size kk O lbl ++
      (dynResult O dst ++ releaseProg m lbl'))) := hP ▸ CodeAt.refl _
  have hc1 := CodeAt.left hc
  have hc2 := CodeAt.left (CodeAt.right hc)
  have hc3 := CodeAt.left (CodeAt.right (CodeAt.right hc))
  have hc4 := CodeAt.right (CodeAt.right (CodeAt.right hc))
  have hT := dynTarget_toNat C N kk O hA
  have hBl := dynBlock_le C N kk hN
  have hT16 := dynTarget_aligned C N hkk4 hkk hO16
  have hC16 : C.toNat % 16 = 0 := by rw [← hC]; exact ha
  have hlen : P.length = (markProg m).length + ((dynAllocProg size kk O lbl).length +
      ((dynResult O dst).length + (releaseProg m lbl').length)) := by rw [← hP]; simp
  -- the mark
  refine mark_run hc1 ha hAo hm fun s1 hg1 hu1 ha1 hst1 hm1 => ?_
  have hsp1 : s1.regs.SP = s.regs.SP := hg1.2.1 rfl
  have h29 : s1.regs.getXReg .X29 = s.regs.getXReg .X29 := hg1.1 _ (by simp [markClobbers])
  have hNv1 : size.value s1.regs = N := by
    rw [← hNv]
    cases size with
    | imm n => rfl
    | reg r =>
      simp only [DynSize.value]
      rw [hg1.1 r (by simp [markClobbers]; exact hsz)]
  have hC1 : s1.regs.SP.toBitVec = C := by rw [hsp1, hC]
  have hm1' := hm1
  rw [sep_comm_l] at hm1'
  -- the allocation
  refine dynAllocProg_run hkk4 hkk hO16 hc2 ha1 (by rw [hNv1, hC1]; exact hN)
    (by rw [hNv1, hC1]; exact hA) (by
      rw [hNv1, hC1]
      exact readable_probes hm1' (by rw [reserve_lo hdC]; omega) (by omega)
        (by rw [reserve_lo hdC]; omega) (by rw [reserve_lo hdC]; omega) (by omega))
    fun s2 hk2 ha2 hsp2 => ?_
  rw [hNv1, hC1] at hsp2
  -- the result
  refine dynResult_run hc3 ha2 fun s3 hk3 ha3 hd3 => ?_
  rw [hsp2, dynTarget, BitVec.sub_add_cancel] at hd3
  have hsp3 : s3.regs.SP.toBitVec = dynTarget C N kk O := by rw [hk3.sp_eq rfl, hsp2]
  have h293 : s3.regs.getXReg .X29 = s.regs.getXReg .X29 := by
    rw [hk3.xreg_eq (by simp; exact Ne.symm hdst29), hk2.xreg_eq (by simp [dynAllocClobbers]), h29]
  have hdm3 : s3.dmem = s1.dmem := hk3.dmem_eq.trans hk2.dmem_eq
  -- the release
  refine release_run (v := s.regs.SP) hc4 ha3 (by rw [h293, hAo]) (by rw [hdm3]; exact hm1)
    (fun _ => ha) (fun _ s4 hk4 ha4 hsp4 => ?_) (fun hlt => absurd hlt (by rw [hsp3, hC]; omega))
  refine .done _ ⟨?_, ?_, ?_, ha4, ?_, ?_, ?_⟩
  · show P.toExecutable.addrOf _ = P.toExecutable.addrOf P.length
    rw [hlen]; congr 1; omega
  · have hAg := ((hg1.trans hk2.2).trans hk3.2).trans hk4.2
    refine ⟨fun r hr => hAg.1 r ?_, fun _ => hsp4, fun h => absurd h (by simp),
      fun h => hAg.2.2.2.1 (by simp [markClobbers, dynAllocClobbers, releaseClobbers]),
      fun h => hAg.2.2.2.2.1 (by simp [markClobbers, dynAllocClobbers, releaseClobbers]),
      hAg.2.2.2.2.2.1, hAg.2.2.2.2.2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [markClobbers, dynAllocClobbers, releaseClobbers, Clobbers.union_xregs,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hr.1, hr.2.1, hr.1, hr.2.1, hr.2.2, hr.1, hr.2.1⟩
  · show s4.unknownMem = s.unknownMem
    rw [unknownMem_of_memory hk4.1, unknownMem_of_memory hk3.1, unknownMem_of_memory hk2.1, hu1]
  · show (s4.regs.getXReg dst).toBitVec = _
    rw [hk4.xreg_eq (by simp [releaseClobbers]; exact hdst), hd3]
  · show s4.dmem = _
    rw [hk4.dmem_eq, hdm3, hst1, hC]
  · show (Cell s.regs.SP A ⋆ (Reserve d C ⋆ F)) s4.dmem
    rw [hk4.dmem_eq, hdm3]; exact hm1

/-! ## The frame invariant with a dynamic area -/

/-- **The frame invariant of a dynamic frame** (step 21.4's form): `FrameInvS` except for `sp`,
which is anywhere, 16-byte aligned, in the callees' reservation below the body's `sp`
`B = bodySp E` (the dynamic area is `[sp, B)`, the reservation's top). Step 21.5a refines it
with the ownership split of the live blocks, the active outgoing area and the mark slots. -/
def FrameInvD (cfg : FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  let g := geometry cfg
  let E := t.regs.SP.toBitVec
  SpAligned t ∧
  g.N + cfg.realignMax + e ≤ E.toNat ∧
  e ≤ (g.bodySp E).toNat ∧
  SpAligned s ∧
  (g.bodySp E).toNat - e ≤ s.regs.SP.toBitVec.toNat ∧
  s.regs.SP.toBitVec.toNat ≤ (g.bodySp E).toNat ∧
  (∀ f, g.fpToCfa = some f → s.regs.X29.toBitVec = below E f) ∧
  (g.record = false → s.regs.X30.toBitVec = ra.toBitVec ∧ s.regs.X29 = t.regs.X29) ∧
  (∀ r : CalleeSaved, r ∉ g.saved → s.regs.getXReg r.xreg = t.regs.getXReg r.xreg) ∧
  (s.dmem =⋆ FrameParts cfg ra t ⋆ g.BodyArea E S ⋆ Reserve e (g.bodySp E) ⋆ R)

/-- **At the start of the body the dynamic area is empty**: `FrameInvS` (`sp = B`) is
`FrameInvD`, given an aligned `sp` and the reservation below `B`. -/
theorem FrameInvS.toD {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : FrameInvS cfg e S R ra t s) (hs : SpAligned s)
    (he : e ≤ ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat) :
    FrameInvD cfg e S R ra t s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, he, hs, by rw [h3]; omega, by rw [h3]; omega, h4, h5, h6, h7⟩

theorem CalleeSaved.xreg_ne_x16 (r : CalleeSaved) : r.xreg ≠ .X16 := by cases r <;> decide
theorem CalleeSaved.xreg_ne_x17 (r : CalleeSaved) : r.xreg ≠ .X17 := by cases r <;> decide

/-- **`FrameInvD` survives what keeps every register but `x16` and `x17`, and memory**, with `sp`
moved within the reservation and aligned. -/
theorem FrameInvD.of_kept {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s s' : MachineData} {c : Clobbers} (h : FrameInvD cfg e S R ra t s) (hk : OnlyChanges c s s')
    (hc : ∀ r ∈ c.xregs, r = .X16 ∨ r = .X17) (ha : SpAligned s')
    (hlo : ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat - e ≤ s'.regs.SP.toBitVec.toNat)
    (hhi : s'.regs.SP.toBitVec.toNat ≤ ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat) :
    FrameInvD cfg e S R ra t s' := by
  obtain ⟨h1, h2, h3, -, -, -, h7, h8, h9, h10⟩ := h
  have hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r :=
    fun r h16 h17 => hk.xreg_eq fun hm => by rcases hc r hm with rfl | rfl <;> contradiction
  have h29 : s'.regs.X29 = s.regs.X29 := hx .X29 (by decide) (by decide)
  have h30 : s'.regs.X30 = s.regs.X30 := hx .X30 (by decide) (by decide)
  refine ⟨h1, h2, h3, ha, hlo, hhi, fun f hf => by rw [h29]; exact h7 f hf,
    fun hr => by rw [h29, h30]; exact h8 hr, fun r hr => ?_, by rw [hk.dmem_eq]; exact h10⟩
  rw [hx _ r.xreg_ne_x16 r.xreg_ne_x17]
  exact h9 r hr

/-- **`dynAlloc` in a dynamic frame** (`FrameInvD.dynAllocProg`): from `FrameInvD` with
`sp = C`, size `N` (`N ≤ C`, `O ≤ D`), the allocation sequence keeps `FrameInvD` (the same body
contents `S` and rest `R`; `x29`, `x30` and the callee-saved registers unchanged), with `sp` at
the target, provided the target is still in the callees' reservation. -/
theorem FrameInvD.dynAllocProg (cfg : FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (size : DynSize) (kk O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg size kk O lbl)] (C N : BitVec 64) (hkk4 : 4 ≤ kk)
    (hkk : kk < 64) (hO16 : O % 16 = 0) (hN : N.toNat ≤ C.toNat)
    (hA : O ≤ (dynBlock C N kk).toNat)
    (hTd : ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat - e ≤ (dynTarget C N kk O).toNat) :
    Kraken.FragmentSpec alignedStep (AArch64Asm.Frame.dynAllocProg size kk O lbl)
      (fun s => FrameInvD cfg e S R ra t s ∧ s.regs.SP.toBitVec = C ∧ size.value s.regs = N)
      (fun s s' => FrameInvD cfg e S R ra t s' ∧ s'.regs.SP.toBitVec = dynTarget C N kk O ∧
        OnlyChanges dynAllocClobbers s s') := by
  refine fragmentSpec_of_run fun s ⟨hD, hC, hNv⟩ => ?_
  have hD' := hD
  obtain ⟨-, -, he, ha, hlo, hhi, -, -, -, hm⟩ := hD'
  generalize hB : (geometry cfg).bodySp t.regs.SP.toBitVec = B at *
  have hT := dynTarget_toNat C N kk O hA
  have hBl := dynBlock_le C N kk hN
  have hT16 := dynTarget_aligned C N hkk4 hkk hO16
  have hC16 : C.toNat % 16 = 0 := by rw [← hC]; exact ha
  rw [hC] at hlo hhi
  have hm' : s.dmem =⋆ Reserve e B ⋆ (FrameParts cfg ra t ⋆
      (geometry cfg).BodyArea t.regs.SP.toBitVec S ⋆ R) := by
    rw [← hB]; rw [← hB] at hm; ecancel
  subst hC hNv
  refine dynAllocProg_run hkk4 hkk hO16 (CodeAt.refl _) ha hN hA
    (readable_probes hm' (by rw [reserve_lo he]; omega) (by omega)
      (by rw [reserve_lo he]; omega) (by rw [reserve_lo he]; have := B.isLt; omega) (by omega))
    fun s' hk ha' hsp => .done _ ⟨by simp, ?_, hsp, hk⟩
  refine hD.of_kept hk (fun r hr => by simpa [dynAllocClobbers] using hr) ha' ?_ ?_ <;>
    rw [hsp, hB] <;> omega

/-! ## The builders -/

theorem keepsSpB_movInto (r : XReg) (n : Nat) : keepsSpB (movInto r n) = true := by
  simp [movInto, keepsSpB, Adjust.movParts, Directive.keepsSp, Operation.writesSp, Emit.ins]

/-- **No instruction of the checks writes `sp`** (`dynCheck_noSp`), so the trap leaves `sp` as
it was. -/
theorem dynCheck_noSp (size : DynSize) (kk O : Nat) (lbl : String) :
    keepsSpB (dynCheck size kk O lbl) = true := by
  have hp : keepsSpB size.prep = true := by
    cases size with
    | reg => rfl
    | imm n => exact keepsSpB_movInto _ _
  have ho : keepsSpB (subsOut O) = true := by
    unfold subsOut; split
    · simp [keepsSpB, Directive.keepsSp, Operation.writesSp, Emit.ins]
    · have := keepsSpB_movInto .X17 O
      simp only [keepsSpB, List.all_append, List.all_cons, List.all_nil] at this ⊢
      simp [this, Directive.keepsSp, Operation.writesSp, Emit.ins]
  simp only [keepsSpB, dynCheck, List.all_append, List.all_cons, List.all_nil] at hp ho ⊢
  simp [hp, ho, Directive.keepsSp, Operation.writesSp, Emit.ins, trapInstr, RegOrSp.isSp, xs]

/-- **What `Frame.dynAlloc` builds**: the allocation sequence at alignment `2^(max 4 la)` with
the padded outgoing area, then the result; its clobbers `dynClobbers dst`; and what it checked. -/
theorem dynAlloc_ok {cfg : FrameConfig} {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (h : dynAlloc cfg size dst lbl la = .ok f) :
    f.prog = dynAllocProg size (max 4 la) cfg.outPad lbl ++ dynResult cfg.outPad dst ∧
      f.clobbers = dynClobbers dst ∧ cfg.dynamic = true ∧ size.ok ∧ la ≤ maxDynLog2Align ∧
      dst ≠ .X16 ∧ dst ≠ .X17 ∧ dst ≠ .X18 := by
  unfold dynAlloc checkDynamic at h
  cases hdyn : cfg.dynamic <;>
    simp only [hdyn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      pure, Except.pure, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  cases hcl : cfg.checkLayout <;> simp only [hcl, reduceCtorEq] at h
  cases h16 : (dst == .X16 || dst == .X17 || dst == .X18) <;>
    simp only [h16, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  cases hk : (FnPart.keeps (geometry cfg)).find? (·.1 == dst) with
  | some x => obtain ⟨_, _⟩ := x; simp only [hk, reduceCtorEq] at h
  | none =>
    simp only [hk] at h
    simp only [Bool.or_eq_false_iff] at h16
    obtain ⟨⟨h16, h17⟩, h18⟩ := h16
    have hne : ∀ r : XReg, (dst == r) = false → dst ≠ r := fun r hb he => by
      subst he; cases dst <;> exact absurd hb (by decide)
    have fin : ∀ f', size.ok → (if la > maxDynLog2Align then Except.error
        (toString "Frame.dynAlloc: alignment 2^" ++ toString la ++ toString " is above 2^" ++
          toString maxDynLog2Align) else Except.ok f') = Except.ok f →
        f' = { prog := dynAllocProg size (max 4 la) (geometry cfg).outPad lbl ++
          dynResult (geometry cfg).outPad dst, clobbers := dynClobbers dst } →
        f.prog = dynAllocProg size (max 4 la) cfg.outPad lbl ++ dynResult cfg.outPad dst ∧
          f.clobbers = dynClobbers dst ∧ true = true ∧ size.ok ∧ la ≤ maxDynLog2Align ∧
          dst ≠ .X16 ∧ dst ≠ .X17 ∧ dst ≠ .X18 := by
      intro f' hsz hf hf'
      by_cases hla : la > maxDynLog2Align
      · simp only [hla, ↓reduceIte, reduceCtorEq] at hf
      · simp only [hla, ↓reduceIte, Except.ok.injEq] at hf
        subst hf hf'
        exact ⟨rfl, rfl, rfl, hsz, by omega, hne _ h16, hne _ h17, hne _ h18⟩
    cases size with
    | reg r =>
      cases hr : (r == .X16 || r == .X17) <;> simp only [hr, ↓reduceIte, reduceCtorEq] at h
      simp only [Bool.or_eq_false_iff] at hr
      have hr16 : r ≠ .X16 := fun he => by subst he; exact absurd hr.1 (by decide)
      have hr17 : r ≠ .X17 := fun he => by subst he; exact absurd hr.2 (by decide)
      exact fin _ ⟨hr16, hr17⟩ h rfl
    | imm n =>
      by_cases hn : n < 2 ^ 31
      · simp only [hn, ↓reduceIte] at h
        exact fin _ hn h rfl
      · simp only [hn, ↓reduceIte, reduceCtorEq] at h

/-- **`Frame.dynAlloc`'s contract**: from `sp = C` (aligned), size `N` (`N ≤ C`, `O ≤ D` for
the frame's `O = outPad`), over a reservation `Reserve d C` the target is in, the fragment ends
with `sp` at the target, `dst` holding the block, memory unchanged and only the fragment's
clobbers (`dynClobbers dst`) changed. If a check fails it traps instead (`dynAlloc_trap`). -/
theorem dynAlloc_spec {cfg : FrameConfig} {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (hf : dynAlloc cfg size dst lbl la = .ok f)
    [WellFormedLayout f.prog] (C N : BitVec 64) (d : Nat) (F : Mem 64 → Prop)
    (hN : N.toNat ≤ C.toNat) (hA : cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat)
    (hdC : d ≤ C.toNat) (hTd : C.toNat - d ≤ (dynTarget C N (max 4 la) cfg.outPad).toNat) :
    Kraken.FragmentSpec alignedStep f.prog
      (fun s => SpAligned s ∧ s.regs.SP.toBitVec = C ∧ size.value s.regs = N ∧
        (s.dmem =⋆ Reserve d C ⋆ F))
      (fun s s' => OnlyChanges f.clobbers s s' ∧ SpAligned s' ∧
        s'.regs.SP.toBitVec = dynTarget C N (max 4 la) cfg.outPad ∧
        (s'.regs.getXReg dst).toBitVec = dynBlock C N (max 4 la)) := by
  obtain ⟨hprog, hcl, -, -, hla, -⟩ := dynAlloc_ok hf
  have hkk : max 4 la < 64 := by simp only [maxDynLog2Align] at hla; omega
  have hO16 := cfg.outPad_spec.1
  refine fragmentSpec_of_run fun s ⟨ha, hC, hNv, hm⟩ => ?_
  have hc : CodeAt f.prog 0 (dynAllocProg size (max 4 la) cfg.outPad lbl ++
      dynResult cfg.outPad dst) := hprog ▸ CodeAt.refl _
  have hT := dynTarget_toNat C N _ _ hA
  have hBl := dynBlock_le C N (max 4 la) hN
  have hT16 := dynTarget_aligned C N (Nat.le_max_left 4 la) hkk hO16
  have hC16 : C.toNat % 16 = 0 := by rw [← hC]; exact ha
  subst hC hNv
  refine dynAllocProg_run (Nat.le_max_left 4 la) hkk hO16 (CodeAt.left hc) ha hN hA
    (readable_probes hm (by rw [reserve_lo hdC]; omega) (by omega) (by rw [reserve_lo hdC]; omega)
      (by rw [reserve_lo hdC]; omega) (by omega)) fun s1 hk1 ha1 hsp1 => ?_
  refine dynResult_run (CodeAt.right hc) ha1 fun s2 hk2 ha2 hd2 => ?_
  refine .done _ ⟨?_, ?_, ha2, ?_, ?_⟩
  · show f.prog.toExecutable.addrOf _ = f.prog.toExecutable.addrOf f.prog.length
    have : f.prog.length = (dynAllocProg size (max 4 la) cfg.outPad lbl).length +
        (dynResult cfg.outPad dst).length := by rw [hprog]; simp
    rw [this, Nat.zero_add]
  · rw [hcl]
    exact (hk1.mono (by simp [Clobbers.Sub, dynAllocClobbers, dynClobbers])).trans
      (hk2.mono (by simp [Clobbers.Sub, dynClobbers]))
  · show s2.regs.SP.toBitVec = _
    rw [hk2.sp_eq rfl, hsp1]
  · show (s2.regs.getXReg dst).toBitVec = _
    rw [hd2, hsp1, dynTarget, BitVec.sub_add_cancel]

theorem mark_ok {cfg : FrameConfig} {i : Nat} {f : Fragment} (h : mark cfg i = .ok f) :
    f.prog = markProg ((geometry cfg).markFromFp i) ∧ f.clobbers = markClobbers := by
  unfold mark at h
  cases hc : checkMarkSlot cfg i <;>
    simp only [hc, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  subst h; exact ⟨rfl, rfl⟩

theorem release_ok {cfg : FrameConfig} {i : Nat} {lbl : String} {f : Fragment}
    (h : release cfg i lbl = .ok f) :
    f.prog = releaseProg ((geometry cfg).markFromFp i) lbl ∧ f.clobbers = releaseClobbers := by
  unfold release at h
  cases hc : checkMarkSlot cfg i <;>
    simp only [hc, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  subst h; exact ⟨rfl, rfl⟩

end AArch64Asm.Frame
