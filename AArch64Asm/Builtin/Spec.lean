/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Builtin
public import AArch64Asm.Result
public import AArch64Asm.Aligned

/-!
# Builtins: the contracts (AArch64)

For any registers `dst` and `src` (`src = dst` included) and every operand width (16, 32 and 64
bits), at every layout, linked against any resolver:

* `bswap_spec`: `bswapProg w dst src` leaves in `dst` `byteSwap w` of the low `w` bits of `src`,
  zero-extended (`Result`). Kraken's `rev` is `revValue` (`revValue_w32`, `revValue_w64`: it is
  the byte reversal), and its `rev16` followed by `and #0xffff` is the 16-bit swap of the low
  halfword (`rev16_and`).
* `clz_spec`: `dst` gets `BitVec.clz` of the low `w` bits of `src`, which is `w` when they are
  zero (`BitVec.clz_def`). At 16 bits, from the count of the W register `src << 16 | 0x8000`
  (`clz16`).
* `ctz_spec`: `dst` gets `BitVec.ctz` (`w` at zero too, `BitVec.ctz_zero`), from `clz` of the bit
  reversal (`BitVec.ctz_eq_reverse_clz`). At 16 bits, from the count of `src | 0x10000`
  (`ctz16`).
* `step_brk` (`AArch64Asm.Step.step_brk`), `brk_stuck`, `trap_no_fallthrough`: the step at a `brk`
  is Kraken's breakpoint exception, so no state follows it, and the `trap` fragment satisfies no
  fall-through contract with a satisfiable precondition. `trapTerminal` is `trap` as a
  `Terminal` fragment (`AArch64Asm.Result`): it is at its `brk` at once, with nothing changed.

In every case only `dst` changes (`Clobbers.Agree` of `dstClobbers dst`): every other register,
`sp`, NZCV, memory, the pointer-authentication state and `TPIDR_EL0` are kept. The `Verified`
fragments (`bswap`, `clz`, `ctz`) package these with their clobbers; they
are label-closed and resolver-free (`resolverFreeB`, so `Verified.thenLinked` applies), and none
writes `sp` (`keepsSpB`, so `Verified.toAligned` applies).

The run lemmas (`bswap_run`, `clz_run`, `ctz_run`) are stated for every resolver; the
`FragmentSpec`s are their instances at the empty resolver, unlinked (`spec_of_run`).
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-! ## Shared by the register-result blocks -/

/-- What a register-result block changes: `dst`. -/
def dstClobbers (dst : XReg) : Clobbers := { xregs := [dst] }

/-- A write to `dst` changes only `dst`. -/
theorem dstClobbers_agree (dst : XReg) (s : MachineData) (v : BitVec 64) :
    (dstClobbers dst).Agree s { s with regs := s.regs.setXReg dst v } :=
  ⟨fun _ h => getXReg_setXReg_ne _ _ (by simpa [dstClobbers] using h), fun _ => SP_setXReg ..,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

section

variable [PACFunction]

/-- The end of a register-result block: the state its last write to `dst` leaves, at the end of
the program, satisfies the block's contract. -/
theorem Step.done_result {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
    {k : Nat} (hk : k = p.length) {n : Nat} (dst : XReg) (v : BitVec n) (hn : n ≤ 64)
    (s : MachineData) {X : BitVec 64} (hX : X = v.setWidth 64) :
    Step.Run R p (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Result dst v s st.data ∧
        (dstClobbers dst).Agree s st.data)
      ⟨{ s with regs := s.regs.setXReg dst X }, p.toExecutable.addrOf k⟩ := by
  subst hk hX
  exact .done _ ⟨rfl, Result.of_setXReg dst v s hn, dstClobbers_agree ..⟩

/-- **A fragment specification from runs**: a run of the unlinked program (Kraken's `step1` at
`SymbolResolver.empty`) from its start to its end. -/
theorem spec_of_run {p : Kraken.AArch64.Program} [WellFormedLayout p]
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : ∀ s, P s → Step.Run SymbolResolver.empty p
      (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Q s st.data)
      ⟨s, p.toExecutable.addrOf 0⟩) :
    Kraken.FragmentSpec machine.step p P Q := by
  intro s hs
  have hr := h s hs
  unfold Step.Run at hr
  rwa [Kraken.Executable.addrOf_zero] at hr

end

/-- A register width is at most 64 bits. -/
theorem regWidth_bits_le (w : RegWidth) : w.bits ≤ 64 := by cases w <;> decide

/-- A program without label references is label-closed. -/
theorem closed_of_nil {p : Kraken.AArch64.Program} (h : p.flatMap Directive.usedLabels = []) :
    p.flatMap Directive.usedLabels ⊆ Kraken.Program.labels p := by
  rw [h]; intro _ h; cases h

namespace Builtin

/-! ## Arithmetic -/

/-- The bit at a literal index of an expression over `x` with concrete masks, shifts,
extractions and concatenations: rewritten into `x`'s bits and the masks' `Nat.testBit`s, which
`simp` evaluates. -/
local macro "lit_bits" : tactic => `(tactic| focus
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth]
  simp [Nat.testBit, OpWidth.bits] <;> rfl)

/-- Kraken's `rev` of a W register is the byte reversal (bit by bit, at each literal index). -/
theorem revValue_w32 (x : BitVec 32) : revValue .W32 x = byteSwap .w32 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [revValue, byteSwap]
  iterate 32 (rcases i with _ | i; · lit_bits)
  simp at hi; omega

/-- Kraken's `rev` of an X register is the byte reversal. -/
theorem revValue_w64 (x : BitVec 64) : revValue .W64 x = byteSwap .w64 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [revValue, byteSwap]
  iterate 64 (rcases i with _ | i; · lit_bits)
  simp at hi; omega

/-- `rev16` of a W register, then `and #0xffff`: the two bytes of the low halfword swapped,
zero-extended. -/
theorem rev16_and (x : BitVec 32) :
    rev16Value .W32 x &&& 0xffff#32 = (byteSwap .w16 (x.setWidth 16)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rev16Value, byteSwap]
  iterate 32 (rcases i with _ | i; · lit_bits)
  simp at hi; omega

/-- **The 16-bit `clz`**: the halfword shifted to the top of a W register, with bit 15 set below
it, has the halfword's count of leading zeros, 16 when it is zero. -/
theorem clz16 (y : BitVec 32) :
    (y <<< 16 ||| BitVec.twoPow 32 15).clz = ((y.setWidth 16).clz).setWidth 32 := by
  have hand : (y <<< 16) &&& BitVec.twoPow 32 15 = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_twoPow]
    by_cases h : i = 15
    · simp [h]
    · simp; intro _ _ _ h'; exact h h'.symm
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  have hy := y.isLt
  have hz : (y <<< 16 + BitVec.twoPow 32 15).toNat = y.toNat % 2 ^ 16 * 2 ^ 16 + 2 ^ 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_twoPow_of_lt (by decide)]
    omega
  have hh : (y.setWidth 16).toNat = y.toNat % 2 ^ 16 := by simp
  have hlt := (y.setWidth 16).clz.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_clz, BitVec.toNat_clz]
  have hz0 : ¬ (y <<< 16 + BitVec.twoPow 32 15) = 0 := by
    intro h; have := congrArg BitVec.toNat h; rw [hz] at this; simp at this
  rw [ite_eq_right hz0, hz]
  by_cases h0 : y.setWidth 16 = 0
  · rw [ite_eq_left h0]
    have : y.toNat % 2 ^ 16 = 0 := by rw [← hh, h0]; rfl
    rw [this]; decide
  · rw [ite_eq_right h0, hh]
    have hn : y.toNat % 2 ^ 16 ≠ 0 := by
      intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [hh, h]; rfl
    have hn16 : y.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    generalize y.toNat % 2 ^ 16 = n at hn hn16 ⊢
    have hL := Nat.log2_self_le hn
    have hU := Nat.lt_log2_self (n := n)
    have hb : n.log2 < 16 := (Nat.log2_lt hn).mpr (by omega)
    have e1 : 2 ^ (n.log2 + 16) = 2 ^ n.log2 * 65536 := by rw [Nat.pow_add]
    have e2 : 2 ^ (n.log2 + 16 + 1) = 2 ^ n.log2 * 131072 := by
      rw [Nat.pow_add, Nat.pow_add]; omega
    have : (n * 2 ^ 16 + 2 ^ 15).log2 = n.log2 + 16 := by
      rw [Nat.log2_eq_iff (by omega), e1, e2]
      constructor <;> omega
    rw [this]; omega

/-- **The 16-bit `ctz`**: the W register with bit 16 set above the halfword has the halfword's
count of trailing zeros, 16 when it is zero. -/
theorem ctz16 (y : BitVec 32) :
    (y ||| BitVec.twoPow 32 16).ctz = ((y.setWidth 16).ctz).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt := (y.setWidth 16).ctz.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ctz, BitVec.toNat_ctz]
  have hz0 : ¬ (y ||| BitVec.twoPow 32 16) = 0 := by
    intro h; have := congrArg (·.getLsbD 16) h; simp at this
  rw [ite_eq_right hz0]
  have hbit : ∀ j, (y ||| BitVec.twoPow 32 16).toNat.testBit j =
      ((y.getLsbD j) || decide (j = 16)) := by
    intro j; rw [BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
    by_cases h : j = 16
    · simp [h]
    · simp [h]; intro h'; exact absurd h'.symm h
  by_cases h0 : y.setWidth 16 = 0
  · rw [ite_eq_left h0]
    apply Nat.trailingZeros_eq_of_testBit
    · rw [hbit]; simp
    · intro j hj
      rw [hbit]
      have := congrArg (·.getLsbD j) h0
      simp only [BitVec.getLsbD_setWidth] at this
      simp [hj] at this
      simp [this]; omega
  · rw [ite_eq_right h0]
    have hn : (y.setWidth 16).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have ht := Nat.testBit_trailingZeros hn
    have htl := Nat.trailingZeros_lt_of_lt_two_pow hn (y.setWidth 16).isLt
    apply Nat.trailingZeros_eq_of_testBit
    · rw [hbit]
      rw [BitVec.testBit_toNat, BitVec.getLsbD_setWidth] at ht
      simp at ht; simp [ht.2]
    · intro j hj
      rw [hbit]
      have := BitVec.getLsbD_false_of_lt_ctz (x := y.setWidth 16) (i := j)
        (by rw [BitVec.toNat_ctz_of_ne_zero h0]; exact hj)
      rw [BitVec.getLsbD_setWidth] at this
      simp [show j < 16 by omega] at this
      simp [this]; omega

/-! ## Contracts -/

/-- The value `bswap` leaves in `dst`. -/
abbrev bswapValue (w : OpWidth) (src : XReg) (s : MachineData) : BitVec w.bits :=
  byteSwap w (lowBits w.bits (s.regs.getXReg src))

section

variable [PACFunction]

theorem bswap_run (R : SymbolResolver) (w : OpWidth) (dst src : XReg)
    [WellFormedLayout (bswapProg w dst src)] (s : MachineData) :
    Step.Run R (bswapProg w dst src)
      (fun st => st.pc = (bswapProg w dst src).toExecutable.addrOf (bswapProg w dst src).length ∧
        Result dst (bswapValue w src s) s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (bswapProg w dst src).toExecutable.addrOf 0⟩ := by
  cases w
  · refine Step.rev16 (k := 0) rfl ?_
    refine Step.and_imm (k := 1) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg, setRegOrSp_low_reg, getXReg_setXReg_self,
      UInt64.toBitVec_ofBitVec, setXReg_overwrite]
    refine Step.done_result rfl dst _ (by decide) s ?_
    rw [setWidth_setWidth_low _ (by decide), show BitVec.ofInt 32 (Int64.toInt 0xffff) = 0xffff#32
      from rfl, rev16_and, BitVec.setWidth_setWidth (u := 16) (v := 32) (w := 64) (by decide), BitVec.setWidth_setWidth_of_le (k := 16) (l := 32) _ (by decide)]
  · refine Step.rev (k := 0) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg]
    exact Step.done_result rfl dst _ (by decide) s (by rw [revValue_w32])
  · refine Step.rev (k := 0) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg]
    exact Step.done_result rfl dst _ (by decide) s (by rw [revValue_w64])

/-- The value `clz` leaves in `dst`. -/
abbrev clzValue (w : OpWidth) (src : XReg) (s : MachineData) : BitVec w.bits :=
  (lowBits w.bits (s.regs.getXReg src)).clz

theorem clz_run (R : SymbolResolver) (w : OpWidth) (dst src : XReg)
    [WellFormedLayout (clzProg w dst src)] (s : MachineData) :
    Step.Run R (clzProg w dst src)
      (fun st => st.pc = (clzProg w dst src).toExecutable.addrOf (clzProg w dst src).length ∧
        Result dst (clzValue w src s) s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (clzProg w dst src).toExecutable.addrOf 0⟩ := by
  cases w
  · refine Step.lsl_imm (k := 0) (n := 16) (by decide) rfl ?_
    refine Step.orr_imm (k := 1) rfl ?_
    refine Step.clz (k := 2) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg, setRegOrSp_low_reg, getXReg_setXReg_self,
      UInt64.toBitVec_ofBitVec, setXReg_overwrite]
    refine Step.done_result rfl dst _ (by decide) s ?_
    rw [setWidth_setWidth_low _ (by decide), setWidth_setWidth_low _ (by decide),
      show BitVec.ofInt 32 (Int64.toInt 0x8000) = BitVec.twoPow 32 15 from rfl, clz16,
      BitVec.setWidth_setWidth (u := 16) (v := 32) (w := 64) (by decide), BitVec.setWidth_setWidth_of_le (k := 16) (l := 32) _ (by decide)]
  · refine Step.clz (k := 0) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg]
    exact Step.done_result rfl dst _ (by decide) s rfl
  · refine Step.clz (k := 0) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg]
    exact Step.done_result rfl dst _ (by decide) s rfl

/-- The value `ctz` leaves in `dst`. -/
abbrev ctzValue (w : OpWidth) (src : XReg) (s : MachineData) : BitVec w.bits :=
  (lowBits w.bits (s.regs.getXReg src)).ctz

theorem ctz_run (R : SymbolResolver) (w : OpWidth) (dst src : XReg)
    [WellFormedLayout (ctzProg w dst src)] (s : MachineData) :
    Step.Run R (ctzProg w dst src)
      (fun st => st.pc = (ctzProg w dst src).toExecutable.addrOf (ctzProg w dst src).length ∧
        Result dst (ctzValue w src s) s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (ctzProg w dst src).toExecutable.addrOf 0⟩ := by
  cases w
  · refine Step.orr_imm (k := 0) rfl ?_
    refine Step.rbit (k := 1) rfl ?_
    refine Step.clz (k := 2) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg, setRegOrSp_low_reg, getXReg_setXReg_self,
      UInt64.toBitVec_ofBitVec, setXReg_overwrite]
    refine Step.done_result rfl dst _ (by decide) s ?_
    rw [setWidth_setWidth_low _ (by decide), setWidth_setWidth_low _ (by decide),
      show BitVec.ofInt 32 (Int64.toInt 0x10000) = BitVec.twoPow 32 16 from rfl,
      ← BitVec.ctz_eq_reverse_clz, ctz16, BitVec.setWidth_setWidth (u := 16) (v := 32) (w := 64) (by decide),
      BitVec.setWidth_setWidth_of_le (k := 16) (l := 32) _ (by decide)]
  · refine Step.rbit (k := 0) rfl ?_
    refine Step.clz (k := 1) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg, getXReg_setXReg_self,
      UInt64.toBitVec_ofBitVec, setXReg_overwrite]
    refine Step.done_result rfl dst _ (by decide) s ?_
    rw [setWidth_setWidth_low _ (by decide), ← BitVec.ctz_eq_reverse_clz]
  · refine Step.rbit (k := 0) rfl ?_
    refine Step.clz (k := 1) rfl ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg, getXReg_setXReg_self,
      UInt64.toBitVec_ofBitVec, setXReg_overwrite]
    refine Step.done_result rfl dst _ (by decide) s ?_
    rw [setWidth_setWidth_low _ (by decide), ← BitVec.ctz_eq_reverse_clz]

theorem bswap_spec (w : OpWidth) (dst src : XReg) [WellFormedLayout (bswapProg w dst src)] :
    Kraken.FragmentSpec machine.step (bswapProg w dst src) (fun _ => True)
      (fun s s' => Result dst (bswapValue w src s) s s' ∧ (dstClobbers dst).Agree s s') :=
  spec_of_run fun s _ => bswap_run _ w dst src s

theorem clz_spec (w : OpWidth) (dst src : XReg) [WellFormedLayout (clzProg w dst src)] :
    Kraken.FragmentSpec machine.step (clzProg w dst src) (fun _ => True)
      (fun s s' => Result dst (clzValue w src s) s s' ∧ (dstClobbers dst).Agree s s') :=
  spec_of_run fun s _ => clz_run _ w dst src s

theorem ctz_spec (w : OpWidth) (dst src : XReg) [WellFormedLayout (ctzProg w dst src)] :
    Kraken.FragmentSpec machine.step (ctzProg w dst src) (fun _ => True)
      (fun s s' => Result dst (ctzValue w src s) s s' ∧ (dstClobbers dst).Agree s s') :=
  spec_of_run fun s _ => ctz_run _ w dst src s

/-! ## Syntactic properties -/

end

theorem bswap_resolverFree (w : OpWidth) (dst src : XReg) :
    resolverFreeB (bswapProg w dst src) = true := by cases w <;> rfl
theorem clz_resolverFree (w : OpWidth) (dst src : XReg) :
    resolverFreeB (clzProg w dst src) = true := by cases w <;> rfl
theorem ctz_resolverFree (w : OpWidth) (dst src : XReg) :
    resolverFreeB (ctzProg w dst src) = true := by cases w <;> rfl
theorem trap_resolverFree : resolverFreeB trapProg = true := rfl

theorem bswap_keepsSp (w : OpWidth) (dst src : XReg) : keepsSpB (bswapProg w dst src) = true := by
  cases w <;> rfl
theorem clz_keepsSp (w : OpWidth) (dst src : XReg) : keepsSpB (clzProg w dst src) = true := by
  cases w <;> rfl
theorem ctz_keepsSp (w : OpWidth) (dst src : XReg) : keepsSpB (ctzProg w dst src) = true := by
  cases w <;> rfl

/-! ## `trap` -/

section

variable [PACFunction]

/-- **`brk` stops execution**, whatever the program is linked against. -/
theorem brk_stuck {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat} {imm : BitVec 16}
    (R : SymbolResolver) (hk : p[k]? = some (.instr ⟨.W64, .BRK imm⟩)) (s : MachineData)
    (mid : MachineState → Prop) :
    ¬ @step1 _ R p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ mid :=
  Step.brk_stuck R hk s mid

/-- **`trap` does not fall through.** No fall-through contract of `trapProg` has a state
satisfying its precondition: the run stays at the `brk`, whose address is not the end's. -/
theorem trap_no_fallthrough [l : WellFormedLayout trapProg] {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Kraken.FragmentSpec machine.step trapProg P Q)
    (s : MachineData) : ¬ P s := by
  intro hs
  have hrun := h s hs
  change Eventually (machine.step trapProg.toExecutable) _
    ⟨s, trapProg.toExecutable.startAddr⟩ at hrun
  rw [← Kraken.Executable.addrOf_zero] at hrun
  obtain ⟨hpc, -⟩ := Step.eventually_of_brk (R := SymbolResolver.empty) (k := 0) rfl hrun
  have he := Kraken.Program.sizeBefore_eq_of_addrOf_eq trapProg hpc
  have h1 : (Kraken.Program.toExecutable trapProg).sizeBefore 1 =
      (Kraken.Program.toExecutable trapProg).sizeBefore 0 + l.size 0 :=
    Kraken.Executable.sizeBefore_succ (e := trapProg.toExecutable) (n := 0)
      (c := { directive := .instr ⟨.W64, .BRK trapImm⟩, size := l.size 0 })
      (by simp [Kraken.Layout.apply_getElem?]; rfl)
  have hz : 0 < l.size 0 := l.instrSize_pos 0
  have hlen : trapProg.length = 1 := rfl
  rw [hlen] at he
  rw [← he] at h1
  omega

/-! ## As `Verified` fragments -/

/-- `dst := bswap` of the low `w` bits of `src`, zero-extended. -/
def bswap (w : OpWidth) (dst src : XReg) : Verified Unit where
  prog := bswapProg w dst src
  clobbers := dstClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result dst (bswapValue w src s) s s'
  closed := closed_of_nil (by cases w <;> rfl)
  spec l _ := @bswap_spec _ w dst src l

/-- `dst := clz` of the low `w` bits of `src` (`w` at zero), zero-extended. -/
def clz (w : OpWidth) (dst src : XReg) : Verified Unit where
  prog := clzProg w dst src
  clobbers := dstClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result dst (clzValue w src s) s s'
  closed := closed_of_nil (by cases w <;> rfl)
  spec l _ := @clz_spec _ w dst src l

/-- `dst := ctz` of the low `w` bits of `src` (`w` at zero), zero-extended. -/
def ctz (w : OpWidth) (dst src : XReg) : Verified Unit where
  prog := ctzProg w dst src
  clobbers := dstClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result dst (ctzValue w src s) s s'
  closed := closed_of_nil (by cases w <;> rfl)
  spec l _ := @ctz_spec _ w dst src l

/-- `brk #0x3e8`. It does not fall through (`trap_no_fallthrough`), so it has no `Verified`
fall-through contract; it changes nothing (the empty clobbers) before it stops. -/
def trap : VerifiedAsm.Fragment aarch64 Clobbers := { prog := trapProg }

/-- **`trap` as a terminal fragment**: it is at its `brk` at once, with nothing changed. -/
def trapTerminal (G : Type) : Terminal G where
  toFragment := trap
  pre _ _ _ := True
  post _ _ s s' := s' = s
  closed := closed_of_nil rfl
  spec l _ _ _ := .done _ ⟨⟨0, trapImm, rfl, (@Kraken.Executable.addrOf_zero _ _
    (@Kraken.Program.toExecutable _ _ trapProg l.toLayout)).symm⟩, rfl, Clobbers.Agree.refl _ _⟩

end

end Builtin

end AArch64Asm
