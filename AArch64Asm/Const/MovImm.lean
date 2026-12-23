/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Builtin.Spec
public import AArch64Asm.Encode.BitMask

/-!
# Integer constants: `Const.movImm` (AArch64)

`movImm w dst v` puts the `w`-bit constant `v` into `dst` (a W or X register, zero-extended), with
no literal pool (PLAN, *Constant pools*: "Integer constants use `movz`/`movk`/`movn` sequences or
a bitmask-immediate `mov`"). It is AArch64-only: x86-64 loads any constant with one `mov`, and
has no block for it (an `only:` row of `tests/parity.txt`).

**The code** (`movImmProg`), in the preference order of the Arm ARM's `MOV` aliases:

* the halfwords of `v` (`halfword v i`, bits `16i + 15 : 16i`, for the 2 or 4 halfwords of the
  width) that differ from a *background*: `0` for a `movz` sequence, `0xffff` for a `movn`
  sequence, which is chosen when more halfwords are `0xffff` than `0` (`useMovn`);
* the first such halfword (`nonBg`) is set by `movz dst, #h, lsl #16i` (or `movn dst,
  #(0xffff − h), lsl #16i`), which also sets every other halfword to the background, and each
  other one by `movk dst, #h, lsl #16i` (`movProg`). A constant that is all background is one
  `movz dst, #0` or `movn dst, #0`;
* when that takes more than one instruction and `v` is a logical immediate (`orrOk`, the
  encoder's `encodeBitMask`), the single `orr dst, xzr, #v` instead.

So every immediate is encodable: each `movz`/`movk`/`movn` immediate is below 2^16 at a shift of a
multiple of 16 inside the width, and the `orr` one is a bitmask (`AArch64Asm.check` accepts the
code; `tests/A64BuiltinTests.lean` checks it).

**The contract**, for every width, register and value and every well-formed layout: `Result dst
v`, and only `dst` changes. `movImm_run` states it as a run against any resolver (`Step.Run R`),
and `movImm_spec` as a `FragmentSpec` of the unlinked machine (`machine.step`). The proof follows
the bits: after the first instruction and any prefix of the `movk`s, every bit of the register
outside the halfwords still to be set is `v`'s (`Inv`), because the halfwords that are never set
are the background, which the first instruction leaves there (`getLsbD_movz`, `getLsbD_movn`,
`getLsbD_movk`).
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm.Const

open VerifiedAsm
open Emit (ins)

/-! ## The code -/

/-- Halfword `i` of `v`: bits `16i + 15 : 16i`. -/
def halfword {n : Nat} (v : BitVec n) (i : Nat) : Nat := v.toNat / 2 ^ (16 * i) % 2 ^ 16

/-- The number of halfwords of a register: 2 or 4. -/
def halfwords (w : RegWidth) : Nat := w.bits / 16

/-- A `movn` sequence is shorter: more halfwords are all ones than zero. -/
def useMovn (w : RegWidth) (v : BitVec w.bits) : Bool :=
  decide ((List.range (halfwords w)).countP (halfword v · = 0) <
    (List.range (halfwords w)).countP (halfword v · = 0xffff))

/-- The halfword the first instruction leaves everywhere else: all ones after `movn`, zero after
`movz`. -/
def background (neg : Bool) : Nat := if neg then 0xffff else 0

/-- The halfwords to set: those that are not the background. -/
def nonBg (w : RegWidth) (v : BitVec w.bits) (neg : Bool) : List Nat :=
  (List.range (halfwords w)).filter (halfword v · ≠ background neg)

/-- The `movz`/`movk`/`movn` shift of halfword `i`. -/
def movShift : (w : RegWidth) → Nat → MovShift w
  | _, 1 => .LSL16
  | .W64, 2 => .LSL32
  | .W64, 3 => .LSL48
  | _, _ => .LSL0

/-- The first instruction, setting halfword `i` and the background everywhere else. -/
def firstAt (w : RegWidth) (dst : XReg) (v : BitVec w.bits) (neg : Bool) (i : Nat) :
    Kraken.AArch64.Directive :=
  if neg then ins (.MOVN (rz w dst) (.int64 (.ofNat (0xffff - halfword v i))) (movShift w i))
  else ins (.MOVZ (rz w dst) (.int64 (.ofNat (halfword v i))) (movShift w i))

/-- `movk dst, #h, lsl #16i`: halfword `i`. -/
def movkAt (w : RegWidth) (dst : XReg) (v : BitVec w.bits) (i : Nat) : Kraken.AArch64.Directive :=
  ins (.MOVK (rz w dst) (.int64 (.ofNat (halfword v i))) (movShift w i))

/-- The first halfword to set (0 if none) and the rest. -/
def split (l : List Nat) : Nat × List Nat :=
  match l with
  | [] => (0, [])
  | i :: rest => (i, rest)

/-- The `movz`/`movk` (or `movn`/`movk`) sequence. -/
def movProg (w : RegWidth) (dst : XReg) (v : BitVec w.bits) : Code :=
  firstAt w dst v (useMovn w v) (split (nonBg w v (useMovn w v))).1 ::
    (split (nonBg w v (useMovn w v))).2.map (movkAt w dst v)

/-- `v` is a logical immediate of the width, which one `orr` loads. -/
def orrOk (w : RegWidth) (v : BitVec w.bits) : Bool := (Encode.encodeBitMask w v.toNat).isSome

/-- `orr dst, xzr, #v`. -/
def orrProg (w : RegWidth) (dst : XReg) (v : BitVec w.bits) : Code :=
  [ins (.ORR_i (rsp w dst) (.low .XZR w) (.int64 (Int64.ofBitVec (v.setWidth 64))))]

/-- `dst := v`, zero-extended: the `movz`/`movn` sequence, or one `orr` when the sequence would
be longer and `v` is a logical immediate. -/
def movImmProg (w : RegWidth) (dst : XReg) (v : BitVec w.bits) : Code :=
  if 1 < (movProg w dst v).length && orrOk w v then orrProg w dst v else movProg w dst v

/-! ## Bits -/

theorem testBit_65535 (k : Nat) : Nat.testBit 65535 k = decide (k < 16) := by
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem halfword_lt {n : Nat} (v : BitVec n) (i : Nat) : halfword v i < 2 ^ 16 :=
  Nat.mod_lt _ (by decide)

/-- Bit `j` of `v` is bit `j % 16` of its halfword `j / 16`. -/
theorem getLsbD_halfword {n : Nat} (v : BitVec n) (j : Nat) :
    v.getLsbD j = (halfword v (j / 16)).testBit (j % 16) := by
  rw [halfword, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat]
  simp only [show j % 16 < 16 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
  congr 1; omega

/-- The immediate of a `movz`/`movk`: a halfword below 2^16, read back. -/
theorem ofInt_halfword (w : RegWidth) {h : Nat} (hh : h < 2 ^ 16) :
    BitVec.ofInt w.bits (Int64.ofNat h).toInt = BitVec.ofNat w.bits h := by
  rw [Int64.toInt_ofNat_of_lt (by omega), BitVec.ofInt_natCast]

/-- A bit of `(h & 0xffff) << s`: bit `j - s` of `h` inside the halfword at `s`, else zero. -/
theorem getLsbD_movz {w : Nat} (h s j : Nat) :
    ((BitVec.ofNat w h &&& 0xFFFF#w) <<< s).getLsbD j =
      (decide (j < w) && decide (s ≤ j) && decide (j < s + 16) && h.testBit (j - s)) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, testBit_65535]
  by_cases h1 : j < w
  · have h4 : j - s < w := by omega
    by_cases h2 : s ≤ j
    · have h5 : ¬ j < s := by omega
      by_cases h3 : j < s + 16
      · have h6 : j - s < 16 := by omega
        simp [h1, h2, h3, h4, h5, h6]
      · have h6 : ¬ j - s < 16 := by omega
        simp [h1, h2, h3, h4, h5, h6]
    · have h5 : j < s := by omega
      simp [h1, h2, h5]
  · simp [h1]

/-- The same inside the register, as a choice. -/
theorem getLsbD_movz' {w : Nat} (h s j : Nat) (hj : j < w) :
    ((BitVec.ofNat w h &&& 0xFFFF#w) <<< s).getLsbD j =
      if s ≤ j ∧ j < s + 16 then h.testBit (j - s) else false := by
  rw [getLsbD_movz]
  by_cases h2 : s ≤ j <;> by_cases h3 : j < s + 16 <;> simp [hj, h2, h3]

/-- A bit of the `movk` mask `0xffff << s`. -/
theorem getLsbD_mask {w : Nat} (s j : Nat) (hj : j < w) :
    (0xFFFF#w <<< s).getLsbD j = decide (s ≤ j ∧ j < s + 16) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, testBit_65535, hj, decide_true,
    Bool.true_and]
  by_cases h2 : s ≤ j
  · have h5 : ¬ j < s := by omega
    have h4 : j - s < w := by omega
    by_cases h3 : j < s + 16
    · have h6 : j - s < 16 := by omega
      simp [h2, h3, h4, h5, h6]
    · have h6 : ¬ j - s < 16 := by omega
      simp [h2, h3, h4, h5, h6]
  · have h5 : j < s := by omega
    simp [h2, h5]

/-- A bit of the immediate `movk` leaves: the new halfword's at `s`, the old value's elsewhere. -/
theorem getLsbD_movk {w : Nat} (x : BitVec w) (h s j : Nat) (hj : j < w) :
    ((x &&& ~~~(0xFFFF#w <<< s)) ||| ((BitVec.ofNat w h &&& 0xFFFF#w) <<< s)).getLsbD j =
      if s ≤ j ∧ j < s + 16 then h.testBit (j - s) else x.getLsbD j := by
  rw [BitVec.getLsbD_or, getLsbD_movz' _ _ _ hj, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_mask _ _ hj]
  by_cases h : s ≤ j ∧ j < s + 16 <;> simp [h, hj]

/-- `0xffff - h` has the complement bits of `h` in its low 16. -/
theorem testBit_ffff_sub {h k : Nat} (hh : h < 2 ^ 16) (hk : k < 16) :
    (65535 - h).testBit k = !h.testBit k := by
  have e : (~~~(BitVec.ofNat 16 h)).toNat = 65535 - h := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]
  rw [← e, BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  simp [hk]

/-- `movn`'s value at halfword `i` (shift `s`): `~~~(0xffff - h << s)` has `h`'s bits there and
ones elsewhere. -/
theorem getLsbD_movn {w : Nat} {h : Nat} (hh : h < 2 ^ 16) (s j : Nat) (hj : j < w) :
    (~~~((BitVec.ofNat w (65535 - h) &&& 0xFFFF#w) <<< s)).getLsbD j =
      if s ≤ j ∧ j < s + 16 then h.testBit (j - s) else true := by
  rw [BitVec.getLsbD_not, getLsbD_movz]
  simp only [hj, decide_true, Bool.true_and]
  by_cases h2 : s ≤ j <;> by_cases h3 : j < s + 16 <;> simp [h2, h3]
  rw [testBit_ffff_sub hh (by omega)]

theorem movShift_toNat {w : RegWidth} {i : Nat} (hi : i < halfwords w) :
    (movShift w i).toNat = 16 * i := by
  cases w
  · have hi : i < 2 := hi
    rcases i with _ | _ | i <;> first | rfl | omega
  · have hi : i < 4 := hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

/-- Halfword `i` covers bits `[16i, 16i + 16)`. -/
theorem halfword_window (i j : Nat) : (16 * i ≤ j ∧ j < 16 * i + 16) ↔ j / 16 = i := by omega

/-- The halfword of a bit of the register is one of its halfwords. -/
theorem div16_lt {w : RegWidth} {j : Nat} (hj : j < w.bits) : j / 16 < halfwords w := by
  cases w
  · have : j < 32 := hj
    show j / 16 < 2; omega
  · have : j < 64 := hj
    show j / 16 < 4; omega

/-- A halfword equal to the background has the background's bits. -/
theorem testBit_background {n : Nat} {v : BitVec n} {neg : Bool} {j : Nat}
    (h : halfword v (j / 16) = background neg) : v.getLsbD j = neg := by
  rw [getLsbD_halfword, h]
  cases neg
  · simp [background]
  · simp only [background, ite_true, testBit_65535]; simp; omega

/-! ## The sequence -/

/-- The invariant: every bit of `x` outside the halfwords in `rest` is `v`'s. -/
def Inv {w : RegWidth} (v x : BitVec w.bits) (rest : List Nat) : Prop :=
  ∀ j < w.bits, j / 16 ∉ rest → x.getLsbD j = v.getLsbD j

section

variable [PACFunction]

/-- **The `movk`s.** From a state where `dst` holds `x` with the invariant for `l`, the `movk`s of
`l` at index `k` of `p` (the program's last directives) end with `dst = v`. -/
theorem movks_run (R : SymbolResolver) {p : Kraken.AArch64.Program} [WellFormedLayout p]
    (w : RegWidth) (dst : XReg) (v : BitVec w.bits) (s : MachineData) :
    ∀ (l : List Nat) (k : Nat) (x : BitVec w.bits), k + l.length = p.length →
      p.drop k = l.map (movkAt w dst v) → (∀ i ∈ l, i < halfwords w) → Inv v x l →
      Step.Run R p (fun st => st.pc = p.toExecutable.addrOf p.length ∧
          Result dst v s st.data ∧ (dstClobbers dst).Agree s st.data)
        ⟨{ s with regs := s.regs.setXReg dst (x.setWidth 64) }, p.toExecutable.addrOf k⟩
  | [], k, x, hlen, _, _, hinv => by
    have hk : k = p.length := by simpa using hlen
    have hx : x = v := BitVec.eq_of_getLsbD_eq fun j hj => hinv j hj (by simp)
    exact Step.done_result hk dst v (regWidth_bits_le w) s (by rw [hx])
  | i :: l, k, x, hlen, hd, hl, hinv => by
    have hk : p[k]? = some (movkAt w dst v i) := by
      have := congrArg (·[0]?) hd
      simpa only [List.getElem?_drop, Nat.add_zero, List.map_cons, List.getElem?_cons_zero]
        using this
    have hi := hl i List.mem_cons_self
    refine Step.movk hk ?_
    simp only [getRegOrZr_low_reg, setRegOrZr_low_reg, getXReg_setXReg_self,
      UInt64.toBitVec_ofBitVec, setXReg_overwrite, setWidth_setWidth_low _ (regWidth_bits_le w),
      ofInt_halfword w (halfword_lt v i)]
    refine movks_run R w dst v s l (k + 1) _ (by simp at hlen; omega) ?_
      (fun i' h' => hl i' (List.mem_cons_of_mem _ h')) ?_
    · rw [← List.drop_drop, hd]; rfl
    · intro j hj hn
      rw [getLsbD_movk _ _ _ _ hj, movShift_toNat hi]
      simp only [halfword_window]
      split
      · rename_i he
        rw [getLsbD_halfword v j, he]; congr 1; omega
      · rename_i he
        exact hinv j hj (by simp only [List.mem_cons, not_or]; exact ⟨he, hn⟩)

end

theorem mem_nonBg {w : RegWidth} {v : BitVec w.bits} {neg : Bool} {i : Nat} :
    i ∈ nonBg w v neg ↔ i < halfwords w ∧ halfword v i ≠ background neg := by
  simp [nonBg]

/-- What `split` leaves: the first halfword to set is in range, the rest are, and every other
halfword is the background. -/
theorem split_spec (w : RegWidth) (v : BitVec w.bits) (neg : Bool) :
    (split (nonBg w v neg)).1 < halfwords w ∧
    (∀ i ∈ (split (nonBg w v neg)).2, i < halfwords w) ∧
    ∀ i < halfwords w, i ≠ (split (nonBg w v neg)).1 → i ∉ (split (nonBg w v neg)).2 →
      halfword v i = background neg := by
  have h0 : 0 < halfwords w := by cases w <;> decide
  generalize hn : nonBg w v neg = l
  have hmem : ∀ i, i ∈ l ↔ i < halfwords w ∧ halfword v i ≠ background neg := by
    intro i; rw [← hn, mem_nonBg]
  cases l with
  | nil =>
    refine ⟨h0, fun _ h => (by cases h), fun i hi _ _ => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact absurd ((hmem i).mpr ⟨hi, hne⟩) (by simp)
  | cons i0 rest =>
    refine ⟨((hmem i0).mp List.mem_cons_self).1,
      fun i h => ((hmem i).mp (List.mem_cons_of_mem _ h)).1, fun i hi h1 h2 => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact absurd ((hmem i).mpr ⟨hi, hne⟩) (by simp [split] at h1 h2; simp [h1, h2])

section

variable [PACFunction]

theorem movProg_run (R : SymbolResolver) (w : RegWidth) (dst : XReg) (v : BitVec w.bits)
    [WellFormedLayout (movProg w dst v)] (s : MachineData) :
    Step.Run R (movProg w dst v)
      (fun st => st.pc = (movProg w dst v).toExecutable.addrOf (movProg w dst v).length ∧
        Result dst v s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (movProg w dst v).toExecutable.addrOf 0⟩ := by
  obtain ⟨hi0, hrest, hbg⟩ := split_spec w v (useMovn w v)
  have hd : (movProg w dst v).drop 1 = (split (nonBg w v (useMovn w v))).2.map (movkAt w dst v) :=
    rfl
  have hinv (x : BitVec w.bits) (hx : ∀ j < w.bits, j / 16 = (split (nonBg w v (useMovn w v))).1 →
      x.getLsbD j = v.getLsbD j)
      (hb : ∀ j < w.bits, j / 16 ≠ (split (nonBg w v (useMovn w v))).1 → x.getLsbD j = useMovn w v) :
      Inv v x (split (nonBg w v (useMovn w v))).2 := by
    intro j hj hn
    by_cases he : j / 16 = (split (nonBg w v (useMovn w v))).1
    · exact hx j hj he
    · rw [hb j hj he, testBit_background (hbg _ (div16_lt hj) he hn)]
  have hk0 : (movProg w dst v)[0]? = some (firstAt w dst v (useMovn w v)
      (split (nonBg w v (useMovn w v))).1) := rfl
  have hlen : 1 + (split (nonBg w v (useMovn w v))).2.length = (movProg w dst v).length := by
    simp [movProg]; omega
  generalize (split (nonBg w v (useMovn w v))).1 = i0 at hi0 hk0 hinv
  generalize (split (nonBg w v (useMovn w v))).2 = rest at hrest hd hinv hlen
  unfold firstAt at hk0
  split at hk0
  · rename_i hneg
    refine Step.movn hk0 ?_
    simp only [setRegOrZr_low_reg, ofInt_halfword w (show 65535 - halfword v i0 < 2 ^ 16 by omega)]
    refine movks_run R w dst v s rest 1 _ hlen hd hrest (hinv _ (fun j hj he => ?_) (fun j hj he => ?_))
    · rw [getLsbD_movn (halfword_lt v i0) _ _ hj, movShift_toNat hi0]
      simp only [halfword_window, he, ite_true]
      rw [getLsbD_halfword v j, he]; congr 1; omega
    · rw [getLsbD_movn (halfword_lt v i0) _ _ hj, movShift_toNat hi0]
      simp only [halfword_window, he, ite_false, hneg]
  · rename_i hneg
    refine Step.movz hk0 ?_
    simp only [setRegOrZr_low_reg, ofInt_halfword w (halfword_lt v i0)]
    refine movks_run R w dst v s rest 1 _ hlen hd hrest (hinv _ (fun j hj he => ?_) (fun j hj he => ?_))
    · rw [getLsbD_movz' _ _ _ hj, movShift_toNat hi0]
      simp only [halfword_window, he, ite_true]
      rw [getLsbD_halfword v j, he]; congr 1; omega
    · rw [getLsbD_movz' _ _ _ hj, movShift_toNat hi0]
      simp only [Bool.not_eq_true] at hneg
      simp only [halfword_window, he, ite_false, hneg]

end

/-- The immediate of `orr dst, xzr, #v`, read back. -/
theorem ofInt_orrImm (w : RegWidth) (v : BitVec w.bits) :
    BitVec.ofInt w.bits (Int64.ofBitVec (v.setWidth 64)).toInt = v := by
  cases w
  · show BitVec.ofInt 32 (v.setWidth 64).toInt = v
    have hv := v.isLt
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_setWidth_64 v (by decide)]; simp at hv ⊢; omega),
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, setWidth_setWidth_low _ (by decide)]
  · show BitVec.ofInt 64 (v.setWidth 64).toInt = v
    rw [BitVec.setWidth_eq, BitVec.ofInt_toInt]

section

variable [PACFunction]

theorem orrProg_run (R : SymbolResolver) (w : RegWidth) (dst : XReg) (v : BitVec w.bits)
    [WellFormedLayout (orrProg w dst v)] (s : MachineData) :
    Step.Run R (orrProg w dst v)
      (fun st => st.pc = (orrProg w dst v).toExecutable.addrOf (orrProg w dst v).length ∧
        Result dst v s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (orrProg w dst v).toExecutable.addrOf 0⟩ := by
  refine Step.orr_imm (k := 0) rfl ?_
  simp only [getRegOrZr_low_xzr, setRegOrSp_low_reg, ofInt_orrImm]
  exact Step.done_result rfl dst v (regWidth_bits_le w) s
    (by rw [show (0 : BitVec w.bits) ||| v = v from BitVec.eq_of_getLsbD_eq fun _ _ => by simp])

theorem movImm_run (R : SymbolResolver) (w : RegWidth) (dst : XReg) (v : BitVec w.bits)
    [WellFormedLayout (movImmProg w dst v)] (s : MachineData) :
    Step.Run R (movImmProg w dst v)
      (fun st => st.pc = (movImmProg w dst v).toExecutable.addrOf (movImmProg w dst v).length ∧
        Result dst v s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (movImmProg w dst v).toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Code), q = movImmProg w dst v → ∀ [WellFormedLayout q],
      Step.Run R q (fun st => st.pc = q.toExecutable.addrOf q.length ∧
        Result dst v s st.data ∧ (dstClobbers dst).Agree s st.data) ⟨s, q.toExecutable.addrOf 0⟩ := by
    intro q hq _
    unfold movImmProg at hq
    split at hq <;> subst hq
    · exact orrProg_run R w dst v s
    · exact movProg_run R w dst v s
  exact key _ rfl

theorem movImm_spec (w : RegWidth) (dst : XReg) (v : BitVec w.bits)
    [WellFormedLayout (movImmProg w dst v)] :
    Kraken.FragmentSpec machine.step (movImmProg w dst v) (fun _ => True)
      (fun s s' => Result dst v s s' ∧ (dstClobbers dst).Agree s s') :=
  spec_of_run fun s _ => movImm_run _ w dst v s

end

theorem movImm_resolverFree (w : RegWidth) (dst : XReg) (v : BitVec w.bits) :
    resolverFreeB (movImmProg w dst v) = true := by
  unfold movImmProg movProg
  split
  · rfl
  · simp only [resolverFreeB, List.all_cons, List.all_map]
    refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun _ _ => rfl⟩
    unfold firstAt; split <;> rfl

theorem movImm_keepsSp (w : RegWidth) (dst : XReg) (v : BitVec w.bits) :
    keepsSpB (movImmProg w dst v) = true := by
  unfold movImmProg movProg
  split
  · rfl
  · simp only [keepsSpB, List.all_cons, List.all_map]
    refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun _ _ => rfl⟩
    unfold firstAt; split <;> rfl

theorem movImm_closed (w : RegWidth) (dst : XReg) (v : BitVec w.bits) :
    (movImmProg w dst v).flatMap Directive.usedLabels = [] := by
  unfold movImmProg movProg
  split
  · rfl
  · simp only [List.flatMap_cons, List.flatMap_map]
    rw [show (firstAt w dst v (useMovn w v) (split (nonBg w v (useMovn w v))).1).usedLabels = [] by
      unfold firstAt; split <;> rfl]
    rw [List.nil_append, List.flatMap_eq_nil_iff]
    intro _ _; rfl

section

variable [PACFunction]

/-- `dst := v`, the `w`-bit constant zero-extended. -/
def movImm (w : RegWidth) (dst : XReg) (v : BitVec w.bits) : Verified Unit where
  prog := movImmProg w dst v
  clobbers := dstClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result dst v s s'
  closed := closed_of_nil (movImm_closed w dst v)
  spec l _ := @movImm_spec _ w dst v l

end

end AArch64Asm.Const
