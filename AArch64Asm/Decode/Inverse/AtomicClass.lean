/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Spec.Atomic
public import AArch64Asm.Decode.Inverse.Atomic
public import AArch64Asm.Check

/-!
# The class theorems of the atomic forms

Milestone 20, step 20.6b: the decoder and the checker on the whole classes of step 20.5's
forms, against the Arm ARM's tables of `AArch64Asm.Decode.Spec.Atomic`. They replace the
executable exhaustive gate of the encoding oracle (step 20.6), which checked the barrier class
and the `casp` words with `Rt2 = 11111` word by word; these cover every word of the three
classes, every `Rt2` included (of "Atomic memory operations", the integer slice, `VR = 0`;
the `VR = 1` forms are outside step 20.5), and every typed instruction.

**Statement 1, raw words** (`x < 2 ^ 32`).
* *Dispatch.* `singleOther_split`: the load/store class `singleOther` splits by bit 21 and bits
  11:10 into five domains, of which the atomic memory operations are one (bit 21 set, bits
  11:10 clear); the register-offset neighbour `prfm plil3keep, [x22, wzr, sxtw]`
  (`0xf8bfcacc`) is in another. `system_barrierClass`: the "Barriers" words in `system`.
* *Class.* `decodeNat_exclClass`, `decodeNat_lseClass` and `decodeNat_barrierClass`: the
  decoder reads every word of a class as the class's table at its fields (`exclSpec`,
  `lseSpec`, `barrierSpec`).
* *Reverse.* `decoded_spec`: every word of the three classes the decoder reads is a form of
  step 20.5, `legal`, whose `specWord` is the word. So `checkInstr_decoded`: the checker gives
  it back, one word with no fixup, exactly under the feature lists with its `specFeatures`,
  and `checkInstr_decoded_eq`: under the others it refuses it as `featureDisabled` of the
  first missing one.

**Statement 2, typed instructions** (`atomicForm i`, each of the 34 constructors).
`checkInstr_ok_spec`: the checker accepts `i` with `f` exactly when `legal i`, `specFeatures
i ⊆ fs` and `f` is the one word `specWord i`. `checkInstr_legal`: a `legal` one is refused
only as `featureDisabled` of the first feature of `specFeatures i` the list lacks.
`checkInstr_illegal`: one that is not is refused as `unencodable` of the error `refusal`
fixes (`invalidOperands` for `casp`, `pairOverlap` and `statusOverlap` for the exclusives),
under every feature list. `checkInstr_casp` is `casp`'s case: its second registers have no
field in the word, and `legal` makes them the next registers.

**Proofs.** No `native_decide` and no monolithic `decide` over words. The class theorems
case-split the small fields (`size`, `o2`, `L`, `o1`, `o0`; `size`, `o3`, `opc`; `op2`) and
keep the register fields symbolic: each row closes by `simp` and `omega`. The barrier class
reads the decoder's mask tests as fields (`and_run`), with `CRm` and `Rt` symbolic. The words
come back from their fields by `field_eq_div` and `omega` (`excl_pack`, `lse_pack`,
`barrier_pack`), and the encoder's `|||` words are the tables' sums (`exclWord_eq`,
`lseWord_eq`). The typed side unfolds each encoder arm and its `require`.
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse.AtomicClass

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open AArch64Asm.Decode.Spec
open AArch64Asm.Decode.Inverse.Atomic
open VerifiedAsm.Encode (Fragment)

/-! ## Operands and words -/

/-- `xreg`'s numbering below 31 (`xreg_xregNum`'s converse). -/
theorem xregNum_xreg : ∀ n, n < 31 → xregNum (xreg n) = n := by decide

/-- A register field read in a zero-register position has its own number. -/
theorem zrNum_zr {w : RegWidth} {n : Nat} (h : n < 32) : zrNum (zr w n) = n := by
  unfold zr; split
  · simp [zrNum, xregNum_xreg _ ‹_›]
  · simp [zrNum]; omega

/-- A register field read in an `sp` position has its own number. -/
theorem spNum_sp {w : RegWidth} {n : Nat} (h : n < 32) : spNum (sp w n) = n := by
  unfold sp; split
  · simp [spNum, xregNum_xreg _ ‹_›]
  · simp [spNum]; omega

/-- The decoder's `xreg` is the table's numbering: `gprs[n]` for `n < 31`. -/
theorem gprs_xreg : ∀ n, n < 31 → gprs[n]? = some (xreg n) := by decide

/-- The encoder's `xregNum` is the table's numbering. -/
theorem xregNum_eq (r : XReg) : xregNum r = gprs.idxOf r := by cases r <;> decide

theorem gprs_length : gprs.length = 31 := rfl

/-- The decoder's register reader in a zero-register position is the table's. -/
theorem zr_eq (w : RegWidth) (n : Nat) : zr w n = gprZr w n := by
  unfold zr gprZr
  by_cases h : n < 31
  · simp [h, gprs_xreg n h]
  · have : gprs[n]? = none := List.getElem?_eq_none (by rw [gprs_length]; omega)
    simp [h, this]

/-- The decoder's register reader in a stack-pointer position is the table's. -/
theorem sp_eq (w : RegWidth) (n : Nat) : sp w n = gprSp w n := by
  unfold sp gprSp
  by_cases h : n < 31
  · simp [h, gprs_xreg n h]
  · have : gprs[n]? = none := List.getElem?_eq_none (by rw [gprs_length]; omega)
    simp [h, this]

/-- The encoder's register number in a zero-register position is the table's. -/
theorem zrNum_eq {w : RegWidth} (r : RegOrZr w) : zrNum r = gprNo r := by
  rcases r with ⟨_ | _, _⟩ <;> simp [zrNum, gprNo, xregNum_eq]

/-- The encoder's register number in a stack-pointer position is the table's. -/
theorem spNum_eq {w : RegWidth} (r : RegOrSp w) : spNum r = baseNo r := by
  rcases r with ⟨_ | _, _⟩ <;> simp [spNum, baseNo, xregNum_eq]

theorem gprNo_lt {w : RegWidth} (r : RegOrZr w) : gprNo r < 32 := zrNum_eq r ▸ zrNum_lt r

theorem baseNo_lt {w : RegWidth} (r : RegOrSp w) : baseNo r < 32 := spNum_eq r ▸ spNum_lt r

theorem gprNo_gprZr {w : RegWidth} {n : Nat} (h : n < 32) : gprNo (gprZr w n) = n := by
  rw [← zr_eq, ← zrNum_eq, zrNum_zr h]

theorem baseNo_gprSp {w : RegWidth} {n : Nat} (h : n < 32) : baseNo (gprSp w n) = n := by
  rw [← sp_eq, ← spNum_eq, spNum_sp h]

/-- A word of the exclusive class is `exclPack` of its fields. -/
theorem excl_pack {x : Nat} (hx : x < 2 ^ 32) (h : field x 24 6 = 0x08) :
    x = exclPack (field x 30 2) (field x 23 1) (field x 22 1) (field x 21 1) (field x 16 5)
      (field x 15 1) (field x 10 5) (field x 5 5) (field x 0 5) := by
  simp only [field_eq_div, exclPack] at *; omega

/-- A word of the atomic memory operations is `lsePack` of its fields. -/
theorem lse_pack {x : Nat} (hx : x < 2 ^ 32) (h : field x 24 6 = 0x38) (h21 : field x 21 1 = 1)
    (hk : field x 10 2 = 0) :
    x = lsePack (field x 30 2) (field x 23 1) (field x 22 1) (field x 16 5) (field x 15 1)
      (field x 12 3) (field x 5 5) (field x 0 5) := by
  simp only [field_eq_div, lsePack] at *; omega

/-- A word of the barrier class is `barrierPack` of its fields. -/
theorem barrier_pack {x : Nat} (hx : x < 2 ^ 32) (h : field x 12 20 = 0xD5033) :
    x = barrierPack (field x 8 4) (field x 5 3) (field x 0 5) := by
  simp only [field_eq_div, barrierPack] at *; omega

/-- The encoder's exclusive-class word of fields that fit is `exclPack`'s. -/
theorem exclWord_eq {size o2 l o1 rs o0 rt2 rn rt : Nat} (hsize : size < 4) (ho2 : o2 < 2)
    (hl : l < 2) (ho1 : o1 < 2) (hrs : rs < 32) (ho0 : o0 < 2) (hrt2 : rt2 < 32) (hrn : rn < 32)
    (hrt : rt < 32) :
    exclWord size o2 l o1 rs o0 rt2 rn rt = exclPack size o2 l o1 rs o0 rt2 rn rt := by
  rw [excl_pack (exclWord_lt hsize ho2 hl ho1 hrs ho0 hrt2 hrn hrt)
    (by unfold exclWord; word_fields)]
  unfold exclWord; word_fields

/-- The encoder's atomic-memory word of fields that fit is `lsePack`'s. -/
theorem lseWord_eq {size a r rs o3 opc rn rt : Nat} (hsize : size < 4) (ha : a < 2) (hr : r < 2)
    (hrs : rs < 32) (ho3 : o3 < 2) (hopc : opc < 8) (hrn : rn < 32) (hrt : rt < 32) :
    lseWord size a r rs o3 opc rn rt = lsePack size a r rs o3 opc rn rt := by
  rw [lse_pack (lseWord_lt hsize ha hr hrs ho3 hopc hrn hrt) (by unfold lseWord; word_fields)
    (by unfold lseWord; word_fields) (by unfold lseWord; word_fields)]
  unfold lseWord; word_fields

/-! ## Statement 1: dispatch and class -/

/-- The decoder's exclusive class is the Arm ARM's table, row by row. -/
theorem exclFields_eq {size o2 l o1 rs o0 rt2 rn rt : Nat} (hsize : size < 4) (ho2 : o2 < 2)
    (hl : l < 2) (ho1 : o1 < 2) (ho0 : o0 < 2) :
    exclFields size o2 l o1 rs o0 rt2 rn rt = exclSpec size o2 l o1 rs o0 rt2 rn rt := by
  rcases (by omega : o2 = 0 ∨ o2 = 1) with rfl | rfl <;>
  rcases (by omega : o1 = 0 ∨ o1 = 1) with rfl | rfl <;>
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
  rcases (by omega : o0 = 0 ∨ o0 = 1) with rfl | rfl <;>
  rcases (by omega : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3) with rfl | rfl | rfl | rfl <;>
  simp [exclFields, exclSpec, onlyIf, sized, bySz, zr_eq, sp_eq, loadExclOp, storeExclOp,
    loadExclPairOp, storeExclPairOp, casOp, caspOp, orderedOp, atomicOrder, ordering] <;>
  ((repeat' split) <;> first | rfl | (exfalso; omega))

/-- The decoder's ordering of two bits is the table's. -/
theorem atomicOrder_eq {a r : Nat} (ha : a < 2) (hr : r < 2) : atomicOrder a r = ordering a r := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl

/-- The decoder's atomic memory operations are the Arm ARM's table, row by row. -/
theorem lseFields_eq {size a r rs o3 opc rn rt : Nat} (hsize : size < 4) (ha : a < 2)
    (hr : r < 2) (ho3 : o3 < 2) (hopc : opc < 8) :
    lseFields size a r rs o3 opc rn rt = lseSpec size a r rs o3 opc rn rt := by
  rw [lseFields, atomicOrder_eq ha hr]
  rcases (by omega : o3 = 0 ∨ o3 = 1) with rfl | rfl <;>
  rcases (by omega : opc = 0 ∨ opc = 1 ∨ opc = 2 ∨ opc = 3 ∨ opc = 4 ∨ opc = 5 ∨ opc = 6 ∨
    opc = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3) with rfl | rfl | rfl | rfl <;>
  simp [lseSpec, onlyIf, sized, atomicOp, lseOp, ldaprOp, zr_eq, sp_eq]

/-- The decoder's `dmb` options are the Arm ARM's. -/
theorem barrierOp_eq : ∀ n, n < 16 → barrierOp n = dmbOption n := by decide

/-- `singleOther`'s "register offset" branch (bit 21 set, bits 11:10 = `10`). -/
def regOffsetRead (x : Nat) : Option Instr := do
  let size := field x 30 2
  let option := field x 13 3
  let type ← memExtendType option
  let amount ← memExtendAmount size (field x 12 1)
  let rm := field x 16 5
  let reg : RegOrZrW := if option % 4 = 3 then ⟨.W64, zr .W64 rm⟩ else ⟨.W32, zr .W32 rm⟩
  singleOp size (field x 22 2) (field x 0 5) ⟨sp .W64 (field x 5 5), .reg ⟨reg, ⟨type, amount⟩⟩⟩

/-- `singleOther`'s `imm9` branches (bit 21 clear; bits 11:10 = `00` unscaled, `01`
post-indexed, `11` pre-indexed). -/
def imm9Read (x : Nat) : Option Instr := do
  let size := field x 30 2
  let opc := field x 22 2
  let rn := field x 5 5
  let rt := field x 0 5
  let kind := field x 10 2
  let off := imm (sext (field x 12 9) 9)
  if kind = 0 then unscaledOp size opc rt ⟨sp .W64 rn, off⟩
  else do
    guard (!(size = 3 ∧ opc = 2) ∧ writebackOk rn [rt])
    singleOp size opc rt ⟨sp .W64 rn, .imm ⟨off, some (if kind = 1 then .Post else .Pre)⟩⟩

/-- The load/store class `singleOther` (bits 29:24 = `111000`) by bit 21 and bits 11:10
(`k`): five domains, of which the atomic memory operations are bit 21 set and `k = 00`. -/
theorem singleOther_split {x : Nat} :
    (field x 21 1 = 1 → field x 10 2 = 0 → singleOther x = atomicMem x) ∧
    (field x 21 1 = 1 → field x 10 2 = 2 → singleOther x = regOffsetRead x) ∧
    (field x 21 1 = 1 → (field x 10 2 = 1 ∨ field x 10 2 = 3) → singleOther x = none) ∧
    (field x 21 1 = 0 → field x 10 2 = 2 → singleOther x = none) ∧
    (field x 21 1 = 0 → field x 10 2 ≠ 2 → singleOther x = imm9Read x) := by
  refine ⟨fun h21 hk => ?_, fun h21 hk => ?_, fun h21 hk => ?_, fun h21 hk => ?_,
    fun h21 hk => ?_⟩
  · simp [singleOther, h21, hk]
  · simp [singleOther, regOffsetRead, h21, hk]; rfl
  · rcases hk with hk | hk <;> simp [singleOther, h21, hk, guard]
  · simp [singleOther, h21, hk]
  · simp [singleOther, imm9Read, h21, hk]

/-- **Statement 1, dispatch and class: the exclusive class.** Every word with bits 29:24 =
`001000` decodes as `exclSpec` of its fields, at every value of every register field. -/
theorem decodeNat_exclClass {x : Nat} (h : field x 24 6 = 0x08) :
    decodeNat x = exclSpec (field x 30 2) (field x 23 1) (field x 22 1) (field x 21 1)
      (field x 16 5) (field x 15 1) (field x 10 5) (field x 5 5) (field x 0 5) := by
  rw [decodeNat_exclusive h, exclusive]
  exact exclFields_eq (field_lt ..) (field_lt ..) (field_lt ..) (field_lt ..) (field_lt ..)

/-- **Statement 1, dispatch and class: "Atomic memory operations".** -/
theorem decodeNat_lseClass {x : Nat} (h : field x 24 6 = 0x38) (h21 : field x 21 1 = 1)
    (hk : field x 10 2 = 0) :
    decodeNat x = lseSpec (field x 30 2) (field x 23 1) (field x 22 1) (field x 16 5)
      (field x 15 1) (field x 12 3) (field x 5 5) (field x 0 5) := by
  rw [decodeNat_singleOther h, (singleOther_split).1 h21 hk, atomicMem]
  exact lseFields_eq (field_lt ..) (field_lt ..) (field_lt ..) (field_lt ..) (field_lt ..)

/-- "Barriers" (bits 31:12 = `0xD5033`) in `system`: `barrierSpec` of its fields. -/
theorem system_barrierClass {x : Nat} (hx : x < 2 ^ 32) (h : field x 12 20 = 0xD5033) :
    system x = barrierSpec (field x 8 4) (field x 5 3) (field x 0 5) := by
  have hm : x &&& 0xFFFFF000 = 0xD5033000 := by
    rw [show (0xFFFFF000 : Nat) = (2 ^ 20 - 1) <<< 12 by decide, and_run, h]; rfl
  have hdmb : x &&& 0xFFFFF0FF = 0xD50330BF ↔ field x 0 8 = 0xBF := by
    rw [show (0xFFFFF0FF : Nat) = (2 ^ 20 - 1) <<< 12 ||| (2 ^ 8 - 1) <<< 0 by decide,
      Nat.and_or_distrib_left, and_run, and_run, h, Nat.shiftLeft_zero,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.lt_of_lt_of_le (field_lt x 0 8) (by decide))]
    simp only [Nat.shiftLeft_eq]; omega
  simp (disch := first | (apply and_conflict hm; decide) | (apply ne_of_and hm; decide))
    only [system, ite_eq_right]
  simp only [hdmb, barrierOp_eq _ (Nat.lt_of_lt_of_eq (field_lt x 8 4) rfl)]
  have hx' := barrier_pack hx h
  have h8 : field x 0 8 = field x 5 3 * 32 + field x 0 5 := by simp only [field_eq_div]; omega
  have := field_lt x 8 4; have := field_lt x 5 3; have := field_lt x 0 5
  rw [h8]
  clear hdmb hm h8
  generalize field x 8 4 = crm at *
  generalize field x 5 3 = op2 at *
  generalize field x 0 5 = rt at *
  subst hx'
  clear h hx
  simp only [barrierPack, Nat.reducePow] at *
  have e1 : 872499 * 4096 + crm * 256 + op2 * 32 + rt = 0xD5033F5F ↔
      crm = 15 ∧ op2 = 2 ∧ rt = 31 := by omega
  have e2 : op2 * 32 + rt = 0xBF ↔ op2 = 5 ∧ rt = 31 := by omega
  simp only [e1, e2]
  rcases (by omega : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨
    op2 = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  by_cases hr : rt = 31 <;> by_cases hc : crm = 15 <;> simp [barrierSpec, onlyIf, hr, hc]

/-- **Statement 1, dispatch and class: "Barriers".** -/
theorem decodeNat_barrierClass {x : Nat} (hx : x < 2 ^ 32) (h : field x 12 20 = 0xD5033) :
    decodeNat x = barrierSpec (field x 8 4) (field x 5 3) (field x 0 5) := by
  rw [decodeNat_system (by simp only [field_eq_div] at *; omega), system_barrierClass hx h]

/-! ## Statement 2: typed instructions -/

/-- The encoder's field values are the tables'. -/
theorem wordSize_eq (w : RegWidth) : wordSize w = regSize w := by cases w <;> rfl

theorem pairSz_eq (w : RegWidth) : (if w = .W64 then 1 else 0) = pairSz w := by cases w <;> rfl

theorem acqBit_eq (o : AtomicOrder) : acqBit o = orderAcq o := by cases o <;> rfl

theorem relBit_eq (o : AtomicOrder) : relBit o = orderRel o := by cases o <;> rfl

theorem amoO3_eq (op : AtomicOp) : amoO3 op = atomicO3 op := by cases op <;> rfl

theorem amoOpc_eq (op : AtomicOp) : amoOpc op = atomicOpc op := by cases op <;> rfl

theorem dmb_word (o : BarrierOp) :
    0xD50330BF ||| barrierNum o <<< 8 = barrierPack (dmbCRm o) 0b101 31 := by
  cases o <;> decide

theorem pairSz_lt (w : RegWidth) : pairSz w < 4 := by cases w <;> decide

/-- A `require` that holds. -/
theorem require_of {b : Bool} {e : EncodeError} (h : b = true) : require b e = .ok () := by
  simp [require, h]

/-- The bounds of the encoder's field values, and a `require`'s condition from `legal`. -/
macro "atomic_disch" : tactic => `(tactic| first
  | exact zrNum_lt _ | exact spNum_lt _ | exact gprNo_lt _ | exact baseNo_lt _
  | exact regSize_lt _ | exact pairSz_lt _
  | exact orderAcq_lt _ | exact orderRel_lt _ | exact atomicO3_lt _ | exact atomicOpc_lt _
  | omega | (simp only [decide_eq_true_eq]; omega))

/-- The encoder gives a `legal` form of step 20.5 its `specWord`. -/
theorem encode_legal {i : Instr} (hf : atomicForm i = true) (hl : legal i) :
    encode i = .ok (word (specWord i)) := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [atomicForm, Bool.false_eq_true] at hf <;> simp only [legal] at hl <;>
    simp (disch := atomic_disch) only [encode, encodeOp, specWord, ordered, ldapr, loadExcl,
      storeExcl, loadExclPair, storeExclPair, cas, casp, lse, wordSize_eq, pairSz_eq, acqBit_eq,
      relBit_eq, amoO3_eq, amoOpc_eq, zrNum_eq, spNum_eq, exclWord_eq, lseWord_eq, dmb_word,
      require_of] <;>
    first | rfl | decide

/-- A `require` that fails. -/
theorem require_of_not {b : Bool} {e : EncodeError} (h : b = false) : require b e = .error e := by
  simp [require, h]

/-- The encoder refuses a form of step 20.5 that is not `legal`, with its `refusal`. -/
theorem encode_illegal {i : Instr} (hf : atomicForm i = true) (hl : ¬ legal i) :
    ∃ e, encode i = .error e ∧ refusal i e := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [atomicForm, Bool.false_eq_true] at hf <;>
    simp only [legal, not_true_eq_false] at hl <;>
    simp (disch := simp only [decide_eq_false_iff_not]; omega) only [encode, encodeOp,
      storeExcl, loadExclPair, storeExclPair, casp, zrNum_eq, spNum_eq, require_of_not,
      refusal] <;>
    exact ⟨_, rfl, _, rfl⟩

/-- The checker's features of a form of step 20.5 are `specFeatures`. -/
theorem features_eq {i : Instr} (hf : atomicForm i = true) : features i = specFeatures i := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [atomicForm, Bool.false_eq_true] at hf <;> rfl

/-- A `refusal` is of the `unencodable` class. -/
theorem refusal_supported {i : Instr} {e : EncodeError} (h : refusal i e) :
    e.isUnsupported = false := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [refusal] at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

/-- **Statement 2, refusals of a `legal` form.** The checker refuses it only as
`featureDisabled` of the first feature of `specFeatures` the list lacks, and otherwise gives
the one word `specWord`. -/
theorem checkInstr_legal {fs : FeatureSet} {i : Instr} (hf : atomicForm i = true)
    (hl : legal i) :
    checkInstr fs i = match (specFeatures i).find? (· ∉ fs) with
      | some g => .error (.featureDisabled g)
      | none => .ok (word (specWord i)) := by
  unfold checkInstr; rw [encode_legal hf hl, features_eq hf]; rfl

/-- **Statement 2, refusals of a form that is not `legal`.** The encoder's error comes first,
under every feature list: `unencodable` of the error `refusal` fixes. -/
theorem checkInstr_illegal {fs : FeatureSet} {i : Instr} (hf : atomicForm i = true)
    (hl : ¬ legal i) : ∃ e, checkInstr fs i = .error (.unencodable e) ∧ refusal i e := by
  obtain ⟨e, he, hr⟩ := encode_illegal hf hl
  exact ⟨e, by simp [checkInstr, he, refusal_supported hr], hr⟩

/-- **Statement 2.** For each constructor of step 20.5, the checker accepts the instruction
exactly when it is `legal` and its features are enabled, and then gives the one word
`specWord`, with no fixup. -/
theorem checkInstr_ok_spec {fs : FeatureSet} {i : Instr} {f : Fragment RelocKind}
    (hf : atomicForm i = true) :
    checkInstr fs i = .ok f ↔ legal i ∧ specFeatures i ⊆ fs ∧ f = word (specWord i) := by
  rw [checkInstr_ok_iff, features_eq hf, List.subset_def]
  by_cases hl : legal i
  · rw [encode_legal hf hl]
    simp only [Except.ok.injEq, hl, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun h => h₂ _ h, h₁.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₂.symm, fun _ h => h₁ h⟩⟩
  · obtain ⟨e, he, -⟩ := encode_illegal hf hl
    simp [he, hl]

/-- **Statement 2, `casp`.** The checker accepts a compare and swap pair exactly when its
compare and new registers are each an even-numbered register and the next one (by the
architectural numbering, `gprNo`) and FEAT_LSE is enabled, and then gives the word of the
first of each. -/
theorem checkInstr_casp {fs : FeatureSet} {f : Fragment RelocKind} {w : RegWidth}
    {o : AtomicOrder} {s s2 t t2 : RegOrZr w} {a : BaseAddrExpr} :
    checkInstr fs ⟨w, .CASP o s s2 t t2 a⟩ = .ok f ↔
      (gprNo s % 2 = 0 ∧ gprNo s2 = gprNo s + 1 ∧ gprNo t % 2 = 0 ∧ gprNo t2 = gprNo t + 1) ∧
      .lse ∈ fs ∧
      f = word (exclPack (pairSz w) 0 (acqBit o) 1 (gprNo s) (relBit o) 31 (baseNo a.base)
        (gprNo t)) := by
  rw [checkInstr_ok_spec rfl]
  simp [legal, specFeatures, specWord]

/-! ## Statement 1: the reverse -/

/-- The acquire bit of the ordering of two bits. -/
theorem acqBit_ordering {a r : Nat} (ha : a < 2) (hr : r < 2) : acqBit (ordering a r) = a := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl

/-- The release bit of the ordering of two bits. -/
theorem relBit_ordering {a r : Nat} (ha : a < 2) (hr : r < 2) : relBit (ordering a r) = r := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl

/-- A row's instruction: a form of step 20.5, `legal`, with the row's word. -/
macro "atomic_row" : tactic => `(tactic| (
  refine ⟨rfl, ?_, ?_⟩ <;>
  simp (disch := omega) [legal, specWord, gprNo_gprZr, baseNo_gprSp, wordSize, pairSz, amoO3,
    amoOpc, acqBit_ordering, relBit_ordering] <;> first | omega | (congr 1 <;> omega)))

/-- Each form of `exclSpec` is `legal`, with the word of its fields. -/
theorem exclSpec_some {size o2 l o1 rs o0 rt2 rn rt : Nat} {i : Instr} (hsize : size < 4)
    (ho2 : o2 < 2) (hl : l < 2) (ho1 : o1 < 2) (hrs : rs < 32) (ho0 : o0 < 2) (hrt2 : rt2 < 32)
    (hrn : rn < 32) (hrt : rt < 32) (h : exclSpec size o2 l o1 rs o0 rt2 rn rt = some i) :
    atomicForm i = true ∧ legal i ∧ specWord i = exclPack size o2 l o1 rs o0 rt2 rn rt := by
  rcases (by omega : o2 = 0 ∨ o2 = 1) with rfl | rfl <;>
  rcases (by omega : o1 = 0 ∨ o1 = 1) with rfl | rfl <;>
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
  rcases (by omega : o0 = 0 ∨ o0 = 1) with rfl | rfl <;>
  rcases (by omega : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3) with rfl | rfl | rfl | rfl <;>
  simp only [exclSpec, onlyIf, sized, bySz, Nat.reduceMod, Nat.reduceLT, ↓reduceIte] at h <;>
  (first | (split at h <;> cases h) | cases h) <;> atomic_row

/-- Each form of `lseSpec` is `legal`, with the word of its fields. -/
theorem lseSpec_some {size a r rs o3 opc rn rt : Nat} {i : Instr} (hsize : size < 4) (ha : a < 2)
    (hr : r < 2) (hrs : rs < 32) (ho3 : o3 < 2) (hopc : opc < 8) (hrn : rn < 32) (hrt : rt < 32)
    (h : lseSpec size a r rs o3 opc rn rt = some i) :
    atomicForm i = true ∧ legal i ∧ specWord i = lsePack size a r rs o3 opc rn rt := by
  rcases (by omega : o3 = 0 ∨ o3 = 1) with rfl | rfl <;>
  rcases (by omega : opc = 0 ∨ opc = 1 ∨ opc = 2 ∨ opc = 3 ∨ opc = 4 ∨ opc = 5 ∨ opc = 6 ∨
    opc = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3) with rfl | rfl | rfl | rfl <;>
  simp only [lseSpec, onlyIf, sized] at h <;>
  (first | (split at h <;> cases h) | cases h) <;> atomic_row

/-- `dmbCRm` inverts `dmbOption`. -/
theorem dmbCRm_of {n : Nat} {o : BarrierOp} (h : dmbOption n = some o) : dmbCRm o = n := by
  unfold dmbOption at h; split at h <;> cases h <;> rfl

/-- Each form of `barrierSpec` is `legal`, with the word of its fields. -/
theorem barrierSpec_some {crm op2 rt : Nat} {i : Instr} (hop2 : op2 < 8)
    (h : barrierSpec crm op2 rt = some i) :
    atomicForm i = true ∧ legal i ∧ specWord i = barrierPack crm op2 rt := by
  unfold barrierSpec at h
  split at h
  · cases h
  · rcases (by omega : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨
      op2 = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [onlyIf, Option.map_eq_some_iff] at h <;>
      first
      | (obtain ⟨o, ho, rfl⟩ := h; exact ⟨rfl, trivial, by simp_all [specWord, dmbCRm_of ho]⟩)
      | (split at h <;> cases h; exact ⟨rfl, trivial, by simp_all [specWord]⟩)
      | cases h

/-- **Statement 1, the reverse.** Every word of the three classes the decoder reads is a form
of step 20.5, `legal`, whose word is the word read. -/
theorem decoded_spec {x : Nat} {i : Instr} (hx : x < 2 ^ 32) (hc : atomicClass x)
    (hd : decodeNat x = some i) : atomicForm i = true ∧ legal i ∧ specWord i = x := by
  have fl (lo n : Nat) : field x lo n < 2 ^ n := field_lt x lo n
  rcases hc with h | ⟨h, h21, hk⟩ | h
  · rw [decodeNat_exclClass h] at hd
    have := exclSpec_some (fl 30 2) (fl 23 1) (fl 22 1) (fl 21 1) (fl 16 5) (fl 15 1) (fl 10 5)
      (fl 5 5) (fl 0 5) hd
    exact ⟨this.1, this.2.1, this.2.2.trans (excl_pack hx h).symm⟩
  · rw [decodeNat_lseClass h h21 hk] at hd
    have := lseSpec_some (fl 30 2) (fl 23 1) (fl 22 1) (fl 16 5) (fl 15 1) (fl 12 3) (fl 5 5)
      (fl 0 5) hd
    exact ⟨this.1, this.2.1, this.2.2.trans (lse_pack hx h h21 hk).symm⟩
  · rw [decodeNat_barrierClass hx h] at hd
    have := barrierSpec_some (fl 5 3) hd
    exact ⟨this.1, this.2.1, this.2.2.trans (barrier_pack hx h).symm⟩

/-- **Statement 1, the reverse**, for the checker: the checker gives a decoded word back, as one
word with no fixup, exactly under the feature lists with the features its form needs. -/
theorem checkInstr_decoded {x : Nat} {i : Instr} {fs : FeatureSet} {f : Fragment RelocKind}
    (hx : x < 2 ^ 32) (hc : atomicClass x) (hd : decodeNat x = some i) :
    checkInstr fs i = .ok f ↔ specFeatures i ⊆ fs ∧ f = word x := by
  obtain ⟨ha, hl, hw⟩ := decoded_spec hx hc hd
  rw [checkInstr_ok_spec ha, hw]
  exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩

/-- **Statement 1, the reverse**, refusals: the checker refuses a decoded word only for a
missing feature, the first of its form's `specFeatures` the list lacks. -/
theorem checkInstr_decoded_eq {x : Nat} {i : Instr} {fs : FeatureSet} (hx : x < 2 ^ 32)
    (hc : atomicClass x) (hd : decodeNat x = some i) :
    checkInstr fs i = match (specFeatures i).find? (· ∉ fs) with
      | some g => .error (.featureDisabled g)
      | none => .ok (word x) := by
  obtain ⟨ha, hl, hw⟩ := decoded_spec hx hc hd
  rw [checkInstr_legal ha hl, hw]

/-- A fixture by kernel `decide`, with the registers written as Kraken's constructors (not
through any register map): `0x48347c82` is `casp x20, x21, x2, x3, [x4]` (Codex, round 1 on
step 20.6b), a word whose pairs a swap of `x20` and `x21` in both register maps would reverse. -/
example : decodeNat 0x48347c82 = some ⟨.W64, .CASP .plain (.low (.reg .X20) .W64)
    (.low (.reg .X21) .W64) (.low (.reg .X2) .W64) (.low (.reg .X3) .W64)
    ⟨.low (.reg .X4) .W64⟩⟩ := by decide

example : gprZr .W64 20 = .low (.reg .X20) .W64 ∧ gprNo (.low (.reg .X21) .W32) = 21 := by
  decide

end AArch64Asm.Decode.Inverse.AtomicClass
