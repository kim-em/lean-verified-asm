/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Decode

/-!
# The encoder inverse: bits

The bit-level half of the AArch64 encoder inverse (milestone 19, step 19.17), shared by the
per-class proofs. An instruction word is built by the encoder as `|||` of shifted fields
(`sf w <<< 31 ||| 0x5AC00000 ||| opcode <<< 10 ||| rn <<< 5 ||| rd`), and read by the decoder
with `field x lo n` and mask tests `x &&& M = V`. No `bv_decide`: everything here is driven by
`simp` and `omega`.

* **Fields of a word** (`word_fields`). `field_or` and `field_shl` take `field` through `|||`
  and `<<<` with no bound on the operands, so that `field` of a word becomes the `|||` of what
  each of its fields contributes; `field_eq_zero_of_lt` and `field_zero_of_lt` then drop the
  fields outside the one read and keep the one inside, their side conditions (`rn < 2 ^ 10`,
  with the bounds of the operands in the context) closed by `omega`. The tactic `word_fields`
  runs this to the end: `field (word) 5 5` becomes `rn`.
  - *A field the rest of the decoding depends on.* `word_fields` rewrites with `simp`, which
    cannot rewrite a term that the type of a later one depends on. The decoder of logical
    immediates reads the width (`field x 31 1`) first, and the operands and `decodeBitMask`
    are at that width, so a proof rewrites `field x 31 1 = sf w` with `rw` first (and
    `width_sf`), then runs `word_fields` (`DataImm.logicalImm_word`). The immediate comes back
    through `decodeBitMask_encodeBitMask`: the decoder's check that the fields are
    `encodeBitMask`'s is the encoder's own choice, and they fit by `encodeBitMask_bounds`.
* **Word bounds** (`word_lt`): `word < 2 ^ 32` from the operands' bounds (`or_lt_iff`,
  `shiftLeft_lt_iff`).
* **Mask tests.** `and_run` reads a mask test of one run of ones as a field; `and_conflict`
  refutes a mask test from another whose fixed bits disagree with it (checked by `decide` on
  the four literals). With them, the decoder's dispatch is one lemma per class: the
  hypotheses are the class's selecting fields, and the conclusion `decodeNat x` is the class's
  decoder (`decodeNat_pcRel`, …, `decodeNat_exclusive`, `decodeNat_udf`; every earlier test
  fails, by `decode_dispatch`). `system`'s own dispatch is the same (`system_br`, …,
  `system_brk`, `system_dmb`); its fixed words (`nop`, `bti`, `clrex`, …) decode by `decide`.
* **Immediates.** `sext_bitsOf` (sign extension inverts the two's-complement field the encoder
  writes), `sext_bitsOf_mul` (the same for a field holding a value divided by its scale: the
  branches, the pairs, `adrp`), `bitsOf_hilo` (`immhi:immlo`), `bitsOf_of_lt` and
  `toNat_div_mul` (the zero-extended and scaled unsigned fields), and `imm_eq_imm_iff`
  (`Int64.ofInt` congruence: two literals are equal exactly when their values are equal modulo
  `2 ^ 64`).
* **Operands.** The decoder's operand readers invert the encoder's numbering: `xreg`, `zr`,
  `sp`, `cond`, `shiftType`, `extendType`, `extendAmount`, `memExtendType`, `prfop` and `width`,
  with the bounds of the encoder's numbers (`zrNum_lt`, …) for `omega`, `xregNum_inj`,
  `zr_zrNum_low` (a register read back at another width), and `extReg_eq` (an extended
  register's width from `sf` and the extend type); a shift amount comes
  back through `ofNat_toNat_toInt`, and a logical immediate's fields fit theirs
  (`encodeBitMask_bounds`). At a symbolic width `w`, an operand the encoder checks against
  `widthBits w` (`EXTR`'s and the bitfields' `lsb`, a shift amount) needs `widthBits_le w` in
  the context too, and a load or store's width-dependent fields `regSize_lt w` and
  `signedOpc_lt w`.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64
open AArch64Asm.Encode

/-! ## Fields of a word -/

theorem field_lt (x lo n : Nat) : field x lo n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem field_or (a b lo n : Nat) : field (a ||| b) lo n = field a lo n ||| field b lo n := by
  simp only [field, Nat.shiftRight_or_distrib, ← Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_or_distrib_right]

/-- `field` of a shifted value, with no bound on the value: the field lies above the shift, below
it, or the shifted value starts inside the field. -/
theorem field_shl (v k lo n : Nat) : field (v <<< k) lo n =
    if k ≤ lo then field v (lo - k) n else if lo + n ≤ k then 0
    else (v % 2 ^ (lo + n - k)) <<< (k - lo) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [field]
  split
  · simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    rw [show lo + i - k = lo - k + i by omega, show decide (k ≤ lo + i) = true by simp; omega,
      Bool.true_and]
  · split
    · simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        Nat.zero_testBit]
      by_cases h : i < n
      · simp only [show ¬ k ≤ lo + i by omega, decide_false, Bool.false_and, Bool.and_false]
      · simp [h]
    · simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases h1 : k ≤ lo + i
      · by_cases h2 : i < n
        · rw [show i - (k - lo) = lo + i - k by omega]
          simp [h1, h2, show k - lo ≤ i by omega, show lo + i - k < lo + n - k by omega]
        · simp [h2, show ¬ lo + i - k < lo + n - k by omega,
            show i - (k - lo) = lo + i - k by omega]
      · simp [h1, show ¬ k - lo ≤ i by omega]

/-- A field above a value's bits is zero. -/
theorem field_eq_zero_of_lt {v lo n : Nat} (h : v < 2 ^ lo) : field v lo n = 0 := by
  simp [field, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

/-- The low field of a value that fits it is the value. -/
theorem field_zero_of_lt {v n : Nat} (h : v < 2 ^ n) : field v 0 n = v := by
  simp [field, Nat.mod_eq_of_lt h]

theorem field_zero (lo n : Nat) : field 0 lo n = 0 := by simp [field]

/-- `field` as `/` and `%`, which `omega` reads. -/
theorem field_eq_div (x lo n : Nat) : field x lo n = x / 2 ^ lo % 2 ^ n := by
  simp [field, Nat.shiftRight_eq_div_pow]

/-- The discharger of `word_fields`: `omega`, or `omega` after unfolding `bitsOf` in the goal
(`omega` reads `%` and `Int.toNat`) and evaluating powers of two. -/
macro "word_omega" : tactic => `(tactic| first
  | omega
  | (simp only [bitsOf, Nat.reducePow, Int.reducePow]; omega))

/-- `field` of an encoder word, field by field (see the module docstring): every `field` of a
`|||` of shifted values, constants and operands with their bounds in the context becomes what
the fields inside it contribute. `word_fields [h, …]` also rewrites with `h, …` (the fields of a
word variable known to be zero, say). -/
syntax "word_fields" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| word_fields) => `(tactic| word_fields [])
  | `(tactic| word_fields [$args,*]) => `(tactic| (
    simp +decide (disch := word_omega) only [field_or, field_shl, field_eq_zero_of_lt,
      field_zero_of_lt, field_zero, Nat.mod_eq_of_lt, Nat.zero_or, Nat.or_zero, Nat.sub_self,
      Nat.sub_zero, Nat.shiftLeft_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow,
      $args,*]
    try simp only [field, Nat.reduceShiftRight, Nat.reducePow, Nat.reduceMod, Nat.zero_or,
      Nat.or_zero, Nat.shiftRight_zero, Nat.reduceOr]))

/-! ## Word bounds -/

theorem or_lt_iff {a b n : Nat} : a ||| b < 2 ^ n ↔ a < 2 ^ n ∧ b < 2 ^ n :=
  ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
    fun ⟨ha, hb⟩ => Nat.or_lt_two_pow ha hb⟩

theorem shiftLeft_lt_iff {v k n : Nat} (h : k ≤ n) : v <<< k < 2 ^ n ↔ v < 2 ^ (n - k) := by
  rw [Nat.shiftLeft_eq, show 2 ^ n = 2 ^ (n - k) * 2 ^ k by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]]
  exact Nat.mul_lt_mul_right (Nat.two_pow_pos k)

/-- `word < 2 ^ 32` for an encoder word whose operands' bounds are in the context (a word of
shifted fields, or a bare operand, such as `udf`'s). -/
macro "word_lt" : tactic => `(tactic| (
  try simp (disch := omega) only [or_lt_iff, shiftLeft_lt_iff, Nat.reduceSub]
  word_omega))

/-! ## Mask tests -/

/-- A mask of one run of `n` ones from bit `lo` reads the field. -/
theorem and_run (x lo n : Nat) : x &&& (2 ^ n - 1) <<< lo = field x lo n <<< lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [field, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h : lo ≤ i
  · simp only [h, decide_true, Bool.true_and, show lo + (i - lo) = i by omega]
    cases x.testBit i <;> simp
  · simp [h]

/-- Two mask tests whose fixed bits disagree (`hne`, by `decide` on literals) can't both hold. -/
theorem and_conflict {x M₁ V₁ M₂ V₂ : Nat} (h : x &&& M₁ = V₁) (hne : V₁ &&& M₂ ≠ V₂ &&& M₁) :
    ¬ x &&& M₂ = V₂ := by
  intro h₂
  apply hne
  rw [← h, ← h₂, Nat.and_assoc, Nat.and_assoc, Nat.and_comm M₁]

/-- A word other than `c`, by a mask test `c` fails. -/
theorem ne_of_and {x M V c : Nat} (h : x &&& M = V) (hne : c &&& M ≠ V) : ¬ x = c := by
  rintro rfl; exact hne h

/-- Rewrite `decodeNat` (or `system`) under the mask test `h`: every earlier test fails by
`and_conflict` (or `ne_of_and`), and the test `h` holds. -/
macro "decode_dispatch" h:term : tactic => `(tactic| (
  simp (disch := first
      | (apply and_conflict $h; decide)
      | (apply ne_of_and $h; decide))
    only [decodeNat, system, ite_eq_right, ite_eq_left $h]))

section dispatch
variable {x : Nat}

/-- The two-run masks `decodeNat` and `system` use, as runs. -/
private theorem and_runs₂ (x lo₁ n₁ lo₂ n₂ : Nat) :
    x &&& ((2 ^ n₁ - 1) <<< lo₁ ||| (2 ^ n₂ - 1) <<< lo₂) =
      field x lo₁ n₁ <<< lo₁ ||| field x lo₂ n₂ <<< lo₂ := by
  rw [Nat.and_or_distrib_left, and_run, and_run]

/-- A word below `2 ^ 16` has no bits under the mask `0xFFFF0000`. -/
private theorem and_high {x : Nat} (h : x < 0x10000) : x &&& 0xFFFF0000 = 0 := by
  rw [show (0xFFFF0000 : Nat) = (2 ^ 16 - 1) <<< 16 by decide, and_run,
    field_eq_zero_of_lt (by omega), Nat.zero_shiftLeft]

theorem decodeNat_pcRel (h : field x 24 5 = 0x10) : decodeNat x = pcRel x := by
  have hm : x &&& 0x1F000000 = 0x10000000 := by
    rw [show (0x1F000000 : Nat) = (2 ^ 5 - 1) <<< 24 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_addSubImm (h : field x 23 6 = 0x22) : decodeNat x = addSubImm x := by
  have hm : x &&& 0x1F800000 = 0x11000000 := by
    rw [show (0x1F800000 : Nat) = (2 ^ 6 - 1) <<< 23 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_logicalImm (h : field x 23 6 = 0x24) : decodeNat x = logicalImm x := by
  have hm : x &&& 0x1F800000 = 0x12000000 := by
    rw [show (0x1F800000 : Nat) = (2 ^ 6 - 1) <<< 23 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_moveWide (h : field x 23 6 = 0x25) : decodeNat x = moveWide x := by
  have hm : x &&& 0x1F800000 = 0x12800000 := by
    rw [show (0x1F800000 : Nat) = (2 ^ 6 - 1) <<< 23 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_bitfield (h : field x 23 6 = 0x26) : decodeNat x = bitfield x := by
  have hm : x &&& 0x1F800000 = 0x13000000 := by
    rw [show (0x1F800000 : Nat) = (2 ^ 6 - 1) <<< 23 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_extract (h : field x 23 6 = 0x27) : decodeNat x = extract x := by
  have hm : x &&& 0x1F800000 = 0x13800000 := by
    rw [show (0x1F800000 : Nat) = (2 ^ 6 - 1) <<< 23 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_branchImm (h : field x 26 5 = 0x5) : decodeNat x = branchImm x := by
  have hm : x &&& 0x7C000000 = 0x14000000 := by
    rw [show (0x7C000000 : Nat) = (2 ^ 5 - 1) <<< 26 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_condBranch (h₁ : field x 24 8 = 0x54) (h₂ : field x 4 1 = 0) :
    decodeNat x = condBranch x := by
  have hm : x &&& 0xFF000010 = 0x54000000 := by
    rw [show (0xFF000010 : Nat) = (2 ^ 8 - 1) <<< 24 ||| (2 ^ 1 - 1) <<< 4 by decide, and_runs₂,
      h₁, h₂]; rfl
  decode_dispatch hm

theorem decodeNat_compareBranch (h : field x 25 6 = 0x1A) : decodeNat x = compareBranch x := by
  have hm : x &&& 0x7E000000 = 0x34000000 := by
    rw [show (0x7E000000 : Nat) = (2 ^ 6 - 1) <<< 25 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_testBranch (h : field x 25 6 = 0x1B) : decodeNat x = testBranch x := by
  have hm : x &&& 0x7E000000 = 0x36000000 := by
    rw [show (0x7E000000 : Nat) = (2 ^ 6 - 1) <<< 25 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_system (h : field x 26 6 = 0x35) : decodeNat x = system x := by
  have hm : x &&& 0xFC000000 = 0xD4000000 := by
    rw [show (0xFC000000 : Nat) = (2 ^ 6 - 1) <<< 26 by decide, and_run, h]; rfl
  simp (disch := (apply and_conflict hm; decide)) only [decodeNat, ite_eq_right, ite_eq_left hm]

theorem decodeNat_logicalShift (h : field x 24 5 = 0xA) : decodeNat x = logicalShift x := by
  have hm : x &&& 0x1F000000 = 0x0A000000 := by
    rw [show (0x1F000000 : Nat) = (2 ^ 5 - 1) <<< 24 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_addSubShift (h₁ : field x 24 5 = 0xB) (h₂ : field x 21 1 = 0) :
    decodeNat x = addSubShift x := by
  have hm : x &&& 0x1F200000 = 0x0B000000 := by
    rw [show (0x1F200000 : Nat) = (2 ^ 5 - 1) <<< 24 ||| (2 ^ 1 - 1) <<< 21 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem decodeNat_addSubExt (h₁ : field x 24 5 = 0xB) (h₂ : field x 21 1 = 1) :
    decodeNat x = addSubExt x := by
  have hm : x &&& 0x1F200000 = 0x0B200000 := by
    rw [show (0x1F200000 : Nat) = (2 ^ 5 - 1) <<< 24 ||| (2 ^ 1 - 1) <<< 21 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem decodeNat_addSubCarry (h : field x 21 8 = 0xD0) : decodeNat x = addSubCarry x := by
  have hm : x &&& 0x1FE00000 = 0x1A000000 := by
    rw [show (0x1FE00000 : Nat) = (2 ^ 8 - 1) <<< 21 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_condCompare (h : field x 21 8 = 0xD2) : decodeNat x = condCompare x := by
  have hm : x &&& 0x1FE00000 = 0x1A400000 := by
    rw [show (0x1FE00000 : Nat) = (2 ^ 8 - 1) <<< 21 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_condSelect (h : field x 21 8 = 0xD4) : decodeNat x = condSelect x := by
  have hm : x &&& 0x1FE00000 = 0x1A800000 := by
    rw [show (0x1FE00000 : Nat) = (2 ^ 8 - 1) <<< 21 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_dp2 (h₁ : field x 21 8 = 0xD6) (h₂ : field x 30 1 = 0) :
    decodeNat x = dp2 x := by
  have hm : x &&& 0x5FE00000 = 0x1AC00000 := by
    rw [show (0x5FE00000 : Nat) = (2 ^ 8 - 1) <<< 21 ||| (2 ^ 1 - 1) <<< 30 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem decodeNat_dp1 (h₁ : field x 21 8 = 0xD6) (h₂ : field x 30 1 = 1) :
    decodeNat x = dp1 x := by
  have hm : x &&& 0x5FE00000 = 0x5AC00000 := by
    rw [show (0x5FE00000 : Nat) = (2 ^ 8 - 1) <<< 21 ||| (2 ^ 1 - 1) <<< 30 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem decodeNat_dp3 (h : field x 24 5 = 0x1B) : decodeNat x = dp3 x := by
  have hm : x &&& 0x1F000000 = 0x1B000000 := by
    rw [show (0x1F000000 : Nat) = (2 ^ 5 - 1) <<< 24 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_singleUnsigned (h : field x 24 6 = 0x39) :
    decodeNat x = singleUnsigned x := by
  have hm : x &&& 0x3F000000 = 0x39000000 := by
    rw [show (0x3F000000 : Nat) = (2 ^ 6 - 1) <<< 24 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_singleOther (h : field x 24 6 = 0x38) : decodeNat x = singleOther x := by
  have hm : x &&& 0x3F000000 = 0x38000000 := by
    rw [show (0x3F000000 : Nat) = (2 ^ 6 - 1) <<< 24 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_pair (h : field x 25 5 = 0x14) : decodeNat x = pair x := by
  have hm : x &&& 0x3E000000 = 0x28000000 := by
    rw [show (0x3E000000 : Nat) = (2 ^ 5 - 1) <<< 25 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_exclusive (h : field x 24 6 = 0x08) : decodeNat x = exclusive x := by
  have hm : x &&& 0x3F000000 = 0x08000000 := by
    rw [show (0x3F000000 : Nat) = (2 ^ 6 - 1) <<< 24 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem decodeNat_udf (h : x < 0x10000) : decodeNat x = udf x := by
  have hm := and_high h
  simp (disch := (apply and_conflict hm; decide)) only [decodeNat, ite_eq_right, ite_eq_left h]

/-! `system`'s own dispatch. -/

theorem system_br (h₁ : field x 10 22 = 0x3587C0) (h₂ : field x 0 5 = 0) :
    system x = some ⟨.W64, .BR (zr .W64 (field x 5 5))⟩ := by
  have hm : x &&& 0xFFFFFC1F = 0xD61F0000 := by
    rw [show (0xFFFFFC1F : Nat) = (2 ^ 22 - 1) <<< 10 ||| (2 ^ 5 - 1) <<< 0 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem system_blr (h₁ : field x 10 22 = 0x358FC0) (h₂ : field x 0 5 = 0) :
    system x = some ⟨.W64, .BLR (zr .W64 (field x 5 5))⟩ := by
  have hm : x &&& 0xFFFFFC1F = 0xD63F0000 := by
    rw [show (0xFFFFFC1F : Nat) = (2 ^ 22 - 1) <<< 10 ||| (2 ^ 5 - 1) <<< 0 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem system_ret (h₁ : field x 10 22 = 0x3597C0) (h₂ : field x 0 5 = 0) :
    system x = some ⟨.W64, .RET (zr .W64 (field x 5 5))⟩ := by
  have hm : x &&& 0xFFFFFC1F = 0xD65F0000 := by
    rw [show (0xFFFFFC1F : Nat) = (2 ^ 22 - 1) <<< 10 ||| (2 ^ 5 - 1) <<< 0 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem system_mrs (h : field x 5 27 = 0x6A9DE82) :
    system x = some ⟨.W64, .MRS (zr .W64 (field x 0 5)) .TPIDR_EL0⟩ := by
  have hm : x &&& 0xFFFFFFE0 = 0xD53BD040 := by
    rw [show (0xFFFFFFE0 : Nat) = (2 ^ 27 - 1) <<< 5 by decide, and_run, h]; rfl
  decode_dispatch hm

theorem system_brk (h₁ : field x 21 11 = 0x6A1) (h₂ : field x 0 5 = 0) :
    system x = some ⟨.W64, .BRK (.ofNat 16 (field x 5 16))⟩ := by
  have hm : x &&& 0xFFE0001F = 0xD4200000 := by
    rw [show (0xFFE0001F : Nat) = (2 ^ 11 - 1) <<< 21 ||| (2 ^ 5 - 1) <<< 0 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

theorem system_dmb (h₁ : field x 12 20 = 0xD5033) (h₂ : field x 0 8 = 0xBF) :
    system x = (barrierOp (field x 8 4)).map fun o => ⟨.W64, .DMB o⟩ := by
  have hm : x &&& 0xFFFFF0FF = 0xD50330BF := by
    rw [show (0xFFFFF0FF : Nat) = (2 ^ 20 - 1) <<< 12 ||| (2 ^ 8 - 1) <<< 0 by decide,
      and_runs₂, h₁, h₂]; rfl
  decode_dispatch hm

end dispatch

/-! ## Immediates -/

theorem bitsOf_lt (v : Int) (n : Nat) : bitsOf v n < 2 ^ n := by
  have h : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have := Int.emod_lt_of_pos v h
  have := Int.emod_nonneg v (Int.ne_of_gt h)
  simp only [bitsOf]
  have e : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  omega

theorem bitsOf_cast (v : Int) (n : Nat) : (bitsOf v n : Int) = v % 2 ^ n :=
  Int.toNat_of_nonneg (Int.emod_nonneg v (Int.ne_of_gt (Int.pow_pos (by decide))))

/-- A non-negative value that fits the field is its own bits. -/
theorem bitsOf_of_lt {v : Int} {n : Nat} (h0 : 0 ≤ v) (h : v < 2 ^ n) : (bitsOf v n : Int) = v := by
  rw [bitsOf_cast, Int.emod_eq_of_lt h0 h]

/-- Sign extension inverts the two's-complement field: a value in the signed range of `n` bits is
read back from its low `n` bits. -/
theorem sext_bitsOf {v : Int} {n : Nat} (hn : 0 < n) (h₁ : -2 ^ (n - 1) ≤ v)
    (h₂ : v < 2 ^ (n - 1)) : sext (bitsOf v n) n = v := by
  have e : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
    rw [show n = n - 1 + 1 by omega, Int.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have en : ((2 ^ (n - 1) : Nat) : Int) = 2 ^ (n - 1) := by simp
  have hc := bitsOf_cast v n
  unfold sext
  by_cases hv : 0 ≤ v
  · have : v % 2 ^ n = v := Int.emod_eq_of_lt hv (by omega)
    rw [ite_eq_left (by omega)]; omega
  · have h' : (v + 2 ^ n) % 2 ^ n = v + 2 ^ n := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← Int.emod_eq_add_self_emod] at h'
    rw [ite_eq_right (by omega)]; push_cast; omega

/-- Sign extension of a field holding a value divided by its scale `2 ^ s` (the branches, the
pairs, `adrp`'s page): the value, for a multiple of the scale in range. -/
theorem sext_bitsOf_mul {v : Int} {n s : Nat} (hn : 0 < n) (hs : v % 2 ^ s = 0)
    (h₁ : -2 ^ (n - 1) ≤ v / 2 ^ s) (h₂ : v / 2 ^ s < 2 ^ (n - 1)) :
    sext (bitsOf (v / 2 ^ s) n) n * 2 ^ s = v := by
  rw [sext_bitsOf hn h₁ h₂]
  exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hs)

/-- `immhi:immlo`: the field of the high bits above the field of the low `k`. -/
theorem bitsOf_hilo (v : Int) (k m : Nat) :
    bitsOf (v / 2 ^ k) m * 2 ^ k + bitsOf v k = bitsOf v (m + k) := by
  apply Int.natCast_inj.mp
  push_cast
  rw [bitsOf_cast, bitsOf_cast, bitsOf_cast, Int.pow_add]
  have hk : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have hm : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  have e1 := Int.emod_add_ediv_mul v (2 ^ k)
  have e2 := Int.emod_add_ediv_mul (v / 2 ^ k) (2 ^ m)
  have r1 := Int.emod_nonneg v (Int.ne_of_gt hk)
  have r2 := Int.emod_lt_of_pos v hk
  have r3 := Int.emod_nonneg (v / 2 ^ k) (Int.ne_of_gt hm)
  have r4 := Int.emod_lt_of_pos (v / 2 ^ k) hm
  generalize v % 2 ^ k = r at *
  generalize (v / 2 ^ k) % 2 ^ m = R at *
  generalize (v / 2 ^ k) / 2 ^ m = Q at *
  generalize v / 2 ^ k = q at *
  subst e2
  have hv : v = (R * 2 ^ k + r) + Q * (2 ^ m * 2 ^ k) := by
    rw [← e1, Int.add_mul, Int.mul_assoc]; omega
  have hb : R * 2 ^ k + r < 2 ^ m * 2 ^ k := by
    have : R * 2 ^ k ≤ (2 ^ m - 1) * 2 ^ k := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.sub_mul, Int.one_mul] at this; omega
  have h0 : 0 ≤ R * 2 ^ k := Int.mul_nonneg r3 (by omega)
  rw [hv, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hb]

/-- A non-negative multiple of `2 ^ s`, divided by it, as a `Nat` field (the scaled unsigned
offset), times the scale: the value. -/
theorem toNat_div_mul {v : Int} {s : Nat} (h0 : 0 ≤ v) (hs : v % 2 ^ s = 0) :
    ((v / 2 ^ s).toNat : Int) * 2 ^ s = v := by
  have hp : (0 : Int) < 2 ^ s := Int.pow_pos (by decide)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 (Int.le_of_lt hp))]
  exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hs)

/-- Two literals are equal exactly when their values are equal modulo `2 ^ 64`. -/
theorem imm_eq_imm_iff {a b : Int} : imm a = imm b ↔ a.bmod (2 ^ 64) = b.bmod (2 ^ 64) := by
  simp only [imm, ConstExpr.int64.injEq, Int64.ofInt_eq_iff_bmod_eq_toInt, Int64.toInt_ofInt]

theorem imm_bmod (a : Int) : imm (a.bmod (2 ^ 64)) = imm a :=
  imm_eq_imm_iff.2 Int.bmod_bmod

theorem imm_emod (a : Int) : imm (a % 2 ^ 64) = imm a :=
  imm_eq_imm_iff.2 (Int.emod_bmod a (2 ^ 64))

/-- A literal written as `.int64 k` is `imm` of its value. -/
theorem imm_toInt (k : Int64) : imm k.toInt = .int64 k := by simp [imm]

/-! ## Operands -/

theorem xreg_xregNum (r : XReg) : xreg (xregNum r) = r := by cases r <;> rfl

/-- `xregNum` is injective (`xreg` inverts it). -/
theorem xregNum_inj {r r' : XReg} (h : xregNum r = xregNum r') : r = r' := by
  rw [← xreg_xregNum r, h, xreg_xregNum]

theorem zrNum_lt {w} (r : RegOrZr w) : zrNum r < 32 := by
  rcases r with ⟨_ | _, _⟩ <;> simp only [zrNum] <;> first | omega | (have := xregNum_lt ‹_›; omega)

theorem spNum_lt {w} (r : RegOrSp w) : spNum r < 32 := by
  rcases r with ⟨_ | _, _⟩ <;> simp only [spNum] <;> first | omega | (have := xregNum_lt ‹_›; omega)

theorem zr_zrNum {w} (r : RegOrZr w) : zr w (zrNum r) = r := by
  rcases r with ⟨r | _, _⟩
  · simp [zr, zrNum, xregNum_lt, xreg_xregNum]
  · simp [zr, zrNum]

/-- A register read back at another width keeps its register (`tbz`'s normal form changes the
width). -/
theorem zr_zrNum_low (r : XRegOrXzr) (w w' : RegWidth) :
    zr w' (zrNum (RegOrZr.low r w)) = .low r w' := by
  cases r
  · simp [zr, zrNum, xregNum_lt, xreg_xregNum]
  · simp [zr, zrNum]

theorem sp_spNum {w} (r : RegOrSp w) : sp w (spNum r) = r := by
  rcases r with ⟨r | _, _⟩
  · simp [sp, spNum, xregNum_lt, xreg_xregNum]
  · simp [sp, spNum]

theorem sf_lt (w : RegWidth) : sf w < 2 := by cases w <;> decide

/-- The bounds on a register's width that a word proof at a symbolic width `w` needs in the
context (an `EXTR` or bitfield `lsb` checked below `widthBits w`, a shift amount): with them,
`omega`, and so `word_fields` and `word_lt`, read such an operand as a field of at most 6 bits. -/
theorem widthBits_le (w : RegWidth) : 32 ≤ widthBits w ∧ widthBits w ≤ 64 := by
  cases w <;> decide

/-- The width-dependent fields of a load or store: `size` (`regSize`) and a sign-extending
load's `opc` (`signedOpc`), for a word proof at a symbolic width. -/
theorem regSize_lt (w : RegWidth) : regSize w < 4 := by cases w <;> decide

theorem signedOpc_lt (w : RegWidth) : signedOpc w < 4 := by cases w <;> decide

theorem widthBits_width_sf (w : RegWidth) : widthBits (width (sf w)) = widthBits w := by
  cases w <;> rfl

theorem width_sf (w : RegWidth) : width (sf w) = w := by cases w <;> rfl

theorem byWidth_sf (w : RegWidth) (f : (w : RegWidth) → Operation w) :
    byWidth (sf w) f = ⟨w, f w⟩ := by cases w <;> rfl

theorem condNum_lt (c : CondCode) : condNum c < 16 := by cases c <;> decide

theorem cond_condNum (c : CondCode) : cond (condNum c) = c := by cases c <;> rfl

theorem shiftNum_lt (t : ShiftType) : shiftNum t < 4 := by cases t <;> decide

theorem shiftType_shiftNum (t : ShiftType) : shiftType (shiftNum t) = t := by cases t <;> rfl

theorem extendNum_lt (t : ExtendType) : extendNum t < 8 := by cases t <;> decide

theorem extendType_extendNum (t : ExtendType) : extendType (extendNum t) = t := by
  cases t <;> rfl

/-- The extended register read back: a W register, or an X register at 64 bits with
`uxtx`/`sxtx`, as the encoder's `addSubExt` checks. -/
theorem extReg_eq {w : RegWidth} {r : RegOrZrW} {t : ExtendType}
    (h : r.w = (if w == .W64 && (match t with | .UXTX | .SXTX => true | _ => false)
      then .W64 else .W32)) :
    (if sf w = 1 ∧ extendNum t % 4 = 3 then (⟨.W64, zr .W64 (zrNum r.reg)⟩ : RegOrZrW)
      else ⟨.W32, zr .W32 (zrNum r.reg)⟩) = r := by
  obtain ⟨rw, rr⟩ := r
  cases w <;> cases t <;> simp +decide at h <;> subst h <;> simp [sf, extendNum, zr_zrNum]

theorem extendAmountNum_le (a : ExtendAmount) : extendAmountNum a ≤ 4 := by cases a <;> decide

theorem extendAmount_extendAmountNum (a : ExtendAmount) :
    extendAmount (extendAmountNum a) = a := by cases a <;> rfl

theorem memExtendNum_lt (t : MemExtendType) : memExtendNum t < 8 := by cases t <;> decide

theorem memExtendType_memExtendNum (t : MemExtendType) :
    memExtendType (memExtendNum t) = some t := by cases t <;> rfl

theorem memExtendAmountNum_le (a : MemExtendAmount) : memExtendAmountNum a ≤ 3 := by
  cases a <;> decide

theorem prfopNum_lt (p : PrefetchOp) : prfopNum p < 32 := by cases p <;> decide

theorem prfop_prfopNum (p : PrefetchOp) : prfop (prfopNum p) = some p := by cases p <;> rfl

/-- A shift amount the encoder accepts (`shiftAmount`: in `[0, width)`) is read back. -/
theorem ofNat_toNat_toInt {a : Int64} (h : 0 ≤ a.toInt) : Int64.ofNat a.toInt.toNat = a := by
  rw [← Int64.ofInt_eq_ofNat, Int.toNat_of_nonneg h, Int64.ofInt_toInt]

/-- The bounds `decodeBitMask` checks: the fields of a logical immediate it accepts fit theirs
(`N` 1 bit, `immr` and `imms` 6). -/
theorem decodeBitMask_bounds {w : RegWidth} {b : BitMaskImm} {v : Nat}
    (h : decodeBitMask w b = some v) : b.n < 2 ∧ b.immr < 64 ∧ b.imms < 64 := by
  unfold decodeBitMask at h
  split at h
  · rename_i hb; exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  · cases h

theorem encodeBitMask_bounds {w : RegWidth} {b : BitMaskImm} {v : Nat}
    (h : encodeBitMask w v = some b) : b.n < 2 ∧ b.immr < 64 ∧ b.imms < 64 :=
  decodeBitMask_bounds (decodeBitMask_encodeBitMask h)

end AArch64Asm.Decode
