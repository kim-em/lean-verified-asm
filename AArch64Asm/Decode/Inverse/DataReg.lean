/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Resolve

/-!
# The encoder inverse: data-processing (register)

The inverse for the nine data-processing register classes (milestone 19, step 19.19): logical
(shifted register), add/subtract (shifted register), add/subtract (extended register),
add/subtract (with carry), conditional compare (register and immediate), conditional select,
and data-processing (1, 2 and 3 source). For each of their `encodeOp` arms, `inverse_*` proves

  `encode i = .ok f → f.resolveWith (withGot L G) pc = .ok bs →
     decodeBytes bs = some (normalise L G pc i)`,

and `inverse` covers them all, under `Covers i`. None of these forms has a fixup, and
normalisation leaves each unchanged, so an arm is the recipe of `AArch64Asm.Decode.Inverse.Resolve`
without its resolution half: take the encoder's arm by unfolding (`replace h : … := h`), read
its checks (`logicalShift_ok`, `addSubShift_ok`, `addSubExt_ok`, `condCompare_reg_ok`,
`condCompare_imm_ok`), and decode the word (`decode_word`).

* **Shift amounts.** The shifted-register forms check the amount against the width
  (`shiftAmount_eq_ok`). One lemma, `shiftedReg_word`, gives all twelve shift arms the amount's
  bounds (its field's, and the decoder's own) and the operand `shiftedReg` reads back.
  Add/subtract also refuses `ror`, which the decoder refuses as shift 3.
* **The extended-register width rule.** `Rm` is an X register exactly at 64 bits with
  `uxtx`/`sxtx`, and a W register otherwise. The encoder checks the operand's width against that
  rule and the decoder rebuilds it from `sf` and `option` (`extReg_eq`).
* **`smulh`/`umulh`.** The encoder writes `Ra = 31` and `o0 = 0`, which the decoder requires.
  The long multiplies (`smaddl`, …) read their multiplicands `Rn` and `Rm` as W registers, and
  the accumulator `Ra` as an X register.
* **`rev`.** Its opcode depends on the width (3 at 64 bits, 2 at 32, where 64-bit 2 is
  `rev32`), so its arm splits on the width.
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse.DataReg

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment withGot)

/-! ## Helpers -/

/-- An encoder arm that always succeeds, with a word and no fixup. -/
abbrev okWord (W : Nat) : Except EncodeError (Fragment RelocKind) := .ok (word W)

/-- A word with no fixup, resolved: its bytes. -/
theorem word_bytes {S : RelocKind → Kraken.Label → Option Int} {pc : Int} {W : Nat}
    {f : Fragment RelocKind} {bs : List UInt8} (h : okWord W = .ok f)
    (hr : f.resolveWith S pc = .ok bs) : bs = Elf.le 4 W := by
  cases h; rw [resolveWith_word] at hr; cases hr; rfl

variable {f : Fragment RelocKind} {L G : Kraken.Label → Option Int} {pc : Int} {bs : List UInt8}

/-- A successful `shiftAmount`: the amount is in `[0, width)`, and is its `Nat`. -/
theorem shiftAmount_eq_ok {mn : String} {w : RegWidth} {r : ShiftRegExpr w} {a : Nat} :
    shiftAmount mn w r = .ok a ↔
      (0 ≤ r.amount.toInt ∧ r.amount.toInt ≤ widthBits w - 1) ∧ a = r.amount.toInt.toNat := by
  simp only [shiftAmount, ↓inRange_bind_ok, pure_eq_ok]
  exact and_congr_right fun _ => eq_comm

/-- The shifted register operand of a word, for an amount the encoder accepted: the amount fits
its 6-bit field and the decoder's bound, and `shiftedReg` reads back the operand from any word
whose `Rm`, `imm6` and `shift` fields are the operand's. -/
theorem shiftedReg_word {w : RegWidth} {r : ShiftRegExpr w}
    (hb : 0 ≤ r.amount.toInt ∧ r.amount.toInt ≤ widthBits w - 1) :
    r.amount.toInt.toNat < 64 ∧ r.amount.toInt.toNat < widthBits (width (sf w)) ∧
      ∀ x, field x 16 5 = zrNum r.reg → field x 10 6 = r.amount.toInt.toNat →
        field x 22 2 = shiftNum r.shift → shiftedReg w x = r := by
  have := widthBits_le w
  refine ⟨by omega, by rw [widthBits_width_sf]; omega, fun x hm ha hs => ?_⟩
  obtain ⟨reg, amount, shift⟩ := r
  simp only [shiftedReg, hm, ha, hs, zr_zrNum, shiftType_shiftNum, ofNat_toNat_toInt hb.1]

/-- A successful logical (shifted register) encoding: the amount is below the width, and the
word is the fields'. -/
theorem logicalShift_ok {mn : String} {w : RegWidth} {opc n rd rn : Nat} {r : ShiftRegExpr w}
    (h : AArch64Asm.Encode.logicalShift mn w opc n rd rn r = .ok f) :
    (0 ≤ r.amount.toInt ∧ r.amount.toInt ≤ widthBits w - 1) ∧
      f = word (sf w <<< 31 ||| opc <<< 29 ||| 0x0A000000 ||| shiftNum r.shift <<< 22 |||
        n <<< 21 ||| zrNum r.reg <<< 16 ||| r.amount.toInt.toNat <<< 10 ||| rn <<< 5 ||| rd) := by
  simp only [AArch64Asm.Encode.logicalShift, bind_eq_ok, shiftAmount_eq_ok, pure_eq_ok] at h
  obtain ⟨_, ⟨hb, rfl⟩, rfl⟩ := h
  exact ⟨hb, rfl⟩

/-- A successful add/subtract (shifted register) encoding: no `ror`, the amount below the
width, and the word. -/
theorem addSubShift_ok {mn : String} {w : RegWidth} {op s rd rn : Nat} {r : ShiftRegExpr w}
    (h : AArch64Asm.Encode.addSubShift mn w op s rd rn r = .ok f) :
    r.shift ≠ .ROR ∧ (0 ≤ r.amount.toInt ∧ r.amount.toInt ≤ widthBits w - 1) ∧
      f = word (sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x0B000000 |||
        shiftNum r.shift <<< 22 ||| zrNum r.reg <<< 16 ||| r.amount.toInt.toNat <<< 10 |||
        rn <<< 5 ||| rd) := by
  unfold AArch64Asm.Encode.addSubShift at h
  simp only [↓require_bind_ok, bind_eq_ok, shiftAmount_eq_ok, pure_eq_ok] at h
  obtain ⟨hs, _, ⟨hb, rfl⟩, rfl⟩ := h
  refine ⟨fun he => ?_, hb, rfl⟩
  rw [he] at hs
  exact absurd hs (by decide)

/-- A successful add/subtract (extended register) encoding: `Rm`'s width obeys the
extended-register rule (`extReg_eq` reads it back), and the word. -/
theorem addSubExt_ok {mn : String} {w : RegWidth} {op s rd rn : Nat} {e : ExtRegExpr}
    (h : AArch64Asm.Encode.addSubExt mn w op s rd rn e = .ok f) :
    e.reg.w = (if w == .W64 && (match e.ext.type with | .UXTX | .SXTX => true | _ => false)
      then .W64 else .W32) ∧
      f = word (sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x0B200000 |||
        zrNum e.reg.reg <<< 16 ||| extendNum e.ext.type <<< 13 |||
        extendAmountNum e.ext.amount <<< 10 ||| rn <<< 5 ||| rd) := by
  simp only [AArch64Asm.Encode.addSubExt, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h
  exact ⟨h.1, h.2.symm⟩

/-- A successful conditional compare encoding: `imm5` (if an immediate) and `nzcv` fit their
fields, and the word. -/
theorem condCompare_ok {mn : String} {w : RegWidth} {op rn m nzcv : Nat} {imm : Bool}
    {c : CondCode} (h : AArch64Asm.Encode.condCompare mn w op rn m imm nzcv c = .ok f) :
    (imm = true → m ≤ 31) ∧ nzcv ≤ 15 ∧
      f = word (sf w <<< 31 ||| op <<< 30 ||| 0x3A400000 ||| m <<< 16 ||| condNum c <<< 12 |||
        (if imm then 1 else 0) <<< 11 ||| rn <<< 5 ||| nzcv) := by
  unfold AArch64Asm.Encode.condCompare at h
  cases imm
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [↓inRange_bind_ok, pure_eq_ok] at h
    obtain ⟨⟨-, h1⟩, rfl⟩ := h
    exact ⟨by simp, by omega, rfl⟩
  · simp only [↓reduceIte] at h
    simp only [↓inRange_bind_ok, pure_eq_ok] at h
    obtain ⟨⟨-, h0⟩, ⟨-, h1⟩, rfl⟩ := h
    exact ⟨fun _ => by omega, by omega, rfl⟩

/-- The extended register read back: a W register, or an X register at 64 bits with
`uxtx`/`sxtx`, as `addSubExt` checks. -/
theorem extReg_eq {w : RegWidth} {r : RegOrZrW} {t : ExtendType}
    (h : r.w = (if w == .W64 && (match t with | .UXTX | .SXTX => true | _ => false)
      then .W64 else .W32)) :
    (if sf w = 1 ∧ extendNum t % 4 = 3 then (⟨.W64, zr .W64 (zrNum r.reg)⟩ : RegOrZrW)
      else ⟨.W32, zr .W32 (zrNum r.reg)⟩) = r := by
  obtain ⟨rw, rr⟩ := r
  cases w <;> cases t <;> simp +decide at h <;> subst h <;> simp [sf, extendNum, zr_zrNum]

/-- The decoding half of an arm whose resolved bytes are `Elf.le 4 W`, with its operands'
bounds in the context: read the bytes as `W`, dispatch to the class with `hdec` (a
`decodeNat_*` lemma), unfold the class's decoder (and any helper it calls, such as
`shiftedReg`) and the normalisation (which leaves every register form unchanged), and read the
fields with `word_fields`. -/
macro "decode_word " hdec:term " using" " [" dec:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
  rw [decodeBytes_le (by word_lt), $hdec:term]
  simp only [$dec,*, normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields))

/-- A conditional compare with a register operand (`i = 0`). -/
theorem condCompare_reg_ok {mn : String} {w : RegWidth} {op rn m nzcv : Nat} {c : CondCode}
    (h : AArch64Asm.Encode.condCompare mn w op rn m false nzcv c = .ok f) :
    nzcv ≤ 15 ∧ f = word (sf w <<< 31 ||| op <<< 30 ||| 0x3A400000 ||| m <<< 16 |||
      condNum c <<< 12 ||| 0 <<< 11 ||| rn <<< 5 ||| nzcv) := by
  obtain ⟨-, hn, rfl⟩ := condCompare_ok h
  exact ⟨hn, rfl⟩

/-- A conditional compare with an immediate operand (`i = 1`). -/
theorem condCompare_imm_ok {mn : String} {w : RegWidth} {op rn m nzcv : Nat} {c : CondCode}
    (h : AArch64Asm.Encode.condCompare mn w op rn m true nzcv c = .ok f) :
    m ≤ 31 ∧ nzcv ≤ 15 ∧ f = word (sf w <<< 31 ||| op <<< 30 ||| 0x3A400000 ||| m <<< 16 |||
      condNum c <<< 12 ||| 1 <<< 11 ||| rn <<< 5 ||| nzcv) := by
  obtain ⟨hm, hn, rfl⟩ := condCompare_ok h
  exact ⟨hm rfl, hn, rfl⟩

/-! ## Data-processing (1 source) -/

theorem inverse_clz {w : RegWidth} {d s : RegOrZr w}
    (h : encode ⟨w, .CLZ d s⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CLZ d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x5AC00000 ||| 4 <<< 10 ||| zrNum s <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s
  decode_word (decodeNat_dp1 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp1]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_cls {w : RegWidth} {d s : RegOrZr w}
    (h : encode ⟨w, .CLS d s⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CLS d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x5AC00000 ||| 5 <<< 10 ||| zrNum s <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s
  decode_word (decodeNat_dp1 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp1]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_rbit {w : RegWidth} {d s : RegOrZr w}
    (h : encode ⟨w, .RBIT d s⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .RBIT d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x5AC00000 ||| 0 <<< 10 ||| zrNum s <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s
  decode_word (decodeNat_dp1 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp1]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_rev16 {w : RegWidth} {d s : RegOrZr w}
    (h : encode ⟨w, .REV16 d s⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .REV16 d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x5AC00000 ||| 1 <<< 10 ||| zrNum s <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s
  decode_word (decodeNat_dp1 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp1]
  simp [byWidth_sf, zr_zrNum, guard]

/-- `rev`: opcode 3 at 64 bits, 2 at 32 (where 2 at 64 bits is `rev32`). -/
theorem inverse_rev {w : RegWidth} {d s : RegOrZr w} (h : encode ⟨w, .REV d s⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .REV d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x5AC00000 ||| (if w = .W64 then 3 else 2) <<< 10 |||
    zrNum s <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s
  cases w <;>
  · simp only [sf, reduceCtorEq, ite_true, ite_false] at *
    decode_word (decodeNat_dp1 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp1]
    simp [zr_zrNum, guard]

theorem inverse_rev32 {d s : RegOrZr .W64}
    (h : encode ⟨.W64, .REV32 d s⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .REV32 d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (1 <<< 31 ||| 0x5AC00000 ||| 2 <<< 10 ||| zrNum s <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s
  decode_word (decodeNat_dp1 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp1]
  simp [zr_zrNum, guard]

/-! ## Data-processing (2 source) -/

theorem inverse_sdiv {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .SDIV d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SDIV d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1AC00000 ||| zrNum s2 <<< 16 ||| 3 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp2 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp2]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_udiv {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .UDIV d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .UDIV d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1AC00000 ||| zrNum s2 <<< 16 ||| 2 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp2 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp2]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_lslv {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .LSLV d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LSLV d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1AC00000 ||| zrNum s2 <<< 16 ||| 8 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp2 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp2]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_lsrv {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .LSRV d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LSRV d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1AC00000 ||| zrNum s2 <<< 16 ||| 9 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp2 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp2]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_asrv {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .ASRV d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ASRV d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1AC00000 ||| zrNum s2 <<< 16 ||| 10 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp2 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp2]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_rorv {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .RORV d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .RORV d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1AC00000 ||| zrNum s2 <<< 16 ||| 11 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp2 (by word_fields) (by word_fields)) using [AArch64Asm.Decode.dp2]
  simp [byWidth_sf, zr_zrNum, guard]

/-! ## Data-processing (3 source) -/

theorem inverse_madd {w : RegWidth} {d s1 s2 s3 : RegOrZr w}
    (h : encode ⟨w, .MADD d s1 s2 s3⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .MADD d s1 s2 s3⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1B000000 ||| zrNum s2 <<< 16 ||| zrNum s3 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2; have := zrNum_lt s3
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_msub {w : RegWidth} {d s1 s2 s3 : RegOrZr w}
    (h : encode ⟨w, .MSUB d s1 s2 s3⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .MSUB d s1 s2 s3⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0x1B008000 ||| zrNum s2 <<< 16 ||| zrNum s3 <<< 10 |||
    zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2; have := zrNum_lt s3
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [byWidth_sf, zr_zrNum, guard]

/-- `smulh`: the encoder writes `Ra = 31`, which the decoder requires. -/
theorem inverse_smulh {d s1 s2 : RegOrZr .W64}
    (h : encode ⟨.W64, .SMULH d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .SMULH d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (0x9B400000 ||| zrNum s2 <<< 16 ||| 31 <<< 10 ||| zrNum s1 <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [zr_zrNum, guard]

/-- `umulh`: the encoder writes `Ra = 31`, which the decoder requires. -/
theorem inverse_umulh {d s1 s2 : RegOrZr .W64}
    (h : encode ⟨.W64, .UMULH d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .UMULH d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (0x9BC00000 ||| zrNum s2 <<< 16 ||| 31 <<< 10 ||| zrNum s1 <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [zr_zrNum, guard]

theorem inverse_smaddl {d s3 : RegOrZr .W64} {s1 s2 : RegOrZr .W32}
    (h : encode ⟨.W64, .SMADDL d s1 s2 s3⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .SMADDL d s1 s2 s3⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (0x9B200000 ||| zrNum s2 <<< 16 ||| zrNum s3 <<< 10 ||| zrNum s1 <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2; have := zrNum_lt s3
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [zr_zrNum, guard]

theorem inverse_umaddl {d s3 : RegOrZr .W64} {s1 s2 : RegOrZr .W32}
    (h : encode ⟨.W64, .UMADDL d s1 s2 s3⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .UMADDL d s1 s2 s3⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (0x9BA00000 ||| zrNum s2 <<< 16 ||| zrNum s3 <<< 10 ||| zrNum s1 <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2; have := zrNum_lt s3
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [zr_zrNum, guard]

theorem inverse_smsubl {d s3 : RegOrZr .W64} {s1 s2 : RegOrZr .W32}
    (h : encode ⟨.W64, .SMSUBL d s1 s2 s3⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .SMSUBL d s1 s2 s3⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (0x9B208000 ||| zrNum s2 <<< 16 ||| zrNum s3 <<< 10 ||| zrNum s1 <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2; have := zrNum_lt s3
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [zr_zrNum, guard]

theorem inverse_umsubl {d s3 : RegOrZr .W64} {s1 s2 : RegOrZr .W32}
    (h : encode ⟨.W64, .UMSUBL d s1 s2 s3⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .UMSUBL d s1 s2 s3⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (0x9BA08000 ||| zrNum s2 <<< 16 ||| zrNum s3 <<< 10 ||| zrNum s1 <<< 5 |||
    zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2; have := zrNum_lt s3
  decode_word (decodeNat_dp3 (by word_fields)) using [AArch64Asm.Decode.dp3]
  simp [zr_zrNum, guard]

/-! ## Add/subtract (with carry) -/

theorem inverse_adc {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .ADC d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ADC d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0 <<< 30 ||| 0 <<< 29 ||| 0x1A000000 |||
    zrNum s2 <<< 16 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_addSubCarry (by word_fields)) using [AArch64Asm.Decode.addSubCarry]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_adcs {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .ADCS d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ADCS d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0 <<< 30 ||| 1 <<< 29 ||| 0x1A000000 |||
    zrNum s2 <<< 16 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_addSubCarry (by word_fields)) using [AArch64Asm.Decode.addSubCarry]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_sbc {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .SBC d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SBC d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 1 <<< 30 ||| 0 <<< 29 ||| 0x1A000000 |||
    zrNum s2 <<< 16 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_addSubCarry (by word_fields)) using [AArch64Asm.Decode.addSubCarry]
  simp [byWidth_sf, zr_zrNum, guard]

theorem inverse_sbcs {w : RegWidth} {d s1 s2 : RegOrZr w}
    (h : encode ⟨w, .SBCS d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SBCS d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 1 <<< 30 ||| 1 <<< 29 ||| 0x1A000000 |||
    zrNum s2 <<< 16 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_addSubCarry (by word_fields)) using [AArch64Asm.Decode.addSubCarry]
  simp [byWidth_sf, zr_zrNum, guard]

/-! ## Conditional select -/

theorem inverse_csel {w : RegWidth} {d s1 s2 : RegOrZr w} {c : CondCode}
    (h : encode ⟨w, .CSEL d s1 s2 c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CSEL d s1 s2 c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0 <<< 30 ||| 0x1A800000 ||| zrNum s2 <<< 16 |||
    condNum c <<< 12 ||| 0 <<< 10 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt d
  have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_condSelect (by word_fields)) using [AArch64Asm.Decode.condSelect]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

theorem inverse_csinc {w : RegWidth} {d s1 s2 : RegOrZr w} {c : CondCode}
    (h : encode ⟨w, .CSINC d s1 s2 c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CSINC d s1 s2 c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 0 <<< 30 ||| 0x1A800000 ||| zrNum s2 <<< 16 |||
    condNum c <<< 12 ||| 1 <<< 10 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt d
  have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_condSelect (by word_fields)) using [AArch64Asm.Decode.condSelect]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

theorem inverse_csinv {w : RegWidth} {d s1 s2 : RegOrZr w} {c : CondCode}
    (h : encode ⟨w, .CSINV d s1 s2 c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CSINV d s1 s2 c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 1 <<< 30 ||| 0x1A800000 ||| zrNum s2 <<< 16 |||
    condNum c <<< 12 ||| 0 <<< 10 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt d
  have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_condSelect (by word_fields)) using [AArch64Asm.Decode.condSelect]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

theorem inverse_csneg {w : RegWidth} {d s1 s2 : RegOrZr w} {c : CondCode}
    (h : encode ⟨w, .CSNEG d s1 s2 c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CSNEG d s1 s2 c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : okWord (sf w <<< 31 ||| 1 <<< 30 ||| 0x1A800000 ||| zrNum s2 <<< 16 |||
    condNum c <<< 12 ||| 1 <<< 10 ||| zrNum s1 <<< 5 ||| zrNum d) = .ok f := h
  obtain rfl := word_bytes h hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt d
  have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_condSelect (by word_fields)) using [AArch64Asm.Decode.condSelect]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

/-! ## Conditional compare -/

theorem inverse_ccmpReg {w : RegWidth} {s1 s2 : RegOrZr w} {nzcv : Nat} {c : CondCode}
    (h : encode ⟨w, .CCMP_reg s1 s2 nzcv c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CCMP_reg s1 s2 nzcv c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.condCompare "ccmp" w 1 (zrNum s1) (zrNum s2) false nzcv c
      = .ok f := h
  obtain ⟨hn, rfl⟩ := condCompare_reg_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_condCompare (by word_fields)) using [AArch64Asm.Decode.condCompare]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

theorem inverse_ccmpImm {w : RegWidth} {s1 : RegOrZr w} {i nzcv : Nat} {c : CondCode}
    (h : encode ⟨w, .CCMP_imm s1 i nzcv c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CCMP_imm s1 i nzcv c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.condCompare "ccmp" w 1 (zrNum s1) i true nzcv c = .ok f := h
  obtain ⟨hi, hn, rfl⟩ := condCompare_imm_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt s1
  decode_word (decodeNat_condCompare (by word_fields)) using [AArch64Asm.Decode.condCompare]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

theorem inverse_ccmnReg {w : RegWidth} {s1 s2 : RegOrZr w} {nzcv : Nat} {c : CondCode}
    (h : encode ⟨w, .CCMN_reg s1 s2 nzcv c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CCMN_reg s1 s2 nzcv c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.condCompare "ccmn" w 0 (zrNum s1) (zrNum s2) false nzcv c
      = .ok f := h
  obtain ⟨hn, rfl⟩ := condCompare_reg_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt s1; have := zrNum_lt s2
  decode_word (decodeNat_condCompare (by word_fields)) using [AArch64Asm.Decode.condCompare]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

theorem inverse_ccmnImm {w : RegWidth} {s1 : RegOrZr w} {i nzcv : Nat} {c : CondCode}
    (h : encode ⟨w, .CCMN_imm s1 i nzcv c⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .CCMN_imm s1 i nzcv c⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.condCompare "ccmn" w 0 (zrNum s1) i true nzcv c = .ok f := h
  obtain ⟨hi, hn, rfl⟩ := condCompare_imm_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := condNum_lt c; have := zrNum_lt s1
  decode_word (decodeNat_condCompare (by word_fields)) using [AArch64Asm.Decode.condCompare]
  simp [byWidth_sf, zr_zrNum, cond_condNum, guard]

/-! ## Logical (shifted register) -/

theorem inverse_andShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .AND_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .AND_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "and" w 0 0 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_andsShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .ANDS_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ANDS_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "ands" w 3 0 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_orrShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .ORR_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ORR_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "orr" w 1 0 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_ornShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .ORN_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ORN_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "orn" w 1 1 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_eorShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .EOR_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .EOR_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "eor" w 2 0 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_eonShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .EON_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .EON_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "eon" w 2 1 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_bicShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .BIC_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .BIC_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "bic" w 0 1 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

theorem inverse_bicsShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .BICS_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .BICS_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.logicalShift "bics" w 3 1 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hb, rfl⟩ := logicalShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  decode_word (decodeNat_logicalShift (by word_fields)) using [AArch64Asm.Decode.logicalShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, guard]
  all_goals word_fields

/-! ## Add/subtract (shifted register) -/

theorem inverse_addShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .ADD_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ADD_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubShift "add" w 0 0 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hs, hb, rfl⟩ := addSubShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  have h3 : shiftNum s2.shift ≠ 3 := by revert hs; cases s2.shift <;> decide
  decode_word (decodeNat_addSubShift (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, h3, guard]
  all_goals word_fields

theorem inverse_addsShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .ADDS_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ADDS_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubShift "adds" w 0 1 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hs, hb, rfl⟩ := addSubShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  have h3 : shiftNum s2.shift ≠ 3 := by revert hs; cases s2.shift <;> decide
  decode_word (decodeNat_addSubShift (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, h3, guard]
  all_goals word_fields

theorem inverse_subShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .SUB_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SUB_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubShift "sub" w 1 0 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hs, hb, rfl⟩ := addSubShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  have h3 : shiftNum s2.shift ≠ 3 := by revert hs; cases s2.shift <;> decide
  decode_word (decodeNat_addSubShift (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, h3, guard]
  all_goals word_fields

theorem inverse_subsShift {w : RegWidth} {d s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (h : encode ⟨w, .SUBS_s d s1 s2⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SUBS_s d s1 s2⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubShift "subs" w 1 1 (zrNum d) (zrNum s1) s2 = .ok f := h
  obtain ⟨hs, hb, rfl⟩ := addSubShift_ok h
  obtain ⟨ha, hl, hsr⟩ := shiftedReg_word hb
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2.reg
  have := shiftNum_lt s2.shift
  have h3 : shiftNum s2.shift ≠ 3 := by revert hs; cases s2.shift <;> decide
  decode_word (decodeNat_addSubShift (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubShift]
  simp only [byWidth_sf, hl]
  rw [hsr _ ?_ ?_ ?_]
  · simp [zr_zrNum, h3, guard]
  all_goals word_fields

/-! ## Add/subtract (extended register) -/

theorem inverse_addExt {w : RegWidth} {d : RegOrSp w} {s1 : RegOrSp w} {e : ExtRegExpr}
    (h : encode ⟨w, .ADD_e d s1 (.ext e)⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ADD_e d s1 (.ext e)⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubExt "add" w 0 0 (spNum d) (spNum s1) e = .ok f := h
  obtain ⟨hw, rfl⟩ := addSubExt_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := spNum_lt d; have := spNum_lt s1; have := zrNum_lt e.reg.reg
  have := extendNum_lt e.ext.type; have := extendAmountNum_le e.ext.amount
  decode_word (decodeNat_addSubExt (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubExt]
  simp [byWidth_sf, extReg_eq hw, sp_spNum, extendType_extendNum,
    extendAmount_extendAmountNum, extendAmountNum_le, normImm, guard]

theorem inverse_addsExt {w : RegWidth} {d : RegOrZr w} {s1 : RegOrSp w} {e : ExtRegExpr}
    (h : encode ⟨w, .ADDS_e d s1 (.ext e)⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .ADDS_e d s1 (.ext e)⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubExt "adds" w 0 1 (zrNum d) (spNum s1) e = .ok f := h
  obtain ⟨hw, rfl⟩ := addSubExt_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := spNum_lt s1; have := zrNum_lt e.reg.reg
  have := extendNum_lt e.ext.type; have := extendAmountNum_le e.ext.amount
  decode_word (decodeNat_addSubExt (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubExt]
  simp [byWidth_sf, extReg_eq hw, zr_zrNum, sp_spNum, extendType_extendNum,
    extendAmount_extendAmountNum, extendAmountNum_le, normImm, guard]

theorem inverse_subExt {w : RegWidth} {d : RegOrSp w} {s1 : RegOrSp w} {e : ExtRegExpr}
    (h : encode ⟨w, .SUB_e d s1 (.ext e)⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SUB_e d s1 (.ext e)⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubExt "sub" w 1 0 (spNum d) (spNum s1) e = .ok f := h
  obtain ⟨hw, rfl⟩ := addSubExt_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := spNum_lt d; have := spNum_lt s1; have := zrNum_lt e.reg.reg
  have := extendNum_lt e.ext.type; have := extendAmountNum_le e.ext.amount
  decode_word (decodeNat_addSubExt (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubExt]
  simp [byWidth_sf, extReg_eq hw, sp_spNum, extendType_extendNum,
    extendAmount_extendAmountNum, extendAmountNum_le, normImm, guard]

theorem inverse_subsExt {w : RegWidth} {d : RegOrZr w} {s1 : RegOrSp w} {e : ExtRegExpr}
    (h : encode ⟨w, .SUBS_e d s1 (.ext e)⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .SUBS_e d s1 (.ext e)⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.addSubExt "subs" w 1 1 (zrNum d) (spNum s1) e = .ok f := h
  obtain ⟨hw, rfl⟩ := addSubExt_ok h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := spNum_lt s1; have := zrNum_lt e.reg.reg
  have := extendNum_lt e.ext.type; have := extendAmountNum_le e.ext.amount
  decode_word (decodeNat_addSubExt (by word_fields) (by word_fields))
    using [AArch64Asm.Decode.addSubExt]
  simp [byWidth_sf, extReg_eq hw, zr_zrNum, sp_spNum, extendType_extendNum,
    extendAmount_extendAmountNum, extendAmountNum_le, normImm, guard]

/-! ## The class -/

/-- The instructions of the data-processing register classes, one constructor per `Operation`
constructor (for `ADD_e`, `ADDS_e`, `SUB_e` and `SUBS_e`, only the extended-register operand
`.ext`; the immediate is data-processing immediate's). -/
inductive Covers : Instr → Prop
  | CLZ {w : RegWidth} (d s : RegOrZr w) : Covers ⟨w, .CLZ d s⟩
  | CLS {w : RegWidth} (d s : RegOrZr w) : Covers ⟨w, .CLS d s⟩
  | RBIT {w : RegWidth} (d s : RegOrZr w) : Covers ⟨w, .RBIT d s⟩
  | REV {w : RegWidth} (d s : RegOrZr w) : Covers ⟨w, .REV d s⟩
  | REV16 {w : RegWidth} (d s : RegOrZr w) : Covers ⟨w, .REV16 d s⟩
  | REV32 (d s : RegOrZr .W64) : Covers ⟨.W64, .REV32 d s⟩
  | SDIV {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .SDIV d s1 s2⟩
  | UDIV {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .UDIV d s1 s2⟩
  | LSLV {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .LSLV d s1 s2⟩
  | LSRV {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .LSRV d s1 s2⟩
  | ASRV {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .ASRV d s1 s2⟩
  | RORV {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .RORV d s1 s2⟩
  | ADC {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .ADC d s1 s2⟩
  | ADCS {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .ADCS d s1 s2⟩
  | SBC {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .SBC d s1 s2⟩
  | SBCS {w : RegWidth} (d s1 s2 : RegOrZr w) : Covers ⟨w, .SBCS d s1 s2⟩
  | MADD {w : RegWidth} (d s1 s2 s3 : RegOrZr w) : Covers ⟨w, .MADD d s1 s2 s3⟩
  | MSUB {w : RegWidth} (d s1 s2 s3 : RegOrZr w) : Covers ⟨w, .MSUB d s1 s2 s3⟩
  | SMULH (d s1 s2 : RegOrZr .W64) : Covers ⟨.W64, .SMULH d s1 s2⟩
  | UMULH (d s1 s2 : RegOrZr .W64) : Covers ⟨.W64, .UMULH d s1 s2⟩
  | SMADDL (d : RegOrZr .W64) (s1 s2 : RegOrZr .W32) (s3 : RegOrZr .W64)
      : Covers ⟨.W64, .SMADDL d s1 s2 s3⟩
  | UMADDL (d : RegOrZr .W64) (s1 s2 : RegOrZr .W32) (s3 : RegOrZr .W64)
      : Covers ⟨.W64, .UMADDL d s1 s2 s3⟩
  | SMSUBL (d : RegOrZr .W64) (s1 s2 : RegOrZr .W32) (s3 : RegOrZr .W64)
      : Covers ⟨.W64, .SMSUBL d s1 s2 s3⟩
  | UMSUBL (d : RegOrZr .W64) (s1 s2 : RegOrZr .W32) (s3 : RegOrZr .W64)
      : Covers ⟨.W64, .UMSUBL d s1 s2 s3⟩
  | CSEL {w : RegWidth} (d s1 s2 : RegOrZr w) (c : CondCode) : Covers ⟨w, .CSEL d s1 s2 c⟩
  | CSINC {w : RegWidth} (d s1 s2 : RegOrZr w) (c : CondCode) : Covers ⟨w, .CSINC d s1 s2 c⟩
  | CSINV {w : RegWidth} (d s1 s2 : RegOrZr w) (c : CondCode) : Covers ⟨w, .CSINV d s1 s2 c⟩
  | CSNEG {w : RegWidth} (d s1 s2 : RegOrZr w) (c : CondCode) : Covers ⟨w, .CSNEG d s1 s2 c⟩
  | CCMP_reg {w : RegWidth} (s1 s2 : RegOrZr w) (nzcv : Nat) (c : CondCode)
      : Covers ⟨w, .CCMP_reg s1 s2 nzcv c⟩
  | CCMP_imm {w : RegWidth} (s1 : RegOrZr w) (i nzcv : Nat) (c : CondCode)
      : Covers ⟨w, .CCMP_imm s1 i nzcv c⟩
  | CCMN_reg {w : RegWidth} (s1 s2 : RegOrZr w) (nzcv : Nat) (c : CondCode)
      : Covers ⟨w, .CCMN_reg s1 s2 nzcv c⟩
  | CCMN_imm {w : RegWidth} (s1 : RegOrZr w) (i nzcv : Nat) (c : CondCode)
      : Covers ⟨w, .CCMN_imm s1 i nzcv c⟩
  | AND_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .AND_s d s1 s2⟩
  | ANDS_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .ANDS_s d s1 s2⟩
  | ORR_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .ORR_s d s1 s2⟩
  | ORN_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .ORN_s d s1 s2⟩
  | EOR_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .EOR_s d s1 s2⟩
  | EON_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .EON_s d s1 s2⟩
  | BIC_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .BIC_s d s1 s2⟩
  | BICS_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .BICS_s d s1 s2⟩
  | ADD_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .ADD_s d s1 s2⟩
  | ADDS_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .ADDS_s d s1 s2⟩
  | SUB_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .SUB_s d s1 s2⟩
  | SUBS_s {w : RegWidth} (d s1 : RegOrZr w) (s2 : ShiftRegExpr w) : Covers ⟨w, .SUBS_s d s1 s2⟩
  | ADD_e {w : RegWidth} (d : RegOrSp w) (s1 : RegOrSp w) (e : ExtRegExpr)
      : Covers ⟨w, .ADD_e d s1 (.ext e)⟩
  | ADDS_e {w : RegWidth} (d : RegOrZr w) (s1 : RegOrSp w) (e : ExtRegExpr)
      : Covers ⟨w, .ADDS_e d s1 (.ext e)⟩
  | SUB_e {w : RegWidth} (d : RegOrSp w) (s1 : RegOrSp w) (e : ExtRegExpr)
      : Covers ⟨w, .SUB_e d s1 (.ext e)⟩
  | SUBS_e {w : RegWidth} (d : RegOrZr w) (s1 : RegOrSp w) (e : ExtRegExpr)
      : Covers ⟨w, .SUBS_e d s1 (.ext e)⟩

/-- The encoder inverse for the data-processing register classes (step 19.19). It covers exactly the
`Operation` constructors `CLZ`, `CLS`, `RBIT`, `REV`, `REV16`, `REV32`, `SDIV`, `UDIV`, `LSLV`,
`LSRV`, `ASRV`, `RORV`, `ADC`, `ADCS`, `SBC`, `SBCS`, `MADD`, `MSUB`, `SMULH`, `UMULH`,
`SMADDL`, `UMADDL`, `SMSUBL`, `UMSUBL`, `CSEL`, `CSINC`, `CSINV`, `CSNEG`, `CCMP_reg`,
`CCMP_imm`, `CCMN_reg`, `CCMN_imm`, `AND_s`, `ANDS_s`, `ORR_s`, `ORN_s`, `EOR_s`, `EON_s`,
`BIC_s`, `BICS_s`, `ADD_s`, `ADDS_s`, `SUB_s`, `SUBS_s`, at every width and every value of their
arguments, and `ADD_e`, `ADDS_e`, `SUB_e` and `SUBS_e` with an extended-register operand
(`.ext`) (`Covers`). -/
theorem inverse {i : Instr} (hc : Covers i) (h : encode i = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc i) := by
  cases hc with
  | CLZ => exact inverse_clz h hr
  | CLS => exact inverse_cls h hr
  | RBIT => exact inverse_rbit h hr
  | REV => exact inverse_rev h hr
  | REV16 => exact inverse_rev16 h hr
  | REV32 => exact inverse_rev32 h hr
  | SDIV => exact inverse_sdiv h hr
  | UDIV => exact inverse_udiv h hr
  | LSLV => exact inverse_lslv h hr
  | LSRV => exact inverse_lsrv h hr
  | ASRV => exact inverse_asrv h hr
  | RORV => exact inverse_rorv h hr
  | ADC => exact inverse_adc h hr
  | ADCS => exact inverse_adcs h hr
  | SBC => exact inverse_sbc h hr
  | SBCS => exact inverse_sbcs h hr
  | MADD => exact inverse_madd h hr
  | MSUB => exact inverse_msub h hr
  | SMULH => exact inverse_smulh h hr
  | UMULH => exact inverse_umulh h hr
  | SMADDL => exact inverse_smaddl h hr
  | UMADDL => exact inverse_umaddl h hr
  | SMSUBL => exact inverse_smsubl h hr
  | UMSUBL => exact inverse_umsubl h hr
  | CSEL => exact inverse_csel h hr
  | CSINC => exact inverse_csinc h hr
  | CSINV => exact inverse_csinv h hr
  | CSNEG => exact inverse_csneg h hr
  | CCMP_reg => exact inverse_ccmpReg h hr
  | CCMP_imm => exact inverse_ccmpImm h hr
  | CCMN_reg => exact inverse_ccmnReg h hr
  | CCMN_imm => exact inverse_ccmnImm h hr
  | AND_s => exact inverse_andShift h hr
  | ANDS_s => exact inverse_andsShift h hr
  | ORR_s => exact inverse_orrShift h hr
  | ORN_s => exact inverse_ornShift h hr
  | EOR_s => exact inverse_eorShift h hr
  | EON_s => exact inverse_eonShift h hr
  | BIC_s => exact inverse_bicShift h hr
  | BICS_s => exact inverse_bicsShift h hr
  | ADD_s => exact inverse_addShift h hr
  | ADDS_s => exact inverse_addsShift h hr
  | SUB_s => exact inverse_subShift h hr
  | SUBS_s => exact inverse_subsShift h hr
  | ADD_e => exact inverse_addExt h hr
  | ADDS_e => exact inverse_addsExt h hr
  | SUB_e => exact inverse_subExt h hr
  | SUBS_e => exact inverse_subsExt h hr

end AArch64Asm.Decode.Inverse.DataReg
