/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Resolve

/-!
# The encoder inverse: data-processing (immediate)

The encoder inverse (milestone 19, step 19.18) for the data-processing (immediate) classes:
for each `encodeOp` arm of "PC-rel. addressing", "Add/subtract (immediate)", "Logical
(immediate)", "Move wide (immediate)", "Bitfield" and "Extract", the full statement

  `encode i = .ok f → f.resolveWith S pc = .ok bs →
     decodeBytes bs = some (normalise S pc i)`

(`AArch64Asm.Decode.Normalise`), one theorem per arm, and `inverse (hc : Covers i) h hr` over
the class, which step 19.22 calls from its dispatch over `encodeOp`'s arms. Each follows the recipe of
`AArch64Asm.Decode.Inverse.Resolve`: the arm's encoder call is taken from `h` by unfolding,
not by `simp` on `encodeOp`.

* **Shared word lemmas.** The arms of a class differ only in their fixed fields, so each class
  has one lemma from the encoder's success to the decoded instruction, with the fixed fields as
  numbers (`bitfield_word`, `moveWide_word`, `logicalImm_word`, `addSubImm_word`); the arm
  instantiates it and reads the operation back (`zr_zrNum`, `sp_spNum`).
* **Logical immediates.** The decoder reads the width first and the rest of the instruction
  depends on it, so `logicalImm_word` rewrites `field x 31 1` to `sf w` before `word_fields`
  (which cannot rewrite under the dependency). The immediate comes back through
  `decodeBitMask_encodeBitMask`, and the decoder's check that the fields are `encodeBitMask`'s
  is the encoder's choice itself; the fields fit by `encodeBitMask_bounds`.
* **The low-12 operators and `:tprel_hi12:`.** Only `add` takes them: `:lo12:`,
  `:tprel_lo12_nc:` and `:tlsdesc_lo12:` without `lsl #12` (`ADD_ABS_LO12_NC`,
  `TLSLE_ADD_TPREL_LO12_NC`, `TLSDESC_ADD_LO12`, `apply_addLo12`, `addSubImm_lo12_word`), and
  `:tprel_hi12:` with it (`TLSLE_ADD_TPREL_HI12`, `apply_hi12`, whose
  range check gives the field's value back); the other arms' encoders refuse them. Their value
  does not depend on the place (`value_of_not_pcrel`).
* **`adrp`.** Four target forms: a literal page displacement (`page_lit`), `sym + k` and
  `:pg_hi21:(sym + k)` (`ADR_PREL_PG_HI21`, through `adrp_page`), and a GOT entry's page
  (`:got:s`, `:gottprel:s`, `:tlsdesc:s`: `RelocKind.gotPage`, through `adrp_page` too); a
  literal under `:pg_hi21:` is refused by the encoder.
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse.DataImm

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment)

/-! ## Extract -/

/-- `extr`: the encoder's bound on `lsb` against `widthBits w`. -/
theorem extr {w : RegWidth} {d s1 s2 : RegOrZr w} {lsb : Nat}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .EXTR d s1 s2 lsb⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .EXTR d s1 s2 lsb⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.extract w (zrNum d) (zrNum s1) (zrNum s2) lsb = .ok f := h
  simp only [AArch64Asm.Encode.extract, ↓inRange_bind_ok, pure_eq_ok] at h
  obtain ⟨⟨-, hl⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  have := widthBits_le w
  rw [decodeBytes_le (by word_lt), decodeNat_extract (by word_fields)]
  simp only [AArch64Asm.Decode.extract, normaliseCore, normaliseBranch, normaliseMem,
    normaliseData]
  word_fields
  have hl : lsb < widthBits w := by omega
  simp [widthBits_width_sf, byWidth_sf, zr_zrNum, guard, hl]

/-! ## Bitfield -/

/-- A bitfield word the encoder accepts decodes to the operation its `opc` names. -/
theorem bitfield_word {mn : String} {w : RegWidth} {opc : Nat} (ho : opc < 3)
    {d s : RegOrZr w} {r m : Nat} {f : Fragment RelocKind} {S} {pc : Int} {bs : List UInt8}
    (h : AArch64Asm.Encode.bitfield mn w opc (zrNum d) (zrNum s) r m = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some ⟨w, if opc = 0 then .SBFM d s r m else if opc = 1 then .BFM d s r m
      else .UBFM d s r m⟩ := by
  simp only [AArch64Asm.Encode.bitfield, ↓inRange_bind_ok, pure_eq_ok] at h
  obtain ⟨⟨-, hr1⟩, ⟨-, hs1⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s
  have := widthBits_le w
  have hr2 : r < widthBits w := by omega
  have hs2 : m < widthBits w := by omega
  rw [decodeBytes_le (by word_lt), decodeNat_bitfield (by word_fields)]
  simp only [AArch64Asm.Decode.bitfield]
  word_fields
  simp [widthBits_width_sf, byWidth_sf, zr_zrNum, guard, hr2, hs2, show opc ≠ 3 by omega]

/-- `sbfm`: `opc` 0. -/
theorem sbfm {w : RegWidth} {d s : RegOrZr w} {r m : Nat}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .SBFM d s r m⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .SBFM d s r m⟩) := by
  rw [normalise_of_ok h hr]
  exact bitfield_word (opc := 0) (by decide) h hr

/-- `bfm`: `opc` 1. -/
theorem bfm {w : RegWidth} {d s : RegOrZr w} {r m : Nat}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .BFM d s r m⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .BFM d s r m⟩) := by
  rw [normalise_of_ok h hr]
  exact bitfield_word (opc := 1) (by decide) h hr

/-- `ubfm`: `opc` 2. -/
theorem ubfm {w : RegWidth} {d s : RegOrZr w} {r m : Nat}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .UBFM d s r m⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .UBFM d s r m⟩) := by
  rw [normalise_of_ok h hr]
  exact bitfield_word (opc := 2) (by decide) h hr

/-! ## Move wide -/

/-- A move-wide word the encoder accepts decodes to the operation its `opc` names, with the
immediate folded. -/
theorem moveWide_word {mn : String} {w : RegWidth} {opc : Nat} (ho : opc = 0 ∨ opc = 2 ∨ opc = 3)
    {d : RegOrZr w} {e : ConstExpr} {sh : MovShift w} {f : Fragment RelocKind} {S} {pc : Int}
    {bs : List UInt8}
    (h : AArch64Asm.Encode.moveWide mn w opc (zrNum d) e sh = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some ⟨w, moveOp opc (zrNum d) (fold e) sh⟩ := by
  simp only [AArch64Asm.Encode.moveWide, ↓inRange_bind_ok, bind_eq_ok, pure_eq_ok] at h
  obtain ⟨v, hv, ⟨h0, h1⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  rw [fold_of_constOf hv]
  have := sf_lt w; have := zrNum_lt d
  have hv' : v.toNat < 65536 := by omega
  have hsh : sh.toNat / 16 < 4 := by cases sh <;> simp
  rw [decodeBytes_le (by word_lt), decodeNat_moveWide (by word_fields)]
  simp only [AArch64Asm.Decode.moveWide]
  word_fields
  rw [show ((v.toNat : Nat) : Int) = v from Int.toNat_of_nonneg h0]
  cases w <;> cases sh <;> rcases ho with rfl | rfl | rfl <;> simp [guard, sf]

/-- `movz`: `opc` 2, the immediate folded. -/
theorem movz {w : RegWidth} {d : RegOrZr w} {e : ConstExpr} {sh : MovShift w}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .MOVZ d e sh⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .MOVZ d e sh⟩) := by
  rw [normalise_of_ok h hr]
  have := moveWide_word (opc := 2) (by decide) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [moveOp, zr_zrNum] using this

/-- `movk`: `opc` 3, the immediate folded. -/
theorem movk {w : RegWidth} {d : RegOrZr w} {e : ConstExpr} {sh : MovShift w}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .MOVK d e sh⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .MOVK d e sh⟩) := by
  rw [normalise_of_ok h hr]
  have := moveWide_word (opc := 3) (by decide) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [moveOp, zr_zrNum] using this

/-- `movn`: `opc` 0, the immediate folded. -/
theorem movn {w : RegWidth} {d : RegOrZr w} {e : ConstExpr} {sh : MovShift w}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .MOVN d e sh⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .MOVN d e sh⟩) := by
  rw [normalise_of_ok h hr]
  have := moveWide_word (opc := 0) (by decide) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [moveOp, zr_zrNum] using this

/-! ## Logical (immediate) -/

/-- A logical-immediate word the encoder accepts decodes to the operation its `opc` names, with
the immediate as its `w`-bit pattern (`decodeBitMask_encodeBitMask`; the decoder's check that the
fields are `encodeBitMask`'s is the encoder's own choice). -/
theorem logicalImm_word {mn : String} {w : RegWidth} {opc rd rn : Nat} (ho : opc < 4)
    (hd : rd < 32) (hn : rn < 32) {e : ConstExpr} {f : Fragment RelocKind} {S} {pc : Int}
    {bs : List UInt8}
    (h : AArch64Asm.Encode.logicalImm mn w opc rd rn e = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some ⟨w, if opc = 0 then .AND_i (sp w rd) (zr w rn) (logicalConst w e)
      else if opc = 1 then .ORR_i (sp w rd) (zr w rn) (logicalConst w e)
      else if opc = 2 then .EOR_i (sp w rd) (zr w rn) (logicalConst w e)
      else .ANDS_i (zr w rd) (zr w rn) (logicalConst w e)⟩ := by
  simp only [AArch64Asm.Encode.logicalImm, bind_eq_ok] at h
  obtain ⟨v, hv, h⟩ := h
  -- Strip the 32-bit range check, then split on the encoder's bitmask match.
  replace h := (ite_inRange_bind_ok.1 h).2
  split at h
  · cases h
  · rename_i b hb
    simp only [pure_eq_ok] at h
    subst h
    rw [resolveWith_word] at hr; cases hr
    rw [logicalConst_of_constOf hv]
    have := sf_lt w
    obtain ⟨b1, b2, b3⟩ := encodeBitMask_bounds hb
    have hdec := decodeBitMask_encodeBitMask hb
    have hlt : sf w <<< 31 ||| opc <<< 29 ||| 0x12000000 ||| b.n <<< 22 ||| b.immr <<< 16 |||
        b.imms <<< 10 ||| rn <<< 5 ||| rd < 2 ^ 32 := by word_lt
    generalize hx : sf w <<< 31 ||| opc <<< 29 ||| 0x12000000 ||| b.n <<< 22 ||| b.immr <<< 16 |||
        b.imms <<< 10 ||| rn <<< 5 ||| rd = x at hlt
    -- The width is read first, and the rest of the instruction depends on it.
    have h31 : field x 31 1 = sf w := by subst hx; word_fields
    rw [decodeBytes_le hlt, decodeNat_logicalImm (by subst hx; word_fields)]
    simp only [AArch64Asm.Decode.logicalImm]
    rw [h31, width_sf]
    subst hx
    word_fields
    simp [hdec, hb, guard]

/-- `and` (immediate): `opc` 0. -/
theorem and_i {w : RegWidth} {d : RegOrSp w} {s : RegOrZr w} {e : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .AND_i d s e⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .AND_i d s e⟩) := by
  rw [normalise_of_ok h hr]
  have := logicalImm_word (opc := 0) (by decide) (spNum_lt d) (zrNum_lt s) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [sp_spNum, zr_zrNum] using this

/-- `orr` (immediate): `opc` 1. -/
theorem orr_i {w : RegWidth} {d : RegOrSp w} {s : RegOrZr w} {e : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .ORR_i d s e⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .ORR_i d s e⟩) := by
  rw [normalise_of_ok h hr]
  have := logicalImm_word (opc := 1) (by decide) (spNum_lt d) (zrNum_lt s) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [sp_spNum, zr_zrNum] using this

/-- `eor` (immediate): `opc` 2. -/
theorem eor_i {w : RegWidth} {d : RegOrSp w} {s : RegOrZr w} {e : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .EOR_i d s e⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .EOR_i d s e⟩) := by
  rw [normalise_of_ok h hr]
  have := logicalImm_word (opc := 2) (by decide) (spNum_lt d) (zrNum_lt s) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [sp_spNum, zr_zrNum] using this

/-- `ands` (immediate): `opc` 3. -/
theorem ands_i {w : RegWidth} {d : RegOrZr w} {s : RegOrZr w} {e : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .ANDS_i d s e⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .ANDS_i d s e⟩) := by
  rw [normalise_of_ok h hr]
  have := logicalImm_word (opc := 3) (by decide) (zrNum_lt d) (zrNum_lt s) h hr
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  simpa [zr_zrNum, zr_zrNum] using this

/-! ## Add/subtract (immediate) -/

/-- A low-12 `add` immediate (`ADD_ABS_LO12_NC`, `TLSLE_ADD_TPREL_LO12_NC`,
`TLSDESC_ADD_LO12`), resolved: the fields of the word, with the immediate the normal form's
(`he`, the kind's low 12 bits, which do not depend on the place). -/
theorem addSubImm_lo12_word {w : RegWidth} {op s rd rn : Nat} (hop : op < 2) (hs : s < 2)
    (hd : rd < 32) (hn : rn < 32) {e : ConstExpr} {k : RelocKind} {l : Kraken.Label} {a : Int}
    (hk : k = .addAbsLo12Nc ∨ k = .tlsleAddTprelLo12Nc ∨ k = .tlsdescAddLo12) {S : SymMap}
    (he : ∀ x, S k l = some x → addImm S e = imm (k.value (x + a) 0 % 4096))
    {pc : Int} {bs : List UInt8}
    (hr : (wordFix (sf w <<< 31 ||| op <<< 30 ||| s <<< 29 ||| 0x11000000 ||| 0 <<< 22 |||
      rn <<< 5 ||| rd) k l a).resolveWith S pc = .ok bs) :
    ∃ x, decodeBytes bs = Decode.addSubImm x ∧ field x 31 1 = sf w ∧ field x 30 1 = op ∧
      field x 29 1 = s ∧ field x 5 5 = rn ∧ field x 0 5 = rd ∧ field x 22 1 = 0 ∧
      imm (field x 10 12) = addImm S e := by
  have := sf_lt w
  obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
  have hap := apply_addLo12 hk (by word_lt) (by word_fields) hap
  subst hap
  refine ⟨_, (decodeBytes_le (by word_lt)).trans (decodeNat_addSubImm (by word_fields)), ?_⟩
  have hv0 : 0 ≤ k.value (x + a) pc % 4096 := Int.emod_nonneg _ (by decide)
  have hv1 : k.value (x + a) pc % 4096 < 4096 := Int.emod_lt_of_pos _ (by decide)
  have hb := bitsOf_lt (k.value (x + a) pc % 4096) 12
  refine ⟨by word_fields, by word_fields, by word_fields, by word_fields, by word_fields,
    by word_fields, ?_⟩
  rw [he x hx, value_of_not_pcrel (by rcases hk with rfl | rfl | rfl <;> rfl) _ 0 pc]
  word_fields
  rw [bitsOf_of_lt hv0 (by simpa using hv1)]

/-- The fields of an add/subtract-immediate word the encoder accepts and the fixup resolves: the
decoder's selecting fields, the registers, the shift, and the immediate, which is the normal
form's (`addImm`: a constant folded, or a low-12 or `:tprel_hi12:` operand resolved). -/
theorem addSubImm_word {mn : String} {w : RegWidth} {op s rd rn : Nat} (hop : op < 2)
    (hs : s < 2) (hd : rd < 32) (hn : rn < 32) {e : ConstExpr} {sh : ImmShift} {lo12 : Bool}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : AArch64Asm.Encode.addSubImm mn w op s rd rn ⟨e, sh⟩ lo12 = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    ∃ x, decodeBytes bs = Decode.addSubImm x ∧ field x 31 1 = sf w ∧ field x 30 1 = op ∧
      field x 29 1 = s ∧ field x 5 5 = rn ∧ field x 0 5 = rd ∧
      field x 22 1 = (match sh with | .S0 => 0 | .S12 => 1) ∧
      imm (field x 10 12) = addImm S e := by
  have := sf_lt w
  have hsh : (match sh with | .S0 => 0 | .S12 => 1) < 2 := by cases sh <;> decide
  simp only [AArch64Asm.Encode.addSubImm] at h
  split at h
  -- The low-12 operators, only in `add` (`lo12`) without `lsl #12`.
  case h_1 =>
    cases sh
    case S12 => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases lo12
    case false => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [Bool.true_and, decide_true, ↓reduceIte, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨⟨l, a⟩, hsym, rfl⟩ := h
    obtain ⟨x, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      addSubImm_lo12_word hop hs hd hn (.inl rfl) (fun x hx => addImm_lo12 hsym hx) hr
    exact ⟨x, h1, h2, h3, h4, h5, h6, h7, h8⟩
  case h_2 =>
    cases sh
    case S12 => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases lo12
    case false => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [Bool.true_and, decide_true, ↓reduceIte, pure_eq_ok] at h
    subst h
    obtain ⟨x, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      addSubImm_lo12_word hop hs hd hn (.inr (.inr rfl)) (fun x hx => by
        rw [addImm_tlsdesc hx, Int.add_zero]) hr
    exact ⟨x, h1, h2, h3, h4, h5, h6, h7, h8⟩
  case h_3 =>
    cases sh
    case S12 => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases lo12
    case false => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [Bool.true_and, decide_true, ↓reduceIte, pure_eq_ok] at h
    subst h
    obtain ⟨x, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      addSubImm_lo12_word hop hs hd hn (.inr (.inl rfl)) (fun x hx => addImm_tprelLo12 hx) hr
    exact ⟨x, h1, h2, h3, h4, h5, h6, h7, h8⟩
  -- `:tprel_hi12:`, only in `add` with `lsl #12`.
  case h_4 l a _ =>
    cases sh
    case S0 => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases lo12
    case false => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [Bool.true_and, decide_true, ↓reduceIte, pure_eq_ok] at h
    subst h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    obtain ⟨rfl, h0, h1⟩ := apply_hi12 (by word_lt) (by word_fields) hap
    refine ⟨_, (decodeBytes_le (by word_lt)).trans (decodeNat_addSubImm (by word_fields)), ?_⟩
    have hb := bitsOf_lt (RelocKind.tlsleAddTprelHi12.value (x + a.toInt) pc / 4096) 12
    refine ⟨by word_fields, by word_fields, by word_fields, by word_fields, by word_fields,
      by word_fields, ?_⟩
    rw [addImm_hi12 hx, value_of_not_pcrel rfl _ 0 pc]
    word_fields
    rw [bitsOf_of_lt h0 (by simpa using h1)]
  case h_5 =>
    simp only [↓inRange_bind_ok, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨v, hv, ⟨h0, h1⟩, rfl⟩ := h
    rw [resolveWith_word] at hr; cases hr
    have hv' : v.toNat < 4096 := by omega
    rw [addImm_of_constOf hv]
    cases sh <;>
    · refine ⟨_, (decodeBytes_le (by word_lt)).trans (decodeNat_addSubImm (by word_fields)),
        by word_fields, by word_fields, by word_fields, by word_fields, by word_fields,
        by word_fields, ?_⟩
      word_fields
      rw [Int.toNat_of_nonneg h0]

/-- `add` (immediate). A constant, a low-12 operand (`:lo12:(sym + k)`, `:tprel_lo12_nc:s+k`,
`:tlsdesc_lo12:s`), or `:tprel_hi12:s+k` with `lsl #12`. -/
theorem add_imm {w : RegWidth} {d : RegOrSp w} {s : RegOrSp w} {i : ImmExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .ADD_e d s (.imm i)⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .ADD_e d s (.imm i)⟩) := by
  rw [normalise_of_ok h hr]
  obtain ⟨e, sh⟩ := i
  obtain ⟨x, hx, h31, h30, h29, h5, h0, h22, h10⟩ :=
    addSubImm_word (op := 0) (s := 0) (by decide) (by decide) (spNum_lt d) (spNum_lt s) h hr
  rw [hx]
  simp only [Decode.addSubImm, normaliseCore, normaliseBranch, normaliseMem, normaliseData, normImm,
    h31, h30, h29, h5, h0, h10, byWidth_sf]
  cases sh <;> simp [h22, sp_spNum]

/-- `adds` (immediate). -/
theorem adds_imm {w : RegWidth} {d : RegOrZr w} {s : RegOrSp w} {i : ImmExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .ADDS_e d s (.imm i)⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .ADDS_e d s (.imm i)⟩) := by
  rw [normalise_of_ok h hr]
  obtain ⟨e, sh⟩ := i
  obtain ⟨x, hx, h31, h30, h29, h5, h0, h22, h10⟩ :=
    addSubImm_word (op := 0) (s := 1) (by decide) (by decide) (zrNum_lt d) (spNum_lt s) h hr
  rw [hx]
  simp only [Decode.addSubImm, normaliseCore, normaliseBranch, normaliseMem, normaliseData, normImm,
    h31, h30, h29, h5, h0, h10, byWidth_sf]
  cases sh <;> simp [h22, sp_spNum, zr_zrNum]

/-- `sub` (immediate). -/
theorem sub_imm {w : RegWidth} {d : RegOrSp w} {s : RegOrSp w} {i : ImmExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .SUB_e d s (.imm i)⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .SUB_e d s (.imm i)⟩) := by
  rw [normalise_of_ok h hr]
  obtain ⟨e, sh⟩ := i
  obtain ⟨x, hx, h31, h30, h29, h5, h0, h22, h10⟩ :=
    addSubImm_word (op := 1) (s := 0) (by decide) (by decide) (spNum_lt d) (spNum_lt s) h hr
  rw [hx]
  simp only [Decode.addSubImm, normaliseCore, normaliseBranch, normaliseMem, normaliseData, normImm,
    h31, h30, h29, h5, h0, h10, byWidth_sf]
  cases sh <;> simp [h22, sp_spNum]

/-- `subs` (immediate). -/
theorem subs_imm {w : RegWidth} {d : RegOrZr w} {s : RegOrSp w} {i : ImmExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .SUBS_e d s (.imm i)⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .SUBS_e d s (.imm i)⟩) := by
  rw [normalise_of_ok h hr]
  obtain ⟨e, sh⟩ := i
  obtain ⟨x, hx, h31, h30, h29, h5, h0, h22, h10⟩ :=
    addSubImm_word (op := 1) (s := 1) (by decide) (by decide) (zrNum_lt d) (spNum_lt s) h hr
  rw [hx]
  simp only [Decode.addSubImm, normaliseCore, normaliseBranch, normaliseMem, normaliseData, normImm,
    h31, h30, h29, h5, h0, h10, byWidth_sf]
  cases sh <;> simp [h22, sp_spNum, zr_zrNum]

/-! ## PC-relative addressing -/

/-- `adr`: a literal displacement (split by the encoder into `x / 4` and `x % 4`), and a symbol
(`ADR_PREL_LO21`). -/
theorem adr {d : RegOrZr .W64} {t : ConstExpr} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨.W64, .ADR d t⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .ADR d t⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.adr (zrNum d) t = .ok f := h
  have hd := zrNum_lt d
  simp only [AArch64Asm.Encode.adr, bind_eq_ok] at h
  obtain ⟨r, hrt, h⟩ := h
  rcases r with v | ⟨l, a⟩
  · simp only [↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    rw [resolveWith_word] at hr; cases hr
    rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
    simp only [pcRel, normaliseCore, normaliseBranch, target_of_lit hrt]
    word_fields
    rw [adr_lit h1 h2, zr_zrNum]
  · simp only [pure_eq_ok] at h
    subst h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    obtain ⟨rfl, h1, h2⟩ := apply_adr (by word_lt) (by word_fields) (by word_fields) hap
    rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
    simp only [pcRel, normaliseCore, normaliseBranch, target_of_sym hrt hx]
    word_fields
    rw [adr_hilo h1 h2, zr_zrNum]

/-- `adrp` with a fixup of a page kind `k` against `l + a`, whose target normalises to the
fixup's value (`hT`): the word holds the page displacement. -/
theorem adrp_page {d : RegOrZr .W64} {t : ConstExpr} {k : RelocKind} {l : Kraken.Label} {a : Int}
    {S : SymMap} {pc : Int} {bs : List UInt8}
    (hk : k = .adrPrelPgHi21 ∨ k = .adrGotPage ∨ k = .tlsieAdrGottprelPage21 ∨
      k = .tlsdescAdrPage21)
    (hT : ∀ x, S k l = some x → adrpTarget S pc t = imm (k.value (x + a) pc))
    (hr : (wordFix (0x90000000 ||| zrNum d) k l a).resolveWith S pc = .ok bs) :
    decodeBytes bs = some ⟨.W64, .ADRP d (adrpTarget S pc t)⟩ := by
  have hd := zrNum_lt d
  obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
  obtain ⟨rfl, hm, h1, h2⟩ :=
    apply_page hk (by word_lt) (by word_fields) (by word_fields) hap
  rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
  simp only [pcRel, hT x hx]
  word_fields
  rw [page_hilo hm h1 h2, zr_zrNum]

/-- `adrp`: a literal page displacement, `sym + k` and `:pg_hi21:(sym + k)`
(`ADR_PREL_PG_HI21`), and a GOT entry's page (`:got:s`, `:gottprel:s`, `:tlsdesc:s`:
`ADR_GOT_PAGE`, `TLSIE_ADR_GOTTPREL_PAGE21`, `TLSDESC_ADR_PAGE21`). -/
theorem adrp {d : RegOrZr .W64} {t : ConstExpr} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨.W64, .ADRP d t⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .ADRP d t⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.adrp (zrNum d) t = .ok f := h
  simp only [normaliseCore, normaliseBranch]
  by_cases hg : ∃ g s, t = .got_entry g s
  · -- A GOT entry's page.
    obtain ⟨g, s, rfl⟩ := hg
    simp only [AArch64Asm.Encode.adrp, pure_eq_ok] at h
    subst h
    refine adrp_page (gotPage_page g) (fun x hx => ?_) hr
    rw [adrpTarget_got hx, Int.add_zero]
  have hg : ∀ g s, t ≠ .got_entry g s := fun g s hs => hg ⟨g, s, hs⟩
  by_cases hp : ∃ e, t = .pg_hi21 e
  · -- `:pg_hi21:(sym + k)`: a literal under `:pg_hi21:` is refused.
    obtain ⟨e, rfl⟩ := hp
    by_cases hi : ∃ k, e = .int64 k
    · obtain ⟨k, rfl⟩ := hi
      simp [AArch64Asm.Encode.adrp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    have hi : ∀ k, e ≠ .int64 k := fun k hk => hi ⟨k, hk⟩
    simp only [AArch64Asm.Encode.adrp] at h
    split at h
    · simp_all
    simp only [bind_eq_ok] at h
    obtain ⟨r, hrt, h⟩ := h
    rcases r with v | ⟨l, a⟩
    · exact absurd (relTarget_lit hrt) (hi _)
    · simp only [pure_eq_ok] at h
      subst h
      exact adrp_page (.inl rfl) (fun x hx => adrpTarget_pg_of_sym hrt hx) hr
  · have hp : ∀ e, t ≠ .pg_hi21 e := fun e he => hp ⟨e, he⟩
    have hd := zrNum_lt d
    simp only [AArch64Asm.Encode.adrp] at h
    split at h
    · simp_all
    simp only [bind_eq_ok] at h
    obtain ⟨r, hrt, h⟩ := h
    rcases r with v | ⟨l, a⟩
    · -- A literal page displacement.
      simp only [↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h
      obtain ⟨hm, ⟨h1, h2⟩, rfl⟩ := h
      rw [resolveWith_word] at hr; cases hr
      rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
      simp only [pcRel, adrpTarget_of_lit hrt]
      word_fields
      rw [page_lit hm h1 h2, zr_zrNum]
    · simp only [pure_eq_ok] at h
      subst h
      exact adrp_page (.inl rfl) (fun x hx => adrpTarget_of_sym hrt hx) hr

/-! ## The class -/

/-- The instructions of the data-processing (immediate) classes, one constructor per covered
`Operation` constructor (`ADD_e` and the like only with an immediate). -/
inductive Covers : Instr → Prop
  | ADD_e {w : RegWidth} (d : RegOrSp w) (s : RegOrSp w) (i : ImmExpr) :
      Covers ⟨w, .ADD_e d s (.imm i)⟩
  | ADDS_e {w : RegWidth} (d : RegOrZr w) (s : RegOrSp w) (i : ImmExpr) :
      Covers ⟨w, .ADDS_e d s (.imm i)⟩
  | SUB_e {w : RegWidth} (d : RegOrSp w) (s : RegOrSp w) (i : ImmExpr) :
      Covers ⟨w, .SUB_e d s (.imm i)⟩
  | SUBS_e {w : RegWidth} (d : RegOrZr w) (s : RegOrSp w) (i : ImmExpr) :
      Covers ⟨w, .SUBS_e d s (.imm i)⟩
  | AND_i {w : RegWidth} (d : RegOrSp w) (s : RegOrZr w) (e : ConstExpr) : Covers ⟨w, .AND_i d s e⟩
  | ANDS_i {w : RegWidth} (d : RegOrZr w) (s : RegOrZr w) (e : ConstExpr) :
      Covers ⟨w, .ANDS_i d s e⟩
  | ORR_i {w : RegWidth} (d : RegOrSp w) (s : RegOrZr w) (e : ConstExpr) : Covers ⟨w, .ORR_i d s e⟩
  | EOR_i {w : RegWidth} (d : RegOrSp w) (s : RegOrZr w) (e : ConstExpr) : Covers ⟨w, .EOR_i d s e⟩
  | MOVZ {w : RegWidth} (d : RegOrZr w) (e : ConstExpr) (sh : MovShift w) : Covers ⟨w, .MOVZ d e sh⟩
  | MOVK {w : RegWidth} (d : RegOrZr w) (e : ConstExpr) (sh : MovShift w) : Covers ⟨w, .MOVK d e sh⟩
  | MOVN {w : RegWidth} (d : RegOrZr w) (e : ConstExpr) (sh : MovShift w) : Covers ⟨w, .MOVN d e sh⟩
  | BFM {w : RegWidth} (d s : RegOrZr w) (r m : Nat) : Covers ⟨w, .BFM d s r m⟩
  | SBFM {w : RegWidth} (d s : RegOrZr w) (r m : Nat) : Covers ⟨w, .SBFM d s r m⟩
  | UBFM {w : RegWidth} (d s : RegOrZr w) (r m : Nat) : Covers ⟨w, .UBFM d s r m⟩
  | EXTR {w : RegWidth} (d s1 s2 : RegOrZr w) (lsb : Nat) : Covers ⟨w, .EXTR d s1 s2 lsb⟩
  | ADR (d : RegOrZr .W64) (t : ConstExpr) : Covers ⟨.W64, .ADR d t⟩
  | ADRP (d : RegOrZr .W64) (t : ConstExpr) : Covers ⟨.W64, .ADRP d t⟩

/-- The encoder inverse for the data-processing (immediate) class (step 19.18). It covers
exactly the `Operation` constructors `ADD_e`, `ADDS_e`, `SUB_e` and `SUBS_e` with an immediate
operand (`ExtOrImmReg.imm`; the extended-register forms are data-processing register),
`AND_i`, `ANDS_i`, `ORR_i`, `EOR_i`, `MOVZ`, `MOVK`, `MOVN`, `BFM`, `SBFM`, `UBFM`, `EXTR`,
`ADR` and `ADRP`, at every width and every value of their arguments (`Covers`). -/
theorem inverse {i : Instr} {f : Fragment RelocKind} {S : SymMap}
    {pc : Int} {bs : List UInt8} (hc : Covers i) (h : encode i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc i) := by
  cases hc with
  | ADD_e => exact add_imm h hr
  | ADDS_e => exact adds_imm h hr
  | SUB_e => exact sub_imm h hr
  | SUBS_e => exact subs_imm h hr
  | AND_i => exact and_i h hr
  | ANDS_i => exact ands_i h hr
  | ORR_i => exact orr_i h hr
  | EOR_i => exact eor_i h hr
  | MOVZ => exact movz h hr
  | MOVK => exact movk h hr
  | MOVN => exact movn h hr
  | BFM => exact bfm h hr
  | SBFM => exact sbfm h hr
  | UBFM => exact ubfm h hr
  | EXTR => exact extr h hr
  | ADR => exact adr h hr
  | ADRP => exact adrp h hr

/-! ## Instances

`inverse` on words GNU `as` gives (`tests/A64DecodeTests.lean`'s spot checks), so that a
statement whose hypotheses cannot hold shows. -/

example : decodeBytes (Elf.le 4 0x913ffc20) =
    some (normalise (fun _ _ => none) 0
      ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.int64 4095, .S0⟩)⟩) :=
  inverse (.ADD_e _ _ _) (f := word 0x913ffc20) rfl rfl

example : decodeBytes (Elf.le 4 0x927ff820) =
    some (normalise (fun _ _ => none) 0 ⟨.W64, .AND_i .X0 .X1 (.int64 (-2))⟩) :=
  inverse (.AND_i _ _ _) (f := word 0x927ff820) rfl rfl

example : decodeBytes (Elf.le 4 0xf0ffffe3) =
    some (normalise (fun _ _ => none) 0 ⟨.W64, .ADRP .X3 (.int64 (-4096))⟩) :=
  inverse (.ADRP _ _) (f := word 0xf0ffffe3) rfl rfl

end AArch64Asm.Decode.Inverse.DataImm
