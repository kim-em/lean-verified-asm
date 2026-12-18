/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Resolve

/-!
# The encoder inverse: branches and system instructions

The inverse for the branch, system and exception classes (milestone 19, step 19.21): for each
`encodeOp` arm below,

  `encode i = .ok f → f.resolveWith (withGot L G) pc = .ok bs →
     decodeBytes bs = some (normalise L G pc i)`.

`inverse` covers them all, under `Covers i` (one constructor per `Operation` constructor of the
class), so that the dispatch over `encodeOp` (step 19.22) can call it on each arm.

* **The PC-relative branches** (`b`, `bl`, `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`) share
  `branchRel`, read once by `branchRel_ok`: the resolved word is `base ||| (q <<< lo)`, the
  field `q` at bit `lo` (0 for `b` and `bl`, 5 for the others), and the normalised target is `q`
  sign-extended, times 4, whether the target was a literal (the encoder's `require`s) or a
  symbol (`apply_branch`). Each arm then only dispatches the word and reads its fields.
  `tbz`/`tbnz` also take the encoder's `inRange` on the bit; a bit below 32 decodes to the
  32-bit form on the same register (`zr_zrNum_low`), which is `normalise`'s.
* **The register branches** (`br`, `blr`, `ret`), `mrs` and `brk` go through
  `decodeNat_system` and `system_br`, …; `udf` through `decodeNat_udf`.
* **The fixed words** (`retaa`, `retab`, `nop`, `bti`, `paciasp`, …) decode by `decide`
  (`inverse_word`, one lemma per constructor: `inverse_reta`, `inverse_nop`, …).
* **`blr` marked `.tlsdesccall`** is refused by the encoder: its statement holds vacuously.
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse.Branch

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment withGot)

/-! ## Helpers -/

/-- A register read back at another width keeps its register (`tbz`'s normal form changes the
width). -/
theorem zr_zrNum_low (r : XRegOrXzr) (w w' : RegWidth) :
    zr w' (zrNum (RegOrZr.low r w)) = .low r w' := by
  cases r
  · simp [zr, zrNum, xregNum_lt, xreg_xregNum]
  · simp [zr, zrNum]

/-- A successful `branchRel` of one of the four branch kinds (none via the GOT), resolved: the
word is `base` with the field `q`, and the normalised target is `q` sign-extended, times 4. A
literal displacement is the encoder's own check; a symbol's is `apply_branch`. -/
theorem branchRel_ok {mn : String} {base : Nat} {k : RelocKind} {lo n : Nat} {t : ConstExpr}
    {f : Fragment RelocKind} {L G : Kraken.Label → Option Int} {pc : Int} {bs : List UInt8}
    (hk : k = .call26 ∧ lo = 0 ∧ n = 26 ∨ k = .jump26 ∧ lo = 0 ∧ n = 26 ∨
      k = .condbr19 ∧ lo = 5 ∧ n = 19 ∨ k = .tstbr14 ∧ lo = 5 ∧ n = 14)
    (hb : base < 2 ^ 32) (hf : field base lo n = 0)
    (h : branchRel mn base k lo n t = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    ∃ q, q < 2 ^ n ∧ bs = Elf.le 4 (base ||| q <<< lo) ∧
      target L pc k t = imm (sext q n * 4) := by
  have hv : k.viaGot = false := by
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hn : 0 < n := by
    rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  simp only [branchRel, bind_eq_ok] at h
  obtain ⟨r, hrt, h⟩ := h
  rcases r with d | ⟨l, a⟩
  · simp only [↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h
    obtain ⟨h4, hd, rfl⟩ := h
    rw [resolveWith_word] at hr; cases hr
    refine ⟨_, bitsOf_lt _ _, rfl, ?_⟩
    rw [target_of_lit hrt]
    have h1 : -2 ^ (n - 1) ≤ d / 2 ^ 2 ∧ d / 2 ^ 2 < 2 ^ (n - 1) := by
      rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
        simp only [Nat.reduceAdd, Nat.reduceSub, Int.reducePow] at hd ⊢ <;> omega
    rw [show sext (bitsOf (d / 4) n) n * 4 = d from
      sext_bitsOf_mul (s := 2) hn h4 h1.1 h1.2]
  · simp only [pure_eq_ok] at h
    subst h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    simp only [withGot_eq, hv, Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨rfl, h4, h1, h2⟩ := apply_branch hk hb hf hap
    refine ⟨_, bitsOf_lt _ _, rfl, ?_⟩
    rw [target_of_sym hrt hx]
    rw [show sext (bitsOf (k.value (x + a) pc / 4) n) n * 4 = k.value (x + a) pc from
      sext_bitsOf_mul (s := 2) hn h4 h1 h2]

section arms

variable {f : Fragment RelocKind} {L G : Kraken.Label → Option Int} {pc : Int}
  {bs : List UInt8}

/-! ## Branches (immediate) -/

/-- `b` (`JUMP26`). -/
theorem inverse_b {t : ConstExpr} (h : encode ⟨.W64, .B t⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .B t⟩) := by
  rw [normalise_of_ok h hr]
  replace h : branchRel "b" 0x14000000 .jump26 0 26 t = .ok f := h
  obtain ⟨q, hq, rfl, ht⟩ :=
    branchRel_ok (.inr (.inl ⟨rfl, rfl, rfl⟩)) (by decide) (by decide) h hr
  rw [decodeBytes_le (by word_lt), decodeNat_branchImm (by word_fields)]
  simp only [AArch64Asm.Decode.branchImm, normaliseCore, normaliseBranch, ht]
  word_fields

/-- `bl` (`CALL26`). -/
theorem inverse_bl {t : ConstExpr} (h : encode ⟨.W64, .BL t⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .BL t⟩) := by
  rw [normalise_of_ok h hr]
  replace h : branchRel "bl" 0x94000000 .call26 0 26 t = .ok f := h
  obtain ⟨q, hq, rfl, ht⟩ := branchRel_ok (.inl ⟨rfl, rfl, rfl⟩) (by decide) (by decide) h hr
  rw [decodeBytes_le (by word_lt), decodeNat_branchImm (by word_fields)]
  simp only [AArch64Asm.Decode.branchImm, normaliseCore, normaliseBranch, ht]
  word_fields

/-- `b.cond` (`CONDBR19`). -/
theorem inverse_bCond {c : CondCode} {t : ConstExpr} (h : encode ⟨.W64, .B_cond c t⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .B_cond c t⟩) := by
  rw [normalise_of_ok h hr]
  replace h : branchRel "b.cond" (0x54000000 ||| condNum c) .condbr19 5 19 t = .ok f := h
  have := condNum_lt c
  obtain ⟨q, hq, rfl, ht⟩ :=
    branchRel_ok (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) (by word_lt) (by word_fields) h hr
  rw [decodeBytes_le (by word_lt), decodeNat_condBranch (by word_fields) (by word_fields)]
  simp only [AArch64Asm.Decode.condBranch, normaliseCore, normaliseBranch, ht]
  word_fields
  rw [cond_condNum]

/-- `cbz` and `cbnz` (`CONDBR19`), at either width. `hop` selects the constructor; the word's
`op` bit (bit 24) is 0 for `cbz` and 1 for `cbnz`. -/
theorem inverse_cb {w : RegWidth} {r : RegOrZr w} {t : ConstExpr} {op : Operation w}
    (hop : op = .CBZ r t ∨ op = .CBNZ r t) (h : encode ⟨w, op⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, op⟩) := by
  rw [normalise_of_ok h hr]
  have := sf_lt w; have := zrNum_lt r
  rcases hop with rfl | rfl
  · replace h : branchRel "cbz" (sf w <<< 31 ||| 0x34000000 ||| zrNum r) .condbr19 5 19 t =
      .ok f := h
    obtain ⟨q, hq, rfl, ht⟩ :=
      branchRel_ok (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) (by word_lt) (by word_fields) h hr
    rw [decodeBytes_le (by word_lt), decodeNat_compareBranch (by word_fields)]
    simp only [AArch64Asm.Decode.compareBranch, normaliseCore, normaliseBranch, ht]
    word_fields
    rw [byWidth_sf, zr_zrNum]
  · replace h : branchRel "cbnz" (sf w <<< 31 ||| 0x35000000 ||| zrNum r) .condbr19 5 19 t =
      .ok f := h
    obtain ⟨q, hq, rfl, ht⟩ :=
      branchRel_ok (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) (by word_lt) (by word_fields) h hr
    rw [decodeBytes_le (by word_lt), decodeNat_compareBranch (by word_fields)]
    simp only [AArch64Asm.Decode.compareBranch, normaliseCore, normaliseBranch, ht]
    word_fields
    rw [byWidth_sf, zr_zrNum]

/-- `tbz` and `tbnz` (`TSTBR14`), at either width: a bit below 32 decodes to the 32-bit form
(`normalise`'s W normal form), on the same register. -/
theorem inverse_tb {w : RegWidth} {r : RegOrZr w} {bit : Nat} {t : ConstExpr} {op : Operation w}
    (hop : op = .TBZ r bit t ∨ op = .TBNZ r bit t) (h : encode ⟨w, op⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, op⟩) := by
  rw [normalise_of_ok h hr]
  obtain ⟨mn, o, ho, h⟩ : ∃ mn o, (o = 0 ∧ op = .TBZ r bit t ∨ o = 1 ∧ op = .TBNZ r bit t) ∧
      AArch64Asm.Encode.testBranch mn w o (zrNum r) bit t = .ok f := by
    rcases hop with rfl | rfl
    · exact ⟨_, 0, .inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨_, 1, .inr ⟨rfl, rfl⟩, h⟩
  have hol : o < 2 := by omega
  have := zrNum_lt r
  simp only [AArch64Asm.Encode.testBranch, ↓inRange_bind_ok] at h
  obtain ⟨⟨-, hbit⟩, h⟩ := h
  have hb63 : bit ≤ 63 := by split at hbit <;> omega
  obtain ⟨q, hq, rfl, ht⟩ :=
    branchRel_ok (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) (by word_lt) (by word_fields) h hr
  rw [decodeBytes_le (by word_lt), decodeNat_testBranch (by word_fields)]
  simp only [AArch64Asm.Decode.testBranch]
  word_fields
  rw [Nat.div_add_mod']
  obtain ⟨r', rfl⟩ : ∃ r', r = .low r' w := by cases r; exact ⟨_, rfl⟩
  by_cases hlt : bit < 32
  · rw [Nat.div_eq_of_lt hlt]
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp [normaliseCore, normaliseBranch, ht, zr_zrNum_low, hlt, byWidth, width]
  · rw [show bit / 32 = 1 by omega]
    cases w
    · simp at hbit; omega
    · rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [normaliseCore, normaliseBranch, ht, zr_zrNum_low, hlt, byWidth, width]

/-! ## Branches (register) -/

/-- `br`. -/
theorem inverse_br {r : RegOrZr .W64} (h : encode ⟨.W64, .BR r⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .BR r⟩) := by
  rw [normalise_of_ok h hr]
  replace h : Except.ok (word (0xD61F0000 ||| zrNum r <<< 5)) = .ok f := h
  cases h
  rw [resolveWith_word] at hr; cases hr
  have := zrNum_lt r
  rw [decodeBytes_le (by word_lt), decodeNat_system (by word_fields),
    system_br (by word_fields) (by word_fields)]
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields
  rw [zr_zrNum]

/-- `blr`. -/
theorem inverse_blr {r : RegOrZr .W64} (h : encode ⟨.W64, .BLR r⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .BLR r⟩) := by
  rw [normalise_of_ok h hr]
  replace h : Except.ok (word (0xD63F0000 ||| zrNum r <<< 5)) = .ok f := h
  cases h
  rw [resolveWith_word] at hr; cases hr
  have := zrNum_lt r
  rw [decodeBytes_le (by word_lt), decodeNat_system (by word_fields),
    system_blr (by word_fields) (by word_fields)]
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields
  rw [zr_zrNum]

/-- `ret` (any register). -/
theorem inverse_ret {r : RegOrZr .W64} (h : encode ⟨.W64, .RET r⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .RET r⟩) := by
  rw [normalise_of_ok h hr]
  replace h : Except.ok (word (0xD65F0000 ||| zrNum r <<< 5)) = .ok f := h
  cases h
  rw [resolveWith_word] at hr; cases hr
  have := zrNum_lt r
  rw [decodeBytes_le (by word_lt), decodeNat_system (by word_fields),
    system_ret (by word_fields) (by word_fields)]
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields
  rw [zr_zrNum]

/-- `blr` marked `.tlsdesccall`: the encoder refuses it (TLS descriptors, milestone 20), so the
statement holds vacuously. -/
theorem inverse_blrTlsdesc {s : Kraken.Label} {r : RegOrZr .W64}
    (h : encode ⟨.W64, .BLR_tlsdesc s r⟩ = .ok f) (_hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .BLR_tlsdesc s r⟩) := by
  replace h : Except.error (.unsupported "blr marked .tlsdesccall (TLS descriptors)") =
    (Except.ok f : Except EncodeError (Fragment RelocKind)) := h
  cases h

/-! ## Fixed words -/

/-- An instruction the encoder gives as the fixed word `x`, which decodes to its normal form. -/
theorem inverse_word {i : Instr} {x : Nat} (he : encode i = .ok (word x)) (hx : x < 2 ^ 32)
    (hd : decodeNat x = some (normaliseCore L G pc i)) (h : encode i = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc i) := by
  rw [normalise_of_ok h hr]
  rw [he] at h; cases h
  rw [resolveWith_word] at hr; cases hr
  rw [decodeBytes_le hx, hd]

/-- `retaa` and `retab`. -/
theorem inverse_reta {k : PACKey} (h : encode ⟨.W64, .RETA k⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .RETA k⟩) := by
  cases k <;>
    exact inverse_word rfl (by decide) (by
      simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]; decide) h hr

/-- `nop`, at either width (the normal form is 64-bit). -/
theorem inverse_nop {w : RegWidth} (h : encode ⟨w, .NOP⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .NOP⟩) := by
  cases w <;>
    exact inverse_word rfl (by decide) (by simp only [normaliseCore, normaliseBranch]; decide) h hr

/-- `bti c`, `bti j` and `bti jc`. -/
theorem inverse_bti {b : BTITargets} (h : encode ⟨.W64, .BTI b⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .BTI b⟩) := by
  cases b <;>
    exact inverse_word rfl (by decide) (by
      simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]; decide) h hr

/-- `paciasp` and `pacibsp`. -/
theorem inverse_pacisp {k : PACKey} (h : encode ⟨.W64, .PACISP k⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .PACISP k⟩) := by
  cases k <;>
    exact inverse_word rfl (by decide) (by
      simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]; decide) h hr

/-- `autiasp` and `autibsp`. -/
theorem inverse_autisp {k : PACKey} (h : encode ⟨.W64, .AUTISP k⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .AUTISP k⟩) := by
  cases k <;>
    exact inverse_word rfl (by decide) (by
      simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]; decide) h hr

/-! ## System register move and exceptions -/

/-- `mrs xN, tpidr_el0`. -/
theorem inverse_mrs {d : RegOrZr .W64} (h : encode ⟨.W64, .MRS d .TPIDR_EL0⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .MRS d .TPIDR_EL0⟩) := by
  rw [normalise_of_ok h hr]
  replace h : Except.ok (word (0xD53BD040 ||| zrNum d)) = .ok f := h
  cases h
  rw [resolveWith_word] at hr; cases hr
  have := zrNum_lt d
  rw [decodeBytes_le (by word_lt), decodeNat_system (by word_fields), system_mrs (by word_fields)]
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields
  rw [zr_zrNum]

/-- `brk #imm16` (the encoder's `inRange`). -/
theorem inverse_brk {i : Nat} (h : encode ⟨.W64, .BRK i⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .BRK i⟩) := by
  rw [normalise_of_ok h hr]
  replace h : (do return word (0xD4200000 ||| (← imm16 "brk" i) <<< 5)) = Except.ok f := h
  simp only [imm16, ↓inRange_bind_ok, bind_eq_ok, pure_eq_ok] at h
  obtain ⟨_, ⟨hi, rfl⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  rw [decodeBytes_le (by word_lt), decodeNat_system (by word_fields),
    system_brk (by word_fields) (by word_fields)]
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields

/-- `udf #imm16`: a word that is a bare operand. -/
theorem inverse_udf {i : Nat} (h : encode ⟨.W64, .UDF i⟩ = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .UDF i⟩) := by
  rw [normalise_of_ok h hr]
  replace h : (do return word (← imm16 "udf" i)) = Except.ok f := h
  simp only [imm16, ↓inRange_bind_ok, bind_eq_ok, pure_eq_ok] at h
  obtain ⟨_, ⟨hi, rfl⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  rw [decodeBytes_le (by word_lt), decodeNat_udf (by omega)]
  simp only [AArch64Asm.Decode.udf, normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields

end arms

/-! ## The class -/

/-- The instructions of the branch and system class: those of `encodeOp`'s arms for `b`, `bl`,
`b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`, `br`, `blr`, `blr` marked `.tlsdesccall` (refused),
`ret`, `retaa`/`retab`, `nop`, `bti`, `paciasp`/`pacibsp`, `autiasp`/`autibsp`, `mrs` and
`brk`, and `udf`. -/
inductive Covers : Instr → Prop
  | B (t : ConstExpr) : Covers ⟨.W64, .B t⟩
  | BL (t : ConstExpr) : Covers ⟨.W64, .BL t⟩
  | B_cond (c : CondCode) (t : ConstExpr) : Covers ⟨.W64, .B_cond c t⟩
  | CBZ {w : RegWidth} (r : RegOrZr w) (t : ConstExpr) : Covers ⟨w, .CBZ r t⟩
  | CBNZ {w : RegWidth} (r : RegOrZr w) (t : ConstExpr) : Covers ⟨w, .CBNZ r t⟩
  | TBZ {w : RegWidth} (r : RegOrZr w) (bit : Nat) (t : ConstExpr) : Covers ⟨w, .TBZ r bit t⟩
  | TBNZ {w : RegWidth} (r : RegOrZr w) (bit : Nat) (t : ConstExpr) : Covers ⟨w, .TBNZ r bit t⟩
  | BR (r : RegOrZr .W64) : Covers ⟨.W64, .BR r⟩
  | BLR (r : RegOrZr .W64) : Covers ⟨.W64, .BLR r⟩
  | BLR_tlsdesc (s : Kraken.Label) (r : RegOrZr .W64) : Covers ⟨.W64, .BLR_tlsdesc s r⟩
  | RET (r : RegOrZr .W64) : Covers ⟨.W64, .RET r⟩
  | RETA (k : PACKey) : Covers ⟨.W64, .RETA k⟩
  | NOP (w : RegWidth) : Covers ⟨w, .NOP⟩
  | BTI (b : BTITargets) : Covers ⟨.W64, .BTI b⟩
  | PACISP (k : PACKey) : Covers ⟨.W64, .PACISP k⟩
  | AUTISP (k : PACKey) : Covers ⟨.W64, .AUTISP k⟩
  | MRS (d : RegOrZr .W64) (s : SysReg) : Covers ⟨.W64, .MRS d s⟩
  | BRK (i : Nat) : Covers ⟨.W64, .BRK i⟩
  | UDF (i : Nat) : Covers ⟨.W64, .UDF i⟩

/-- The encoder inverse for the branch and system class (step 19.21). It covers exactly the
`Operation` constructors `B`, `BL`, `B_cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BR`, `BLR`,
`BLR_tlsdesc` (vacuously: the encoder refuses it), `RET`, `RETA`, `NOP`, `BTI`, `PACISP`,
`AUTISP`, `MRS`, `BRK` and `UDF`, at every width and every value of their arguments (`Covers`);
`ADR`, `ADRP` (data-processing immediate) and `PRFM` (loads and stores) are not here. -/
theorem inverse {i : Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8} (hc : Covers i) (h : encode i = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc i) := by
  cases hc with
  | B => exact inverse_b h hr
  | BL => exact inverse_bl h hr
  | B_cond => exact inverse_bCond h hr
  | CBZ => exact inverse_cb (.inl rfl) h hr
  | CBNZ => exact inverse_cb (.inr rfl) h hr
  | TBZ => exact inverse_tb (.inl rfl) h hr
  | TBNZ => exact inverse_tb (.inr rfl) h hr
  | BR => exact inverse_br h hr
  | BLR => exact inverse_blr h hr
  | BLR_tlsdesc => exact inverse_blrTlsdesc h hr
  | RET => exact inverse_ret h hr
  | RETA => exact inverse_reta h hr
  | NOP => exact inverse_nop h hr
  | BTI => exact inverse_bti h hr
  | PACISP => exact inverse_pacisp h hr
  | AUTISP => exact inverse_autisp h hr
  | MRS d s => cases s; exact inverse_mrs h hr
  | BRK => exact inverse_brk h hr
  | UDF => exact inverse_udf h hr

/-! ## Instances

`inverse` on known words, so that a vacuous statement (hypotheses nothing satisfies) shows:
`b .+8`, `tbz x0, #3, .+8` (decoded to its 32-bit normal form) and `ret`. -/

section instances

variable (N : Kraken.Label → Option Int)

example : decodeBytes (Elf.le 4 0x14000002) =
    some (normalise N N 0 ⟨.W64, .B (.int64 8)⟩) :=
  inverse (.B _) rfl rfl

example : decodeBytes (Elf.le 4 0x36180040) =
    some (normalise N N 0 ⟨.W64, .TBZ (.low (.reg .X0) .W64) 3 (.int64 8)⟩) :=
  inverse (.TBZ _ _ _) rfl rfl

example : decodeBytes (Elf.le 4 0xD65F03C0) =
    some (normalise N N 0 ⟨.W64, .RET (.low (.reg .X30) .W64)⟩) :=
  inverse (.RET _) rfl rfl

end instances

end AArch64Asm.Decode.Inverse.Branch
