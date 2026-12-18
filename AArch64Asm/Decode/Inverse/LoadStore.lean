/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Resolve

/-!
# The encoder inverse: loads and stores

The inverse for the load and store classes (milestone 19, step 19.20): for each `encodeOp` arm
of a load, a store or `prfm`,

  `encode i = .ok f → f.resolveWith (withGot L G) pc = .ok bs →
     decodeBytes bs = some (normalise L G pc i)`.

`inverse` covers them all, under `Covers i` (one constructor per `Operation` constructor of the
class), so that the dispatch over `encodeOp` (step 19.22) can call it on each arm.

The arms share three encoders, and each is proved once, for any descriptor:
* **`single`** (`single_inverse`), by the address's form, against the decoder's `singleOp`
  (hypothesis `hop`, which each arm proves by unfolding `singleOp` at its `size` and `opc`):
  - *unsigned offset* (`single_unsigned`, `decodeNat_singleUnsigned`): a literal multiple of
    the access size (`toNat_div_mul`), `:lo12:sym + k` at all four access sizes
    (`apply_ldstLo12`, `ldstLo12_pcrel`), or `:got_lo12:s`, which the encoder takes only in a
    64-bit `ldr` (`size` 3 and `opc` 1; not in `str` or `prfm`, though their `size` is 3 too;
    `apply_ld64GotLo12`);
  - *pre- and post-index* (`single_index`, `decodeNat_singleOther`): the 9-bit signed offset,
    and the writeback check: the encoder's `checkWriteback` passing gives the decoder's
    `writebackOk` (`writebackOk_of_check`), and `prfm`, which the decoder refuses with
    writeback, is encoded with `writeback := false`;
  - *register offset* (`single_reg`): the index register's width from its extend, and the `S`
    bit (`sBitOf`, the encoder's choice, 1 for a byte access's shift 0, which
    `memExtendAmount` reads back by `memExtendAmount_sBitOf`; `sBitOf_bind` puts the
    encoder's term in that form).
* **`unscaled`** (`unscaled_inverse`), against `unscaledOp`.
* **`pair`** (`pair_inverse`), against the decoder's `pairOp`: the offset scaled by the
  memory element size (4 bytes for `ldpsw`, which loads 32-bit elements into X registers),
  a pair load into one register twice refused by both sides, and writeback as for `single`.

The literal loads (`ldr`, `ldrsw` of a `.lit`) are refused by the encoder: their statements
hold vacuously.
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse.LoadStore

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment withGot)

/-! ## Helpers

General lemmas, candidates for `Bits.lean` (step 19.22 consolidates). -/

/-- `xregNum` is injective (`xreg` inverts it). -/
theorem xregNum_inj {r r' : XReg} (h : xregNum r = xregNum r') : r = r' := by
  rw [← xreg_xregNum r, h, xreg_xregNum]

/-- The transferred register the encoder's writeback check sees (`some r`, or `none` for the zero
register) and the `Rt` field it writes. -/
def RegRel : Option XReg → Nat → Prop
  | some r, n => xregNum r = n
  | none, n => n = 31

/-- A general register's `RegRel`: the encoder's `zrReg?` and `zrNum` agree. -/
theorem regRel_zr {w} (r : RegOrZr w) : RegRel (zrReg? r) (zrNum r) := by
  rcases r with ⟨_ | _, _⟩ <;> rfl

/-- `RegRel`, register by register. -/
def RegsRel : List (Option XReg) → List Nat → Prop
  | [], [] => True
  | r :: rs, n :: ns => RegRel r n ∧ RegsRel rs ns
  | _, _ => False

/-- The decoder's writeback check holds for a word whose encoder's `checkWriteback` passed:
the base is `sp`, or none of the transferred registers. -/
theorem writebackOk_of_check {mn : String} {b : RegOrSp .W64} {regs : List (Option XReg)}
    {rts : List Nat} {u : Unit} (hrel : RegsRel regs rts)
    (h : checkWriteback mn (spReg? b) regs = .ok u) : writebackOk (spNum b) rts = true := by
  rcases b with ⟨x | _, _⟩
  · simp only [checkWriteback, spReg?, require_eq_ok, Bool.not_eq_true'] at h
    simp only [writebackOk, spNum, Bool.or_eq_true, Bool.not_eq_true']
    have hx := xregNum_lt x
    refine .inr ?_
    induction regs generalizing rts with
    | nil => cases rts <;> simp_all [RegsRel]
    | cons r rs ih =>
      rcases rts with _ | ⟨n, ns⟩
      · exact hrel.elim
      obtain ⟨hr, hrs⟩ := hrel
      simp only [List.contains_cons, Bool.or_eq_false_iff] at h ⊢
      refine ⟨?_, ih hrs h.2⟩
      rcases r with _ | r <;> simp only [RegRel] at hr <;> subst hr
      · simp only [beq_eq_false_iff_ne]; omega
      · simp only [beq_eq_false_iff_ne]
        intro he
        cases xregNum_inj he
        exact absurd h.1 (by cases x <;> decide)
  · rfl

/-- The `S` bit of a register offset's shift, as the encoder chooses it (`single`): 1 for a
byte access's shift 0, 0 for any other shift 0, 1 for a shift of the access size, and otherwise
the error `e`. -/
def sBitOf (size : Nat) (amount : MemExtendAmount) (e : EncodeError) : Except EncodeError Nat :=
  if memExtendAmountNum amount = 0 then pure (if size = 0 then 1 else 0)
  else if memExtendAmountNum amount = size then pure 1 else throw e

/-- The `S` bit the encoder chooses is a bit, and the decoder's `memExtendAmount` reads the
shift back from it. -/
theorem memExtendAmount_sBitOf {size sBit : Nat} {amount : MemExtendAmount} {e : EncodeError}
    (hsz : size < 4) (h : sBitOf size amount e = .ok sBit) :
    sBit < 2 ∧ memExtendAmount size sBit = some amount := by
  rcases size with _ | _ | _ | _ | _ <;> cases amount <;>
    simp [sBitOf, memExtendAmountNum, memExtendAmount, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h ⊢ <;>
    first | omega | (subst h; decide)

/-- `single`'s register-offset tail as `sBitOf` and a bind. The `do` block inlines `sBitOf`'s
`if` and distributes the bind over its branches; this is the one lemma that depends on that
shape. -/
theorem sBitOf_bind {size : Nat} {amount : MemExtendAmount} {e : EncodeError}
    {g : Nat → Fragment RelocKind} :
    (if memExtendAmountNum amount = 0 then
        ((pure (if size = 0 then 1 else 0) : Except EncodeError Nat) >>= fun sBit => pure (g sBit))
      else if memExtendAmountNum amount = size then
        ((pure 1 : Except EncodeError Nat) >>= fun sBit => pure (g sBit))
      else ((throw e : Except EncodeError Nat) >>= fun sBit => pure (g sBit))) =
    (sBitOf size amount e >>= fun sBit => pure (g sBit)) := by
  unfold sBitOf; split
  · rfl
  · split <;> rfl

/-- A check under a condition (`if c then require b e`, then the rest): `b` holds if `c` does,
and the rest succeeds. -/
theorem ite_require_bind_ok {α} {c : Prop} [Decidable c] {b : Bool} {e : EncodeError}
    {k : Except EncodeError α} {r : α} :
    (if c then (require b e >>= fun _ => k) else k) = .ok r ↔ (c → b = true) ∧ k = .ok r := by
  by_cases hc : c <;> simp [hc, require_bind_ok]

/-! ## The encoders, for any descriptor -/

/-- `single` with an unsigned offset: a literal, `:lo12:` or `:got_lo12:`. -/
theorem single_unsigned {s : Single} {b : RegOrSp .W64} {e : ConstExpr} {wb : Bool}
    {mk : AddrExpr → Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8}
    (hsz : s.size < 4) (hopc : s.opc < 4) (hrt : s.rt < 32)
    (hop : ∀ a', singleOp s.size s.opc s.rt a' = some (mk a'))
    (h : single s ⟨b, .imm ⟨e, none⟩⟩ wb = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normAddr L G s.size ⟨b, .imm ⟨e, none⟩⟩)) := by
  have hb := spNum_lt b
  simp only [single] at h
  split at h
  · rename_i l
    simp only [↓require_bind_ok, pure_eq_ok] at h
    obtain ⟨hs, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨hs3, -⟩ := hs
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    simp only [withGot_eq, RelocKind.viaGot, ↓reduceIte, Int.add_zero] at hx hap
    obtain ⟨rfl, hm⟩ := apply_ld64GotLo12
      (by simp only [Single.base]; word_lt) (by simp only [Single.base]; word_fields) hap
    rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normAddr, lo12Field_got hx]
    word_fields
    rw [hs3, lo12_mul hm, value_of_not_pcrel rfl _ pc 0, sp_spNum, ← hs3, hop]
  · rename_i e' hn
    simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨⟨l, k⟩, hs, rfl⟩ := h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    simp only [withGot_eq, ldstLo12_not_viaGot, Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨rfl, hm⟩ := apply_ldstLo12 hsz
      (by simp only [Single.base]; word_lt) (by simp only [Single.base]; word_fields) hap
    rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normAddr,
      lo12Field_sym (k := RelocKind.ldstLo12 s.size) hs hx]
    word_fields
    rw [lo12_mul hm, value_of_not_pcrel (ldstLo12_pcrel s.size) _ pc 0, sp_spNum, hop]
  · rename_i hn1 hn2
    simp only [↓require_bind_ok, bind_eq_ok, decide_eq_true_eq, pure_eq_ok] at h
    obtain ⟨v, hv, ⟨h0, hm, hlt⟩, rfl⟩ := h
    rw [resolveWith_word] at hr; cases hr
    simp only [Int.natCast_pow, Int.reduceNatCast'] at hm hlt ⊢
    have hq : (v / 2 ^ s.size).toNat < 4096 := by omega
    rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normAddr, lo12Field_of_constOf hv]
    word_fields
    rw [toNat_div_mul h0 hm, sp_spNum, hop]

/-- `single` with a pre- or post-index offset. -/
theorem single_index {s : Single} {b : RegOrSp .W64} {e : ConstExpr} {idx : Index} {wb : Bool}
    {mk : AddrExpr → Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8}
    (hsz : s.size < 4) (hopc : s.opc < 4) (hrt : s.rt < 32)
    (hop : ∀ a', singleOp s.size s.opc s.rt a' = some (mk a'))
    (hwb : wb = true → RegRel s.reg s.rt ∧ ¬(s.size = 3 ∧ s.opc = 2))
    (h : single s ⟨b, .imm ⟨e, some idx⟩⟩ wb = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normAddr L G s.size ⟨b, .imm ⟨e, some idx⟩⟩)) := by
  have hb := spNum_lt b
  simp only [single, ↓inRange_bind_ok, bind_eq_ok, pure_eq_ok] at h
  obtain ⟨_, hw, v, hv, ⟨h1, h2⟩, u, hc, rfl⟩ := h
  rw [require_eq_ok] at hw
  obtain ⟨hrel, hnp⟩ := hwb hw
  have hnp' : ¬s.size = 3 ∨ ¬s.opc = 2 := by omega
  have hwo := writebackOk_of_check (regs := [s.reg]) (rts := [s.rt]) ⟨hrel, trivial⟩ hc
  rw [resolveWith_word] at hr; cases hr
  have hsx : sext (bitsOf v 9) 9 = v := sext_bitsOf (by decide) (by omega) (by omega)
  cases idx <;>
  · rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleOther (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleOther, Single.base, normAddr, fold_of_constOf hv]
    word_fields
    simp_all [guard, sp_spNum]

/-- `single` with a register offset. -/
theorem single_reg {s : Single} {b : RegOrSp .W64} {r : RegOrZrW} {x : MemExtend} {wb : Bool}
    {mk : AddrExpr → Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8}
    (hsz : s.size < 4) (hopc : s.opc < 4) (hrt : s.rt < 32)
    (hop : ∀ a', singleOp s.size s.opc s.rt a' = some (mk a'))
    (h : single s ⟨b, .reg ⟨r, x⟩⟩ wb = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normAddr L G s.size ⟨b, .reg ⟨r, x⟩⟩)) := by
  have hb := spNum_lt b
  obtain ⟨rw, rr⟩ := r
  obtain ⟨type, amount⟩ := x
  have hm := zrNum_lt rr
  cases type <;>
  · simp only [single] at h
    rw [require_bind_ok, decide_eq_true_eq] at h
    obtain ⟨hw, h⟩ := h
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    subst hw
    rw [sBitOf_bind, bind_eq_ok] at h
    obtain ⟨sBit, hsb, h⟩ := h
    rw [pure_eq_ok] at h
    subst h
    obtain ⟨hs1, hsa⟩ := memExtendAmount_sBitOf hsz hsb
    rw [resolveWith_word] at hr; cases hr
    rw [decodeBytes_le (by simp only [Single.base, memExtendNum]; word_lt),
      decodeNat_singleOther (by simp only [Single.base, memExtendNum]; word_fields)]
    simp only [AArch64Asm.Decode.singleOther, Single.base, normAddr, memExtendNum]
    word_fields
    simp_all [guard, sp_spNum, zr_zrNum, memExtendType]

/-- `single`, at any address: the decoder gives back the instruction `mk` of the normalised
address, given that `singleOp` builds `mk` (`hop`). -/
theorem single_inverse {s : Single} {a : AddrExpr} {wb : Bool}
    {mk : AddrExpr → Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8}
    (hsz : s.size < 4) (hopc : s.opc < 4) (hrt : s.rt < 32)
    (hop : ∀ a', singleOp s.size s.opc s.rt a' = some (mk a'))
    (hwb : wb = true → RegRel s.reg s.rt ∧ ¬(s.size = 3 ∧ s.opc = 2))
    (h : single s a wb = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normAddr L G s.size a)) := by
  obtain ⟨b, ⟨e, _ | idx⟩ | ⟨r, x⟩⟩ := a
  · exact single_unsigned hsz hopc hrt hop h hr
  · exact single_index hsz hopc hrt hop hwb h hr
  · exact single_reg hsz hopc hrt hop h hr

/-- `unscaled`: the decoder gives back the instruction `mk` of the normalised address. -/
theorem unscaled_inverse {s : Single} {a : UnscaledAddrExpr}
    {mk : UnscaledAddrExpr → Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8}
    (hsz : s.size < 4) (hopc : s.opc < 4) (hrt : s.rt < 32)
    (hop : ∀ a', unscaledOp s.size s.opc s.rt a' = some (mk a'))
    (h : unscaled s a = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normUnscaled a)) := by
  obtain ⟨b, e⟩ := a
  have hb := spNum_lt b
  simp only [unscaled, ↓inRange_bind_ok, bind_eq_ok, pure_eq_ok] at h
  obtain ⟨v, hv, ⟨h1, h2⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  have hsx : sext (bitsOf v 9) 9 = v := sext_bitsOf (by decide) (by omega) (by omega)
  rw [decodeBytes_le (by simp only [Single.base]; word_lt),
    decodeNat_singleOther (by simp only [Single.base]; word_fields)]
  simp only [AArch64Asm.Decode.singleOther, Single.base, normUnscaled, fold_of_constOf hv]
  word_fields
  simp_all [sp_spNum]

/-- `pair`: the decoder gives back the instruction `mk` of the normalised address, given that
`pairOp` builds `mk` (`hop`), the scale is the decoder's (`hsc`) and the transferred registers
are the writeback check's (`hr1`, `hr2`). -/
theorem pair_inverse {mn : String} {opc l scale rt rt2 : Nat} {r1 r2 : Option XReg}
    {a : AddrExpr} {mk : AddrExpr → Instr} {f : Fragment RelocKind}
    {L G : Kraken.Label → Option Int} {pc : Int} {bs : List UInt8}
    (hopc : opc < 4) (hl : l < 2) (hsc : scale = if opc = 2 then 3 else 2) (hrt : rt < 32)
    (hrt2 : rt2 < 32) (hr1 : RegRel r1 rt) (hr2 : RegRel r2 rt2)
    (hop : ∀ a', pairOp opc l rt rt2 a' = some (mk a'))
    (h : AArch64Asm.Encode.pair mn opc l scale rt rt2 r1 r2 a = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normPairAddr a)) := by
  obtain ⟨b, ⟨e, index⟩ | ⟨r, x⟩⟩ := a
  · have hb := spNum_lt b
    simp only [AArch64Asm.Encode.pair] at h
    rw [ite_require_bind_ok] at h
    obtain ⟨hne, h⟩ := h
    have hne' : l = 1 → rt ≠ rt2 := fun h => by simpa using hne h
    have hsc' : scale = 2 ∨ scale = 3 := by split at hsc <;> omega
    simp only [↓require_bind_ok, ↓inRange_bind_ok, bind_eq_ok, decide_eq_true_eq] at h
    obtain ⟨v, hv, hm, ⟨h1, h2⟩, h⟩ := h
    have hq : -2 ^ (7 - 1) ≤ v / 2 ^ scale ∧ v / 2 ^ scale < 2 ^ (7 - 1) := by
      rcases hsc' with rfl | rfl <;> simp only [Int.reducePow, Nat.reduceSub] at hm h1 h2 ⊢ <;>
        omega
    have hsx := sext_bitsOf_mul (by decide) hm hq.1 hq.2
    rcases index with _ | _ | _ <;>
      simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, pure_eq_ok, bind_eq_ok] at h
    all_goals first
      | (obtain ⟨u, hc, rfl⟩ := h
         have hwo := writebackOk_of_check (regs := [r1, r2]) (rts := [rt, rt2])
           ⟨hr1, hr2, trivial⟩ hc)
      | subst h
    all_goals
      rw [resolveWith_word] at hr; cases hr
      rw [decodeBytes_le (by word_lt), decodeNat_pair (by word_fields)]
      simp only [AArch64Asm.Decode.pair, normPairAddr, fold_of_constOf hv]
      word_fields
      rw [← hsc, hsx, sp_spNum, guard, ite_eq_left (by
        refine ⟨trivial, hne', ?_⟩
        first | (simp; done) | simp [hwo])]
      exact hop _
  · simp only [AArch64Asm.Encode.pair] at h
    rw [ite_require_bind_ok] at h
    cases h.2

/-- A load or store of a general register through `single` (`sgl`): its transfer register is
the writeback check's. -/
theorem sgl_inverse {w : RegWidth} {mn : String} {size opc : Nat} {r : RegOrZr w} {a : AddrExpr}
    {mk : AddrExpr → Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8}
    (hsz : size < 4) (hopc : opc < 4) (hnp : ¬(size = 3 ∧ opc = 2))
    (hop : ∀ a', singleOp size opc (zrNum r) a' = some (mk a'))
    (h : single (sgl mn size opc r) a = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normAddr L G size a)) :=
  single_inverse (s := sgl mn size opc r) hsz hopc (zrNum_lt r) hop
    (fun _ => ⟨regRel_zr r, hnp⟩) h hr

/-- An unscaled load or store of a general register (`sgl`). -/
theorem sglU_inverse {w : RegWidth} {mn : String} {size opc : Nat} {r : RegOrZr w}
    {a : UnscaledAddrExpr} {mk : UnscaledAddrExpr → Instr} {f : Fragment RelocKind}
    {L G : Kraken.Label → Option Int} {pc : Int} {bs : List UInt8}
    (hsz : size < 4) (hopc : opc < 4)
    (hop : ∀ a', unscaledOp size opc (zrNum r) a' = some (mk a'))
    (h : unscaled (sgl mn size opc r) a = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (mk (normUnscaled a)) :=
  unscaled_inverse (s := sgl mn size opc r) hsz hopc (zrNum_lt r) hop h hr

section arms

variable {f : Fragment RelocKind} {L G : Kraken.Label → Option Int} {pc : Int}
  {bs : List UInt8}

/-! ## Single loads and stores -/

/-- `ldr` (`LDR (immediate)`, `LDR (register)`); a literal load is refused. -/
theorem inverse_ldr {w : RegWidth} {d : RegOrZr w} {a : AddrOrLit}
    (h : encode ⟨w, .LDR d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDR d a⟩) := by
  rw [normalise_of_ok h hr]
  rcases a with a | l
  · exact sgl_inverse (mn := "ldr") (mk := fun a => ⟨w, .LDR d (.addr a)⟩) (regSize_lt w)
      (by decide) (by omega) (fun _ => by cases w <;> simp [singleOp, regSize, zr_zrNum]) h hr
  · cases (h : literal "ldr" = .ok f)

/-- `str`. -/
theorem inverse_str {w : RegWidth} {d : RegOrZr w} {a : AddrExpr}
    (h : encode ⟨w, .STR d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .STR d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "str") (mk := fun a => ⟨w, .STR d a⟩) (regSize_lt w)
    (by decide) (by omega) (fun _ => by cases w <;> simp [singleOp, regSize, zr_zrNum]) h hr

/-- `ldrb`. -/
theorem inverse_ldrb {d : RegOrZr .W32} {a : AddrExpr}
    (h : encode ⟨.W32, .LDRB d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .LDRB d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "ldrb") (mk := fun a => ⟨.W32, .LDRB d a⟩) (by decide)
    (by decide) (by omega) (fun _ => by simp [singleOp, zr_zrNum]) h hr

/-- `strb`. -/
theorem inverse_strb {d : RegOrZr .W32} {a : AddrExpr}
    (h : encode ⟨.W32, .STRB d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .STRB d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "strb") (mk := fun a => ⟨.W32, .STRB d a⟩) (by decide)
    (by decide) (by omega) (fun _ => by simp [singleOp, zr_zrNum]) h hr

/-- `ldrsb`, to either width. -/
theorem inverse_ldrsb {w : RegWidth} {d : RegOrZr w} {a : AddrExpr}
    (h : encode ⟨w, .LDRSB d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDRSB d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "ldrsb") (mk := fun a => ⟨w, .LDRSB d a⟩) (by decide)
    (signedOpc_lt w) (by omega) (fun _ => by cases w <;> simp [singleOp, signedOpc, zr_zrNum])
    h hr

/-- `ldrh`. -/
theorem inverse_ldrh {d : RegOrZr .W32} {a : AddrExpr}
    (h : encode ⟨.W32, .LDRH d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .LDRH d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "ldrh") (mk := fun a => ⟨.W32, .LDRH d a⟩) (by decide)
    (by decide) (by omega) (fun _ => by simp [singleOp, zr_zrNum]) h hr

/-- `strh`. -/
theorem inverse_strh {d : RegOrZr .W32} {a : AddrExpr}
    (h : encode ⟨.W32, .STRH d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .STRH d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "strh") (mk := fun a => ⟨.W32, .STRH d a⟩) (by decide)
    (by decide) (by omega) (fun _ => by simp [singleOp, zr_zrNum]) h hr

/-- `ldrsh`, to either width. -/
theorem inverse_ldrsh {w : RegWidth} {d : RegOrZr w} {a : AddrExpr}
    (h : encode ⟨w, .LDRSH d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDRSH d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sgl_inverse (mn := "ldrsh") (mk := fun a => ⟨w, .LDRSH d a⟩) (by decide)
    (signedOpc_lt w) (by omega) (fun _ => by cases w <;> simp [singleOp, signedOpc, zr_zrNum])
    h hr

/-- `ldrsw`; a literal load is refused. -/
theorem inverse_ldrsw {d : RegOrZr .W64} {a : AddrOrLit}
    (h : encode ⟨.W64, .LDRSW d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .LDRSW d a⟩) := by
  rw [normalise_of_ok h hr]
  rcases a with a | l
  · exact sgl_inverse (mn := "ldrsw") (mk := fun a => ⟨.W64, .LDRSW d (.addr a)⟩) (by decide)
      (by decide) (by omega) (fun _ => by simp [singleOp, zr_zrNum]) h hr
  · cases (h : literal "ldrsw" = .ok f)

/-- `prfm`: no writeback form (`single`'s `writeback := false`). -/
theorem inverse_prfm {p : PrefetchOp} {a : AddrExpr}
    (h : encode ⟨.W64, .PRFM p a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .PRFM p a⟩) := by
  rw [normalise_of_ok h hr]
  exact single_inverse (s := { mn := "prfm", size := 3, opc := 2, rt := prfopNum p, reg := none })
    (wb := false) (mk := fun a => ⟨.W64, .PRFM p a⟩) (show 3 < 4 by decide)
    (show 2 < 4 by decide) (by
      have := prfopNum_lt p; simp only; omega)
    (fun _ => by simp [singleOp, prfop_prfopNum]) (fun h => nomatch h) h hr

/-! ## Unscaled loads and stores -/

/-- `ldur`. -/
theorem inverse_ldur {w : RegWidth} {d : RegOrZr w} {a : UnscaledAddrExpr}
    (h : encode ⟨w, .LDUR d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDUR d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "ldur") (mk := fun a => ⟨w, .LDUR d a⟩) (regSize_lt w)
    (by decide) (fun _ => by cases w <;> simp [unscaledOp, regSize, zr_zrNum]) h hr

/-- `stur`. -/
theorem inverse_stur {w : RegWidth} {d : RegOrZr w} {a : UnscaledAddrExpr}
    (h : encode ⟨w, .STUR d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .STUR d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "stur") (mk := fun a => ⟨w, .STUR d a⟩) (regSize_lt w)
    (by decide) (fun _ => by cases w <;> simp [unscaledOp, regSize, zr_zrNum]) h hr

/-- `ldurb`. -/
theorem inverse_ldurb {d : RegOrZr .W32} {a : UnscaledAddrExpr}
    (h : encode ⟨.W32, .LDURB d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .LDURB d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "ldurb") (mk := fun a => ⟨.W32, .LDURB d a⟩) (by decide)
    (by decide) (fun _ => by simp [unscaledOp, zr_zrNum]) h hr

/-- `sturb`. -/
theorem inverse_sturb {d : RegOrZr .W32} {a : UnscaledAddrExpr}
    (h : encode ⟨.W32, .STURB d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .STURB d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "sturb") (mk := fun a => ⟨.W32, .STURB d a⟩) (by decide)
    (by decide) (fun _ => by simp [unscaledOp, zr_zrNum]) h hr

/-- `ldursb`, to either width. -/
theorem inverse_ldursb {w : RegWidth} {d : RegOrZr w} {a : UnscaledAddrExpr}
    (h : encode ⟨w, .LDURSB d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDURSB d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "ldursb") (mk := fun a => ⟨w, .LDURSB d a⟩) (by decide)
    (signedOpc_lt w) (fun _ => by cases w <;> simp [unscaledOp, signedOpc, zr_zrNum]) h hr

/-- `ldurh`. -/
theorem inverse_ldurh {d : RegOrZr .W32} {a : UnscaledAddrExpr}
    (h : encode ⟨.W32, .LDURH d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .LDURH d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "ldurh") (mk := fun a => ⟨.W32, .LDURH d a⟩) (by decide)
    (by decide) (fun _ => by simp [unscaledOp, zr_zrNum]) h hr

/-- `sturh`. -/
theorem inverse_sturh {d : RegOrZr .W32} {a : UnscaledAddrExpr}
    (h : encode ⟨.W32, .STURH d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W32, .STURH d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "sturh") (mk := fun a => ⟨.W32, .STURH d a⟩) (by decide)
    (by decide) (fun _ => by simp [unscaledOp, zr_zrNum]) h hr

/-- `ldursh`, to either width. -/
theorem inverse_ldursh {w : RegWidth} {d : RegOrZr w} {a : UnscaledAddrExpr}
    (h : encode ⟨w, .LDURSH d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDURSH d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "ldursh") (mk := fun a => ⟨w, .LDURSH d a⟩) (by decide)
    (signedOpc_lt w) (fun _ => by cases w <;> simp [unscaledOp, signedOpc, zr_zrNum]) h hr

/-- `ldursw`. -/
theorem inverse_ldursw {d : RegOrZr .W64} {a : UnscaledAddrExpr}
    (h : encode ⟨.W64, .LDURSW d a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .LDURSW d a⟩) := by
  rw [normalise_of_ok h hr]
  exact sglU_inverse (mn := "ldursw") (mk := fun a => ⟨.W64, .LDURSW d a⟩) (by decide)
    (by decide) (fun _ => by simp [unscaledOp, zr_zrNum]) h hr

/-! ## Pairs -/

/-- `ldp`, at either width. -/
theorem inverse_ldp {w : RegWidth} {d1 d2 : RegOrZr w} {a : AddrExpr}
    (h : encode ⟨w, .LDP d1 d2 a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .LDP d1 d2 a⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.pair "ldp" (if w = .W64 then 2 else 0) 1 (regSize w) (zrNum d1)
    (zrNum d2) (zrReg? d1) (zrReg? d2) a = .ok f := h
  exact pair_inverse (mk := fun a => ⟨w, .LDP d1 d2 a⟩) (by cases w <;> decide) (by decide)
    (by cases w <;> rfl) (zrNum_lt d1) (zrNum_lt d2) (regRel_zr d1) (regRel_zr d2)
    (fun _ => by cases w <;> simp [pairOp, zr_zrNum]) h hr

/-- `stp`, at either width. -/
theorem inverse_stp {w : RegWidth} {d1 d2 : RegOrZr w} {a : AddrExpr}
    (h : encode ⟨w, .STP d1 d2 a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨w, .STP d1 d2 a⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.pair "stp" (if w = .W64 then 2 else 0) 0 (regSize w) (zrNum d1)
    (zrNum d2) (zrReg? d1) (zrReg? d2) a = .ok f := h
  exact pair_inverse (mk := fun a => ⟨w, .STP d1 d2 a⟩) (by cases w <;> decide) (by decide)
    (by cases w <;> rfl) (zrNum_lt d1) (zrNum_lt d2) (regRel_zr d1) (regRel_zr d2)
    (fun _ => by cases w <;> simp [pairOp, zr_zrNum]) h hr

/-- `ldpsw`. -/
theorem inverse_ldpsw {d1 d2 : RegOrZr .W64} {a : AddrExpr}
    (h : encode ⟨.W64, .LDPSW d1 d2 a⟩ = .ok f) (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc ⟨.W64, .LDPSW d1 d2 a⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.pair "ldpsw" 1 1 2 (zrNum d1) (zrNum d2) (zrReg? d1) (zrReg? d2)
    a = .ok f := h
  exact pair_inverse (mk := fun a => ⟨.W64, .LDPSW d1 d2 a⟩) (by decide) (by decide)
    rfl (zrNum_lt d1) (zrNum_lt d2) (regRel_zr d1) (regRel_zr d2)
    (fun _ => by simp [pairOp, zr_zrNum]) h hr

end arms

/-! ## The class -/

/-- The instructions of the load and store class: those of `encodeOp`'s arms for the single
loads and stores (`ldr`, `str`, `ldrb`, `strb`, `ldrsb`, `ldrh`, `strh`, `ldrsh`, `ldrsw`, and
`prfm`), the unscaled ones (`ldur`, …, `ldursw`) and the pairs (`ldp`, `stp`, `ldpsw`). -/
inductive Covers : Instr → Prop
  | LDR {w : RegWidth} (d : RegOrZr w) (a : AddrOrLit) : Covers ⟨w, .LDR d a⟩
  | STR {w : RegWidth} (s : RegOrZr w) (a : AddrExpr) : Covers ⟨w, .STR s a⟩
  | LDUR {w : RegWidth} (d : RegOrZr w) (a : UnscaledAddrExpr) : Covers ⟨w, .LDUR d a⟩
  | STUR {w : RegWidth} (s : RegOrZr w) (a : UnscaledAddrExpr) : Covers ⟨w, .STUR s a⟩
  | LDP {w : RegWidth} (d1 d2 : RegOrZr w) (a : AddrExpr) : Covers ⟨w, .LDP d1 d2 a⟩
  | STP {w : RegWidth} (s1 s2 : RegOrZr w) (a : AddrExpr) : Covers ⟨w, .STP s1 s2 a⟩
  | LDRB (d : RegOrZr .W32) (a : AddrExpr) : Covers ⟨.W32, .LDRB d a⟩
  | LDURB (d : RegOrZr .W32) (a : UnscaledAddrExpr) : Covers ⟨.W32, .LDURB d a⟩
  | STRB (s : RegOrZr .W32) (a : AddrExpr) : Covers ⟨.W32, .STRB s a⟩
  | STURB (s : RegOrZr .W32) (a : UnscaledAddrExpr) : Covers ⟨.W32, .STURB s a⟩
  | LDRSB {w : RegWidth} (d : RegOrZr w) (a : AddrExpr) : Covers ⟨w, .LDRSB d a⟩
  | LDURSB {w : RegWidth} (d : RegOrZr w) (a : UnscaledAddrExpr) : Covers ⟨w, .LDURSB d a⟩
  | LDRH (d : RegOrZr .W32) (a : AddrExpr) : Covers ⟨.W32, .LDRH d a⟩
  | LDURH (d : RegOrZr .W32) (a : UnscaledAddrExpr) : Covers ⟨.W32, .LDURH d a⟩
  | STRH (s : RegOrZr .W32) (a : AddrExpr) : Covers ⟨.W32, .STRH s a⟩
  | STURH (s : RegOrZr .W32) (a : UnscaledAddrExpr) : Covers ⟨.W32, .STURH s a⟩
  | LDRSH {w : RegWidth} (d : RegOrZr w) (a : AddrExpr) : Covers ⟨w, .LDRSH d a⟩
  | LDURSH {w : RegWidth} (d : RegOrZr w) (a : UnscaledAddrExpr) : Covers ⟨w, .LDURSH d a⟩
  | LDRSW (d : RegOrZr .W64) (a : AddrOrLit) : Covers ⟨.W64, .LDRSW d a⟩
  | LDURSW (d : RegOrZr .W64) (a : UnscaledAddrExpr) : Covers ⟨.W64, .LDURSW d a⟩
  | LDPSW (d1 d2 : RegOrZr .W64) (a : AddrExpr) : Covers ⟨.W64, .LDPSW d1 d2 a⟩
  | PRFM (p : PrefetchOp) (a : AddrExpr) : Covers ⟨.W64, .PRFM p a⟩

/-- The encoder inverse for the load and store class (step 19.20). It covers exactly the
`Operation` constructors `LDR`, `STR`, `LDUR`, `STUR`, `LDP`, `STP`, `LDRB`, `LDURB`, `STRB`,
`STURB`, `LDRSB`, `LDURSB`, `LDRH`, `LDURH`, `STRH`, `STURH`, `LDRSH`, `LDURSH`, `LDRSW`,
`LDURSW`, `LDPSW` and `PRFM`, at every width and every value of their arguments (`Covers`):
every addressing form (unsigned offset, literal or `:lo12:`/`:got_lo12:`; pre- and post-index;
register offset; unscaled; pair offset and writeback). The literal loads (`LDR`, `LDRSW` of a
`.lit`) hold vacuously: the encoder refuses them. -/
theorem inverse {i : Instr} {f : Fragment RelocKind} {L G : Kraken.Label → Option Int}
    {pc : Int} {bs : List UInt8} (hc : Covers i) (h : encode i = .ok f)
    (hr : f.resolveWith (withGot L G) pc = .ok bs) :
    decodeBytes bs = some (normalise L G pc i) := by
  cases hc with
  | LDR => exact inverse_ldr h hr
  | STR => exact inverse_str h hr
  | LDUR => exact inverse_ldur h hr
  | STUR => exact inverse_stur h hr
  | LDP => exact inverse_ldp h hr
  | STP => exact inverse_stp h hr
  | LDRB => exact inverse_ldrb h hr
  | LDURB => exact inverse_ldurb h hr
  | STRB => exact inverse_strb h hr
  | STURB => exact inverse_sturb h hr
  | LDRSB => exact inverse_ldrsb h hr
  | LDURSB => exact inverse_ldursb h hr
  | LDRH => exact inverse_ldrh h hr
  | LDURH => exact inverse_ldurh h hr
  | STRH => exact inverse_strh h hr
  | STURH => exact inverse_sturh h hr
  | LDRSH => exact inverse_ldrsh h hr
  | LDURSH => exact inverse_ldursh h hr
  | LDRSW => exact inverse_ldrsw h hr
  | LDURSW => exact inverse_ldursw h hr
  | LDPSW => exact inverse_ldpsw h hr
  | PRFM => exact inverse_prfm h hr

/-! ## Instances

`inverse` on known words, so that a vacuous statement (hypotheses nothing satisfies) shows:
`ldr x0, [x1, #8]`, `strb w0, [x1, x2, lsl #0]`, `stp x29, x30, [sp, #-16]!` and
`ldur w0, [x1, #-1]`. -/

section instances

variable (N : Kraken.Label → Option Int)

example : decodeBytes (Elf.le 4 0xF9400420) =
    some (normalise N N 0 ⟨.W64, .LDR (.low (.reg .X0) .W64)
      (.addr ⟨.low (.reg .X1) .W64, .imm ⟨.int64 8, none⟩⟩)⟩) :=
  inverse (.LDR _ _) rfl rfl

example : decodeBytes (Elf.le 4 0x38227820) =
    some (normalise N N 0 ⟨.W32, .STRB (.low (.reg .X0) .W32)
      ⟨.low (.reg .X1) .W64, .reg ⟨⟨.W64, .low (.reg .X2) .W64⟩, ⟨.UXTX, .E0⟩⟩⟩⟩) :=
  inverse (.STRB _ _) rfl rfl

example : decodeBytes (Elf.le 4 0xA9BF7BFD) =
    some (normalise N N 0 ⟨.W64, .STP (.low (.reg .X29) .W64) (.low (.reg .X30) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 (-16), some .Pre⟩⟩⟩) :=
  inverse (.STP _ _ _) rfl rfl

example : decodeBytes (Elf.le 4 0xB85FF020) =
    some (normalise N N 0
      ⟨.W32, .LDUR (.low (.reg .X0) .W32) ⟨.low (.reg .X1) .W64, .int64 (-1)⟩⟩) :=
  inverse (.LDUR _ _) rfl rfl

end instances

end AArch64Asm.Decode.Inverse.LoadStore
