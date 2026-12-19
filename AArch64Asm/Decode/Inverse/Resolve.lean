/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Bits
public import AArch64Asm.Decode.Normalise
public import AArch64Asm.Link.Range

/-!
# The encoder inverse: bytes and resolution

The resolution half of the AArch64 encoder inverse (milestone 19, step 19.17), shared by the
per-class proofs. The theorem they build up to (`AArch64Asm.Decode.Normalise`) is

  `encode i = .ok f → f.resolveWith S pc = .ok bs →
     decodeBytes bs = some (normalise S pc i)`

for every symbol map `S` (`withLink L G T I D` for a link), and every encoder class gives `f`
as `word w` or `wordFix w k s a` (`AArch64Asm.Encode`), one 32-bit word with at most one
fixup. So:

* **The encoder's checks.** `require_bind_ok` and `inRange_bind_ok`: a successful
  `require b e; rest` or `inRange fld v lo hi; rest` gives the proposition checked and the
  success of `rest`. They must rewrite before `bind_eq_ok` (which would leave an existential
  `Unit` instead), so an arm is read by `simp only [↓require_bind_ok, ↓inRange_bind_ok,
  bind_eq_ok, decide_eq_true_eq, pure_eq_ok] at h`, the checks pre-order
  (`decide_eq_true_eq` turns a check `require (decide p) e` into `p`). Unfold the arm's helpers
  that the check mentions (`unfold sgl at h`) before this pass: `simp` does not rewrite inside
  `decide`'s instance, so unfolding them in the same pass leaves `decide p = true` behind.
  A check under a condition, `if c then require b e` (or `inRange`) then the rest, which the
  `do` block distributes over the `if`, is read by `ite_require_bind_ok` and
  `ite_inRange_bind_ok`; a shift amount by `shiftAmount_eq_ok`.
* **Bytes.** `decodeBytes_le`: the decoder reads back the word `Elf.le 4` writes
  (`readLe_le_word`).
* **Resolution of a word.** `resolveWith_word`: a word with no fixup resolves to itself.
  `resolveWith_wordFix`: a word with a fixup resolves only if `S` gives its symbol (at its kind: the
  symbol, or its entry in its class's table) a value, at `x`, and its kind's `apply` patches the
  word with the relocation's value `k.value (x + a) pc`; the resolved bytes are `apply`'s. An arm
  that always gives a word is taken as `okWord W` and resolved by `word_bytes`; a fixed word that
  decodes to its normal form is the whole inverse (`inverse_word`).
* **One lemma per relocation kind**, from `apply`'s success to the patched word and the range
  of the value (the converse of `AArch64Asm.Fixup.value_ok`'s `apply` part): `apply_call26`,
  `apply_jump26`, `apply_condbr19` and `apply_tstbr14` (each fixing its field; `apply_branch` is all
  four), `apply_adr` (`ADR_PREL_LO21`), `apply_page` (the four page kinds: `ADR_PREL_PG_HI21`,
  `ADR_GOT_PAGE`, `TLSIE_ADR_GOTTPREL_PAGE21`, `TLSDESC_ADR_PAGE21`), `apply_lo12` (the five
  `:lo12:` kinds, the two TLS `add` kinds and the three 64-bit slot loads, and `apply_addLo12`,
  `apply_modLd64` and `apply_ldstLo12`, by context, with the scale fixed), and `apply_hi12`
  (`TLSLE_ADD_TPREL_HI12`). `TLSDESC_CALL` leaves the word unchanged
  (`RelocKind.apply_tlsdescCall`). Each states the patched word as the word `|||` its fields
  (`setBits_eq_or`), so that `word_fields` reads them, given that the encoder left them zero. The
  values come back through `adr_hilo`, `page_hilo` and `lo12_mul`; a literal `adr` or `adrp`
  operand, which the encoder splits itself into `x / 4` and `x % 4`, through `adr_lit` and
  `page_lit`.
* **Normalisation.** Under `h : encode i = .ok f` and `hr : f.resolveWith … = .ok bs`,
  `normalise` is `normaliseCore` (`normalise_of_ok`), whose field rewrites (`fold`,
  `logicalConst`, `target`, `adrpTarget`, `lo12Field`, `addImm`) give the literal of what the
  encoder read (`fold_of_constOf`, `logicalConst_of_constOf`, `target_of_lit`, `target_of_sym`,
  `adrpTarget_of_lit`, `adrpTarget_of_sym`, `adrpTarget_pg_of_sym`, `adrpTarget_mod`,
  `lo12Field_of_constOf`, `lo12Field_sym`, `lo12Field_mod`, `addImm_of_constOf`,
  `addImm_lo12`, `addImm_hi12`), each at the kind the encoder gave the fixup, so `S` is read
  where the resolution read it. The side conditions that no modifier is in play come from the
  encoder's own success (`relTarget_ok_cases`, `symOf_ok_not_sym`). A `:lo12:` kind's
  value does not depend on the place (`value_of_not_pcrel`, with `ldstLo12_pcrel` at any access
  size): normalisation evaluates it at 0, the fixup at `pc`.
* **A PC-relative branch.** `branchRel_ok` reads the encoder's shared `branchRel` once, for
  `b`, `bl`, `b.cond`, `cbz` and `tbz`: the word is the base with the field `q`, and the
  normalised target is `q` sign-extended, times 4, for a literal and a symbol alike.

**A class proof** (`tests/A64DecodeTests.lean` has representative ones) rewrites
`normalise` with `normalise_of_ok`, unfolds the encoder's arm to `word w` or `wordFix w k s a`
(reading its checks with `↓require_bind_ok` and `↓inRange_bind_ok`, as above), takes the
resolved bytes from `resolveWith_word` or `resolveWith_wordFix` and the kind's
`apply_*` lemma (its side conditions by `word_lt` and `word_fields`), rewrites `decodeBytes`
with `decodeBytes_le` (`word_lt`) and `decodeNat` with the class's `decodeNat_*` (its selecting
fields by `word_fields`), unfolds the class's decoder, and closes it with `word_fields`, the
operand inverses (`zr_zrNum`, …) and the immediates' lemmas. Unfolding `encodeOp` with `simp`
or `rw` takes about two seconds (its match has about 130 arms); stating the arm's encoder call
and taking `h` for it by unfolding (`replace h : adrp (zrNum d) t = .ok f := h`) does not.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64
open AArch64Asm.Encode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment Fixup readLe setBits packField Overflow)

/-! ## `Except` -/

theorem bind_eq_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_eq_ok {ε α} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-! ## The encoder's checks under success -/

theorem require_eq_ok {b : Bool} {e : EncodeError} {u : Unit} : require b e = .ok u ↔ b = true := by
  cases b <;> simp [require]

/-- A successful `require b e; rest`: `b` holds, and so does `rest`. -/
theorem require_bind_ok {α} {b : Bool} {e : EncodeError} {f : Unit → Except EncodeError α} {r : α} :
    (require b e >>= f) = .ok r ↔ b = true ∧ f () = .ok r := by
  cases b <;> simp [require, bind, Except.bind]

theorem inRange_eq_ok {fld : String} {v lo hi : Int} {u : Unit} :
    inRange fld v lo hi = .ok u ↔ lo ≤ v ∧ v ≤ hi := by
  simp [inRange, require_eq_ok]

/-- A successful `inRange fld v lo hi; rest`: `v` is in `[lo, hi]`, and `rest` succeeds. -/
theorem inRange_bind_ok {α} {fld : String} {v lo hi : Int} {f : Unit → Except EncodeError α}
    {r : α} : (inRange fld v lo hi >>= f) = .ok r ↔ (lo ≤ v ∧ v ≤ hi) ∧ f () = .ok r := by
  simp [inRange, require_bind_ok]

/-- A check under a condition (`if c then require b e`, then the rest, which the `do` block
distributes over the `if`): `b` holds if `c` does, and the rest succeeds. -/
theorem ite_require_bind_ok {α} {c : Prop} [Decidable c] {b : Bool} {e : EncodeError}
    {k : Except EncodeError α} {r : α} :
    (if c then (require b e >>= fun _ => k) else k) = .ok r ↔ (c → b = true) ∧ k = .ok r := by
  by_cases hc : c <;> simp [hc, require_bind_ok]

/-- A range check under a condition (`if c then inRange fld v lo hi`, then the rest): `v` is
in `[lo, hi]` if `c` holds, and the rest succeeds. -/
theorem ite_inRange_bind_ok {α} {c : Prop} [Decidable c] {fld : String} {v lo hi : Int}
    {k : Except EncodeError α} {r : α} :
    (if c then (inRange fld v lo hi >>= fun _ => k) else k) = .ok r ↔
      (c → lo ≤ v ∧ v ≤ hi) ∧ k = .ok r := by
  simp only [inRange, ite_require_bind_ok, decide_eq_true_eq]

/-- A successful `shiftAmount`: the amount is in `[0, width)`, and is its `Nat`. -/
theorem shiftAmount_eq_ok {mn : String} {w : RegWidth} {r : ShiftRegExpr w} {a : Nat} :
    shiftAmount mn w r = .ok a ↔
      (0 ≤ r.amount.toInt ∧ r.amount.toInt ≤ widthBits w - 1) ∧ a = r.amount.toInt.toNat := by
  simp only [shiftAmount, ↓inRange_bind_ok, pure_eq_ok]
  exact and_congr_right fun _ => eq_comm

/-! ## Words and bytes -/

theorem readLe_le_word {w : Nat} (h : w < 2 ^ 32) : readLe (Elf.le 4 w) = w := by
  rw [AArch64Asm.readLe_le]
  have : ((w : Int) % 2 ^ (8 * 4)) = w := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, Int.toNat_natCast]

/-- A word of four bytes decodes as the number they hold. -/
theorem decodeBytes_of_length {bs : List UInt8} (h : bs.length = 4) :
    decodeBytes bs = decodeNat (readLe bs) := by
  have hl := AArch64Asm.readLe_lt bs
  rw [h] at hl
  simp only [decodeBytes, h, ↓reduceIte, decode]
  congr 1
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hl

/-- The decoder reads back the word `Elf.le 4` writes. -/
theorem decodeBytes_le {w : Nat} (h : w < 2 ^ 32) : decodeBytes (Elf.le 4 w) = decodeNat w := by
  rw [decodeBytes_of_length (AArch64Asm.le_length 4 _), readLe_le_word h]

/-! ## Resolution of a word -/

/-- A word with no fixup resolves to its bytes. -/
theorem resolveWith_word (S : RelocKind → Kraken.Label → Option Int) (pc : Int) (w : Nat) :
    (word w).resolveWith S pc = .ok (Elf.le 4 w) := rfl

/-- An encoder arm that always succeeds, with a word and no fixup. An arm's success `h` is
taken in this form by unfolding (`replace h : okWord … = .ok f := h`). -/
abbrev okWord (W : Nat) : Except EncodeError (Fragment RelocKind) := .ok (word W)

/-- A word with no fixup, resolved: its bytes. -/
theorem word_bytes {S : RelocKind → Kraken.Label → Option Int} {pc : Int} {W : Nat}
    {f : Fragment RelocKind} {bs : List UInt8} (h : okWord W = .ok f)
    (hr : f.resolveWith S pc = .ok bs) : bs = Elf.le 4 W := by
  cases h; rw [resolveWith_word] at hr; cases hr; rfl

/-- A word with a fixup of kind `k` against `s + a` resolves only if the symbol map gives `s` an
address `x` (for a GOT kind, its slot's), the addend is 0 if the kind takes none, the kind
patches a 4-byte field, and `apply` patches the word with the relocation's value: the resolved
bytes are `apply`'s. -/
theorem resolveWith_wordFix {S : RelocKind → Kraken.Label → Option Int} {pc : Int} {w : Nat}
    {k : RelocKind} {s : Kraken.Label} {a : Int} {bs : List UInt8}
    (h : (wordFix w k s a).resolveWith S pc = .ok bs) :
    ∃ x, S k s = some x ∧ (k.addendZero = true → a = 0) ∧ k.bytes = 4 ∧
      k.apply (k.value (x + a) pc) (Elf.le 4 w) = .ok bs := by
  have e1 : ∀ k : RelocKind, Encode.RelocInfo.bytes k = k.bytes := fun _ => rfl
  have e2 : ∀ k : RelocKind, Encode.RelocInfo.addendZero k = k.addendZero := fun _ => rfl
  have e3 : ∀ (k : RelocKind) t p, Encode.RelocInfo.value k t p = k.value t p := fun _ _ _ => rfl
  have e4 : ∀ (k : RelocKind) v w, Encode.RelocInfo.apply k v w = k.apply v w :=
    fun _ _ _ => rfl
  have hl := AArch64Asm.le_length 4 (w : Int)
  have hb : k.bytes = 4 ∨ k.bytes = 8 := by cases k <;> simp [RelocKind.bytes]
  have hz : k.addendZero = true → a = 0 := by
    intro hk
    refine Classical.byContradiction fun ha => ?_
    simp [Fragment.resolveWith, wordFix, Fragment.check, Fixup.checkIn, e2, hk, ha, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rcases hb with hb | hb
  · cases hS : S k s with
    | none =>
      simp [Fragment.resolveWith, wordFix, Fragment.check, Fixup.checkIn, Fixup.valueWith, hS, e1,
        hb, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
        Except.pure] at h
      by_cases hc : Encode.RelocInfo.addendZero k = false ∨ a = 0 <;> simp [hc] at h
    | some x =>
      refine ⟨x, rfl, hz, hb, ?_⟩
      simp [Fragment.resolveWith, wordFix, Fragment.check, Fixup.checkIn, Fixup.valueWith, hS, e1,
        e3, e4, hb, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
        Except.pure] at h
      by_cases hc : Encode.RelocInfo.addendZero k = false ∨ a = 0 <;> simp [hc] at h
      rw [List.take_of_length_le (by omega)] at h
      cases hap : k.apply (k.value (x + a) pc) (Elf.le 4 w) with
      | error e => simp [hap] at h
      | ok b =>
        simp only [hap] at h
        by_cases hb4 : b.length = 4 <;> simp [hb4] at h
        rw [← h, List.drop_of_length_le (by omega), List.append_nil]
  · simp [Fragment.resolveWith, wordFix, Fragment.check, Fixup.checkIn, e1, hb, hl, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hc : Encode.RelocInfo.addendZero k = false ∨ a = 0 <;> simp [hc] at h

/-! ## Patching a field -/

/-- The range `packField` checks of the scaled value `x` in a `width`-bit field. -/
def Fits (check : Overflow) (width : Nat) (x : Int) : Prop :=
  match check with
  | .signed => -2 ^ (width - 1) ≤ x ∧ x < 2 ^ (width - 1)
  | .unsigned => 0 ≤ x ∧ x < 2 ^ width
  | .truncate => True

/-- When `packField` succeeds: the field fits the word, the value is a multiple of the scale,
the quotient fits the field as `check` says, and the word is `setBits` of it. -/
theorem packField_eq_ok {w : List UInt8} {v : Int} {shift lo width : Nat} {check : Overflow}
    {w' : List UInt8} (h : packField w v shift lo width check = .ok w') :
    lo + width ≤ 8 * w.length ∧ v % 2 ^ shift = 0 ∧ Fits check width (v / 2 ^ shift) ∧
      w' = Elf.le w.length (setBits (readLe w) lo width (v / 2 ^ shift)) := by
  unfold packField at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · rename_i h1
      split at h
      · rename_i h2
        refine ⟨h1, h2, ?_⟩
        cases check
        · by_cases hc : -2 ^ (width - 1) ≤ v / 2 ^ shift ∧ v / 2 ^ shift < 2 ^ (width - 1)
          · simp only [hc, decide_true, Bool.and_self, ↓reduceIte, Except.ok.injEq] at h
            exact ⟨hc, h.symm⟩
          · rw [Decidable.not_and_iff_not_or_not] at hc
            rcases hc with hc | hc <;> simp [hc] at h
        · by_cases hc : 0 ≤ v / 2 ^ shift ∧ v / 2 ^ shift < 2 ^ width
          · simp only [hc, decide_true, Bool.and_self, ↓reduceIte, Except.ok.injEq] at h
            exact ⟨hc, h.symm⟩
          · rw [Decidable.not_and_iff_not_or_not] at hc
            rcases hc with hc | hc <;> simp [hc] at h
        · simp only [↓reduceIte, Except.ok.injEq] at h
          exact ⟨trivial, h.symm⟩
      · cases h
    · cases h
  · cases h

/-- A field the word leaves zero, set to the low bits of `x`: the word `|||` them. -/
theorem setBits_eq_or {W lo n : Nat} {x : Int} (h : field W lo n = 0) :
    setBits W lo n x = W ||| bitsOf x n <<< lo := by
  have hz : W / 2 ^ lo % 2 ^ n = 0 := by rw [← field_eq_div]; exact h
  have hs : setBits W lo n x = W + bitsOf x n * 2 ^ lo := by
    simp only [setBits, bitsOf, hz, Nat.zero_mul, Nat.sub_zero]
    push_cast; rfl
  rw [hs]
  have hc := bitsOf_lt x n
  generalize bitsOf x n = c at hc ⊢
  have hL := Nat.mod_lt W (Nat.two_pow_pos lo)
  have eW : W = 2 ^ lo * (2 ^ n * (W / 2 ^ lo / 2 ^ n)) + W % 2 ^ lo := by
    have e1 := Nat.div_add_mod W (2 ^ lo)
    have e2 := Nat.div_add_mod (W / 2 ^ lo) (2 ^ n)
    rw [hz, Nat.add_zero] at e2
    rw [e2]; omega
  generalize W / 2 ^ lo / 2 ^ n = B at eW
  generalize W % 2 ^ lo = L at eW hL
  subst eW
  have e3 : 2 ^ lo * (2 ^ n * B) + L + c * 2 ^ lo = 2 ^ lo * (2 ^ n * B + c) + L := by
    rw [Nat.mul_add, Nat.mul_comm c]; omega
  rw [e3, Nat.two_pow_add_eq_or_of_lt hL, Nat.two_pow_add_eq_or_of_lt hL,
    Nat.two_pow_add_eq_or_of_lt hc]
  simp only [Nat.mul_comm (2 ^ lo), ← Nat.shiftLeft_eq]
  rw [Nat.shiftLeft_or_distrib, Nat.or_assoc, Nat.or_assoc, Nat.or_comm L]

/-- `packField` on an encoder word whose field is zero: the patched word is the word `|||` the
field. -/
theorem packField_word {w : Nat} {v : Int} {shift lo width : Nat} {check : Overflow}
    {bs : List UInt8} (hw : w < 2 ^ 32) (hf : field w lo width = 0)
    (h : packField (Elf.le 4 w) v shift lo width check = .ok bs) :
    v % 2 ^ shift = 0 ∧ Fits check width (v / 2 ^ shift) ∧ lo + width ≤ 32 ∧
      bs = Elf.le 4 (w ||| bitsOf (v / 2 ^ shift) width <<< lo) := by
  obtain ⟨h1, h2, h3, rfl⟩ := packField_eq_ok h
  rw [AArch64Asm.le_length] at h1 ⊢
  rw [readLe_le_word hw, setBits_eq_or hf]
  exact ⟨h2, h3, by omega, rfl⟩

/-- The bound of a word `|||` a field inside it. -/
theorem or_field_lt {w : Nat} {x : Int} {lo n : Nat} (hw : w < 2 ^ 32) (h : lo + n ≤ 32) :
    w ||| bitsOf x n <<< lo < 2 ^ 32 := by
  rw [or_lt_iff, shiftLeft_lt_iff (by omega)]
  exact ⟨hw, Nat.lt_of_lt_of_le (bitsOf_lt x n) (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-! ## One lemma per relocation kind -/

/-- `CALL26`, `JUMP26` (`imm26` at bit 0), `CONDBR19` (`imm19` at bit 5) and `TSTBR14` (`imm14`
at bit 5): the value is a multiple of 4 whose quotient fits the field as a signed number, and
the field holds the quotient's low bits. -/
theorem apply_branch {k : RelocKind} {lo n : Nat}
    (hk : k = .call26 ∧ lo = 0 ∧ n = 26 ∨ k = .jump26 ∧ lo = 0 ∧ n = 26 ∨
      k = .condbr19 ∧ lo = 5 ∧ n = 19 ∨ k = .tstbr14 ∧ lo = 5 ∧ n = 14)
    {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32) (hf : field w lo n = 0)
    (h : k.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4) n <<< lo) ∧ v % 4 = 0 ∧
      -2 ^ (n - 1) ≤ v / 4 ∧ v / 4 < 2 ^ (n - 1) := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [RelocKind.apply] at h
    obtain ⟨h1, h2, -, rfl⟩ := packField_word hw hf h
    simp only [Fits, Int.reducePow] at h1 h2
    exact ⟨rfl, h1, h2⟩

/-- `CALL26` (`bl`): `imm26` at bit 0. -/
theorem apply_call26 {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 0 26 = 0) (h : RelocKind.call26.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4) 26) ∧ v % 4 = 0 ∧ -2 ^ 25 ≤ v / 4 ∧ v / 4 < 2 ^ 25 :=
  apply_branch (.inl ⟨rfl, rfl, rfl⟩) hw hf h

/-- `JUMP26` (`b`): `imm26` at bit 0. -/
theorem apply_jump26 {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 0 26 = 0) (h : RelocKind.jump26.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4) 26) ∧ v % 4 = 0 ∧ -2 ^ 25 ≤ v / 4 ∧ v / 4 < 2 ^ 25 :=
  apply_branch (.inr (.inl ⟨rfl, rfl, rfl⟩)) hw hf h

/-- `CONDBR19` (`b.cond`, `cbz`, `cbnz`): `imm19` at bit 5. -/
theorem apply_condbr19 {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 5 19 = 0) (h : RelocKind.condbr19.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4) 19 <<< 5) ∧ v % 4 = 0 ∧ -2 ^ 18 ≤ v / 4 ∧
      v / 4 < 2 ^ 18 :=
  apply_branch (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) hw hf h

/-- `TSTBR14` (`tbz`, `tbnz`): `imm14` at bit 5. -/
theorem apply_tstbr14 {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 5 14 = 0) (h : RelocKind.tstbr14.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4) 14 <<< 5) ∧ v % 4 = 0 ∧ -2 ^ 13 ≤ v / 4 ∧
      v / 4 < 2 ^ 13 :=
  apply_branch (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) hw hf h

/-- `ADR_PREL_LO21`: the displacement is in `[-2 ^ 20, 2 ^ 20)`; `immlo` (bits 30 and 29) holds
its low two bits and `immhi` (bits 23 to 5) the rest. -/
theorem apply_adr {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hlo : field w 29 2 = 0) (hhi : field w 5 19 = 0)
    (h : RelocKind.adrPrelLo21.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf v 2 <<< 29 ||| bitsOf (v / 4) 19 <<< 5) ∧
      -2 ^ 20 ≤ v ∧ v < 2 ^ 20 := by
  simp only [RelocKind.apply, bind_eq_ok] at h
  obtain ⟨w1, h1, h2⟩ := h
  obtain ⟨-, -, -, rfl⟩ := packField_word hw hlo h1
  have hw1 := or_field_lt (x := v / 2 ^ 0) (lo := 29) (n := 2) hw (by omega)
  have hf1 : field (w ||| bitsOf (v / 2 ^ 0) 2 <<< 29) 5 19 = 0 := by
    have := bitsOf_lt (v / 2 ^ 0) 2
    word_fields [hhi]
  obtain ⟨-, h3, -, rfl⟩ := packField_word hw1 hf1 h2
  simp only [Fits, Int.pow_zero, Int.ediv_one] at h3 ⊢
  have e : (v - v % 4) / 2 ^ 2 = v / 4 := by omega
  rw [e] at h3 ⊢
  exact ⟨rfl, by omega, by omega⟩

/-- The page kinds (`ADR_PREL_PG_HI21`, `ADR_GOT_PAGE`, `TLSIE_ADR_GOTTPREL_PAGE21`,
`TLSDESC_ADR_PAGE21`): the page displacement is a multiple of 4096 in `[-2 ^ 32, 2 ^ 32)`;
`immlo` holds the low two bits of the page number and `immhi` the rest. -/
theorem apply_page {k : RelocKind}
    (hk : k = .adrPrelPgHi21 ∨ k = .adrGotPage ∨ k = .tlsieAdrGottprelPage21 ∨
      k = .tlsdescAdrPage21) {v : Int} {w : Nat}
    {bs : List UInt8} (hw : w < 2 ^ 32) (hlo : field w 29 2 = 0) (hhi : field w 5 19 = 0)
    (h : k.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4096) 2 <<< 29 ||| bitsOf (v / 16384) 19 <<< 5) ∧
      v % 4096 = 0 ∧ -2 ^ 32 ≤ v ∧ v < 2 ^ 32 := by
  have h' : RelocKind.adrPrelPgHi21.apply v (Elf.le 4 w) = .ok bs := by
    rcases hk with rfl | rfl | rfl | rfl <;> exact h
  simp only [RelocKind.apply, bind_eq_ok] at h'
  obtain ⟨w1, h1, h2⟩ := h'
  obtain ⟨hm, -, -, rfl⟩ := packField_word hw hlo h1
  have hw1 := or_field_lt (x := v / 2 ^ 12) (lo := 29) (n := 2) hw (by omega)
  have hf1 : field (w ||| bitsOf (v / 2 ^ 12) 2 <<< 29) 5 19 = 0 := by
    have := bitsOf_lt (v / 2 ^ 12) 2
    word_fields [hhi]
  obtain ⟨-, h3, -, rfl⟩ := packField_word hw1 hf1 h2
  simp only [Fits] at h3 ⊢
  have e : (v - v % 2 ^ 14) / 2 ^ 14 = v / 16384 := by simp only [Int.reducePow]; omega
  rw [e] at h3 ⊢
  simp only [Int.reducePow, Nat.reduceSub] at hm h3 ⊢
  exact ⟨by trivial, hm, by omega, by omega⟩

/-- The `:lo12:` kinds (`ADD_ABS_LO12_NC`, `LDSTn_ABS_LO12_NC`, `TLSLE_ADD_TPREL_LO12_NC`,
`TLSDESC_ADD_LO12`) and the 64-bit slot loads (`LD64_GOT_LO12_NC`,
`TLSIE_LD64_GOTTPREL_LO12_NC`, `TLSDESC_LD64_LO12`): bits 11 to 0 of the value, a multiple of
the access size `2 ^ s`, divided by it, in `imm12` (bits 21 to 10). -/
theorem apply_lo12 {k : RelocKind} {s : Nat}
    (hk : k = .addAbsLo12Nc ∧ s = 0 ∨ k = .ldst8AbsLo12Nc ∧ s = 0 ∨
      k = .ldst16AbsLo12Nc ∧ s = 1 ∨ k = .ldst32AbsLo12Nc ∧ s = 2 ∨
      k = .ldst64AbsLo12Nc ∧ s = 3 ∨ k = .ld64GotLo12Nc ∧ s = 3 ∨
      k = .tlsleAddTprelLo12Nc ∧ s = 0 ∨ k = .tlsdescAddLo12 ∧ s = 0 ∨
      k = .tlsieLd64GottprelLo12Nc ∧ s = 3 ∨ k = .tlsdescLd64Lo12 ∧ s = 3)
    {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32) (hf : field w 10 12 = 0)
    (h : k.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v % 4096 / 2 ^ s) 12 <<< 10) ∧ v % 4096 % 2 ^ s = 0 := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [RelocKind.apply] at h
    obtain ⟨h1, -, -, rfl⟩ := packField_word hw hf h
    exact ⟨rfl, h1⟩

/-- The unscaled `add` kinds (`ADD_ABS_LO12_NC`, `TLSLE_ADD_TPREL_LO12_NC`, `TLSDESC_ADD_LO12`:
`addLo12`'s): the low 12 bits of the value at bit 10. -/
theorem apply_addLo12 {k : RelocKind}
    (hk : k = .addAbsLo12Nc ∨ k = .tlsleAddTprelLo12Nc ∨ k = .tlsdescAddLo12) {v : Int}
    {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 10 12 = 0) (h : k.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v % 4096) 12 <<< 10) := by
  have hk' : k = .addAbsLo12Nc ∧ 0 = 0 ∨ k = .ldst8AbsLo12Nc ∧ 0 = 0 ∨
      k = .ldst16AbsLo12Nc ∧ 0 = 1 ∨ k = .ldst32AbsLo12Nc ∧ 0 = 2 ∨
      k = .ldst64AbsLo12Nc ∧ 0 = 3 ∨ k = .ld64GotLo12Nc ∧ 0 = 3 ∨
      k = .tlsleAddTprelLo12Nc ∧ 0 = 0 ∨ k = .tlsdescAddLo12 ∧ 0 = 0 ∨
      k = .tlsieLd64GottprelLo12Nc ∧ 0 = 3 ∨ k = .tlsdescLd64Lo12 ∧ 0 = 3 := by
    rcases hk with rfl | rfl | rfl <;> simp
  have := (apply_lo12 hk' hw hf h).1
  simpa only [Int.pow_zero, Int.ediv_one] using this

/-- A modifier's 64-bit load kind (`RelocKind.modLd64`: `LD64_GOT_LO12_NC`,
`TLSIE_LD64_GOTTPREL_LO12_NC`, `TLSDESC_LD64_LO12`): the slot's low 12 bits, scaled by 8, at
bit 10. -/
theorem apply_modLd64 {m : SymModifier} {k : RelocKind} (hk : RelocKind.modLd64 m = some k)
    {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 10 12 = 0) (h : k.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v % 4096 / 2 ^ 3) 12 <<< 10) ∧ v % 4096 % 2 ^ 3 = 0 := by
  cases m <;> simp only [RelocKind.modLd64, Option.some.injEq, reduceCtorEq] at hk <;>
    subst hk <;> exact apply_lo12 (by simp) hw hf h

/-- A modifier's page kind (`RelocKind.modPage`: `ADR_GOT_PAGE`, `TLSIE_ADR_GOTTPREL_PAGE21`,
`TLSDESC_ADR_PAGE21`) is a page kind (`apply_page`). -/
theorem modPage_page {m : SymModifier} {k : RelocKind} (hk : RelocKind.modPage m = some k) :
    k = .adrPrelPgHi21 ∨ k = .adrGotPage ∨ k = .tlsieAdrGottprelPage21 ∨
      k = .tlsdescAdrPage21 := by
  cases m <;> simp only [RelocKind.modPage, Option.some.injEq, reduceCtorEq] at hk <;>
    subst hk <;> simp

/-- `TLSLE_ADD_TPREL_HI12` (`add :tprel_hi12:`, `lsl #12`): the value is in `[0, 2 ^ 24)`, and
its bits 23 to 12 are at bit 10. -/
theorem apply_hi12 {v : Int} {w : Nat} {bs : List UInt8} (hw : w < 2 ^ 32)
    (hf : field w 10 12 = 0) (h : RelocKind.tlsleAddTprelHi12.apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v / 4096) 12 <<< 10) ∧ 0 ≤ v / 4096 ∧ v / 4096 < 4096 := by
  simp only [RelocKind.apply] at h
  obtain ⟨-, h2, -, rfl⟩ := packField_word hw hf h
  have e : (v - v % 4096) / 4096 = v / 4096 := by omega
  simp only [Fits, Int.reducePow] at h2 ⊢
  rw [e] at h2 ⊢
  exact ⟨rfl, h2⟩

/-- `apply_lo12` for the `:lo12:` kind of a load or store of `2 ^ size` bytes
(`RelocKind.ldstLo12`). -/
theorem apply_ldstLo12 {size : Nat} (hs : size < 4) {v : Int} {w : Nat} {bs : List UInt8}
    (hw : w < 2 ^ 32) (hf : field w 10 12 = 0)
    (h : (RelocKind.ldstLo12 size).apply v (Elf.le 4 w) = .ok bs) :
    bs = Elf.le 4 (w ||| bitsOf (v % 4096 / 2 ^ size) 12 <<< 10) ∧ v % 4096 % 2 ^ size = 0 := by
  rcases size with _ | _ | _ | _ | size
  · exact apply_lo12 (.inr (.inl ⟨rfl, rfl⟩)) hw hf h
  · exact apply_lo12 (.inr (.inr (.inl ⟨rfl, rfl⟩))) hw hf h
  · exact apply_lo12 (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) hw hf h
  · exact apply_lo12 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) hw hf h
  · omega

/-! ## The values back -/

/-- A literal `adr`'s `immhi:immlo` (the encoder splits `x := bitsOf d 21` into `x / 4` and
`x % 4`), sign-extended: the displacement. -/
theorem adr_lit {d : Int} (h₁ : -2 ^ 20 ≤ d) (h₂ : d < 2 ^ 20) :
    sext (bitsOf d 21 / 4 * 4 + bitsOf d 21 % 4) 21 = d := by
  rw [Nat.div_add_mod']
  exact sext_bitsOf (by decide) h₁ h₂

/-- A literal `adrp`'s `immhi:immlo` (`x := bitsOf (d / 4096) 21`, split into `x / 4` and
`x % 4`), sign-extended and times 4096: the page displacement. -/
theorem page_lit {d : Int} (hm : d % 4096 = 0) (h₁ : -2 ^ 32 ≤ d) (h₂ : d < 2 ^ 32) :
    sext (bitsOf (d / 4096) 21 / 4 * 4 + bitsOf (d / 4096) 21 % 4) 21 * 4096 = d := by
  rw [Nat.div_add_mod']
  have := sext_bitsOf_mul (v := d) (n := 21) (s := 12) (by decide) (by simpa using hm)
    (by simp only [Int.reducePow, Nat.reduceSub]; omega)
    (by simp only [Int.reducePow, Nat.reduceSub]; omega)
  simpa using this

/-- `adr`'s `immhi:immlo`, sign-extended: the displacement. -/
theorem adr_hilo {v : Int} (h₁ : -2 ^ 20 ≤ v) (h₂ : v < 2 ^ 20) :
    sext (bitsOf (v / 4) 19 * 4 + bitsOf v 2) 21 = v := by
  have := bitsOf_hilo v 2 19
  simp only [Int.reducePow, Nat.reducePow, Nat.reduceAdd] at this
  rw [this]
  exact sext_bitsOf (by decide) h₁ h₂

/-- `adrp`'s `immhi:immlo`, sign-extended and times 4096: the page displacement. -/
theorem page_hilo {v : Int} (hm : v % 4096 = 0) (h₁ : -2 ^ 32 ≤ v) (h₂ : v < 2 ^ 32) :
    sext (bitsOf (v / 16384) 19 * 4 + bitsOf (v / 4096) 2) 21 * 4096 = v := by
  have e : v / 16384 = v / 4096 / 4 := by omega
  have := bitsOf_hilo (v / 4096) 2 19
  simp only [Int.reducePow, Nat.reducePow, Nat.reduceAdd] at this
  rw [e, this]
  have := sext_bitsOf_mul (v := v) (n := 21) (s := 12) (by decide) (by simpa using hm)
    (by simp only [Int.reducePow, Nat.reduceSub]; omega)
    (by simp only [Int.reducePow, Nat.reduceSub]; omega)
  simpa using this

/-- A `:lo12:` field times the access size: bits 11 to 0 of the value. -/
theorem lo12_mul {v : Int} {s : Nat} (hs : v % 4096 % 2 ^ s = 0) :
    (bitsOf (v % 4096 / 2 ^ s) 12 : Int) * 2 ^ s = v % 4096 := by
  have hp : (0 : Int) < 2 ^ s := Int.pow_pos (by decide)
  have h0 : 0 ≤ v % 4096 := Int.emod_nonneg v (by decide)
  have h1 : v % 4096 < 4096 := Int.emod_lt_of_pos v (by decide)
  have hq0 : 0 ≤ v % 4096 / 2 ^ s := Int.ediv_nonneg h0 (Int.le_of_lt hp)
  have hq1 : v % 4096 / 2 ^ s ≤ v % 4096 := Int.ediv_le_self _ h0
  rw [bitsOf_of_lt hq0 (by simp only [Int.reducePow]; omega)]
  exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hs)

/-- A kind that does not subtract the place: its value does not depend on it (normalisation
evaluates a `:lo12:` field at place 0, the fixup at the instruction). -/
theorem value_of_not_pcrel {k : RelocKind} (h : k.pcrel = false) (t p p' : Int) :
    k.value t p = k.value t p' := by
  cases k <;> simp_all [RelocKind.value, RelocKind.pcrel]

/-- A load or store's `:lo12:` kind, at any access size, is not PC-relative (so
`value_of_not_pcrel` moves its value from the place to 0). -/
theorem ldstLo12_pcrel (size : Nat) : (RelocKind.ldstLo12 size).pcrel = false := by
  unfold RelocKind.ldstLo12; split <;> rfl

/-- Bits 11 to 0 of a `:lo12:` kind's value are those of the target. -/
theorem value_lo12 {k : RelocKind} (h : k.pcrel = false) (t p : Int) :
    k.value t p % 4096 = t % 4096 := by
  have e : k.value t p = Int.bmod t (2 ^ 64) := by
    cases k <;> simp_all [RelocKind.value, RelocKind.pcrel]
  rw [e, AArch64Asm.bmod_emod_page]

/-! ## Normalisation under success -/

/-- For an instruction that encodes and resolves, `normalise` is `normaliseCore`. -/
theorem normalise_of_ok {S : SymMap} {pc : Int} {i : Instr}
    {f : Fragment RelocKind} {bs : List UInt8} (h : encode i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    normalise S pc i = normaliseCore S pc i := by
  simp [normalise, h, hr]

/-- An instruction the encoder gives as the fixed word `x`, which decodes to its normal form. -/
theorem inverse_word {f : Fragment RelocKind} {S : SymMap} {pc : Int}
    {bs : List UInt8} {i : Instr} {x : Nat} (he : encode i = .ok (word x)) (hx : x < 2 ^ 32)
    (hd : decodeNat x = some (normaliseCore S pc i)) (h : encode i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc i) := by
  rw [normalise_of_ok h hr]
  rw [he] at h
  rw [word_bytes h hr, decodeBytes_le hx, hd]

theorem fold_of_constOf {e : ConstExpr} {v : Int} (h : constOf e = .ok v) : fold e = imm v := by
  simp [fold, h]

theorem logicalConst_of_constOf {w : RegWidth} {e : ConstExpr} {v : Int}
    (h : constOf e = .ok v) : logicalConst w e = imm (bitsOf v (widthBits w)) := by
  simp [logicalConst, h]

/-- A constant field folds to its literal in `lo12Field` too (`add`'s immediate, an unsigned
offset): a constant is never `:lo12:`. -/
theorem lo12Field_of_constOf {S : SymMap} {k : RelocKind} {e : ConstExpr}
    {v : Int} (h : constOf e = .ok v) : lo12Field S k e = imm v := by
  cases e
  case lo12 e' =>
    simp [constOf, Value.ofConstExpr, lin] at h
  all_goals simp only [lo12Field]; exact fold_of_constOf h

/-- A literal target is the literal displacement it holds. -/
theorem relTarget_lit {e : ConstExpr} {d : Int} (h : relTarget e = .ok (.inl d)) : e = imm d := by
  unfold relTarget at h
  split at h
  · rename_i k; simp only [Except.ok.injEq, Sum.inl.injEq] at h; subst h; exact (imm_toInt k).symm
  · split at h <;> simp at h

theorem target_of_lit {S : SymMap} {pc : Int} {k : RelocKind} {e : ConstExpr}
    {d : Int} (h : relTarget e = .ok (.inl d)) : target S pc k e = imm d := by
  simp only [target, h]; exact relTarget_lit h

/-- A symbolic target defined at `x` is the relocation's value. -/
theorem target_of_sym {S : SymMap} {pc : Int} {k : RelocKind} {e : ConstExpr}
    {s : Kraken.Label} {a x : Int} (h : relTarget e = .ok (.inr (s, a))) (hL : S k s = some x) :
    target S pc k e = imm (k.value (x + a) pc) := by
  simp [target, h, hL]

/-- A modifier's page (`:got:s`, `:gottprel:s`, `:tlsdesc:s`) whose table entry is `x`. -/
theorem adrpTarget_mod {S : SymMap} {pc : Int} {m : SymModifier} {k : RelocKind}
    {s : Kraken.Label} {x : Int} (hm : RelocKind.modPage m = some k) (hx : S k s = some x) :
    adrpTarget S pc (.pg_hi21 (.sym m s)) = imm (k.value x pc) := by
  simp [adrpTarget, hm, hx]

/-- What `relTarget` accepts is a literal or `sym + k`: never an operator such as `:pg_hi21:`, nor
a modifier. -/
theorem relTarget_ok_cases {e : ConstExpr} {r : Int ⊕ (Kraken.Label × Int)}
    (h : relTarget e = .ok r) : (∀ e', e ≠ .pg_hi21 e') ∧ ∀ m s, e ≠ .sym m s := by
  constructor
  · intro x hx; subst hx; simp [relTarget, Value.ofConstExpr, lin] at h
  · intro m x hx; subst hx; simp [relTarget, Value.ofConstExpr, lin] at h

/-- `adrp`'s literal target (`.int64 k`, a page displacement) is unchanged. -/
theorem adrpTarget_of_lit {S : SymMap} {pc : Int} {e : ConstExpr} {d : Int}
    (h : relTarget e = .ok (.inl d)) : adrpTarget S pc e = imm d := by
  have hn := (relTarget_ok_cases h).1
  unfold adrpTarget
  split
  · exact absurd rfl (hn _)
  · exact absurd rfl (hn _)
  · exact target_of_lit h

/-- `adrp`'s symbolic target, bare (`sym + k`): `ADR_PREL_PG_HI21`'s value. -/
theorem adrpTarget_of_sym {S : SymMap} {pc : Int} {e : ConstExpr}
    {s : Kraken.Label} {a x : Int} (h : relTarget e = .ok (.inr (s, a)))
    (hL : S .adrPrelPgHi21 s = some x) :
    adrpTarget S pc e = imm (RelocKind.adrPrelPgHi21.value (x + a) pc) := by
  have hn := (relTarget_ok_cases h).1
  unfold adrpTarget
  split
  · exact absurd rfl (hn _)
  · exact absurd rfl (hn _)
  · exact target_of_sym h hL

/-- `adrp`'s symbolic target under `:pg_hi21:` (`:pg_hi21:(sym + k)`, not a modifier's page):
`ADR_PREL_PG_HI21`'s value. -/
theorem adrpTarget_pg_of_sym {S : SymMap} {pc : Int} {e : ConstExpr}
    {s : Kraken.Label} {a x : Int} (h : relTarget e = .ok (.inr (s, a)))
    (hL : S .adrPrelPgHi21 s = some x) :
    adrpTarget S pc (.pg_hi21 e) = imm (RelocKind.adrPrelPgHi21.value (x + a) pc) := by
  have hn := (relTarget_ok_cases h).2
  unfold adrpTarget
  split
  · rename_i m s' hs; cases hs; exact absurd rfl (hn m s')
  · rename_i e' hs; cases hs; exact target_of_sym h hL
  · rename_i hne; exact absurd rfl (hne e)

/-- A modifier's low 12 bits in a load (`:got_lo12:s`, `:gottprel_lo12:s`, `:tlsdesc_lo12:s`)
whose table entry is `x`. -/
theorem lo12Field_mod {S : SymMap} {k k' : RelocKind} {m : SymModifier} {s : Kraken.Label}
    {x : Int} (hm : RelocKind.modLd64 m = some k') (hx : S k' s = some x) :
    lo12Field S k (.lo12 (.sym m s)) = imm (k'.value x 0 % 4096) := by
  simp [lo12Field, hm, hx]

/-- A successful `symOf` is not of a modifier (`lin` refuses `.sym _ _`). -/
theorem symOf_ok_not_sym {o e : ConstExpr} {p : Kraken.Label × Int} (h : symOf o e = .ok p) :
    ∀ m l, e ≠ .sym m l := by
  intro m l hl; subst hl
  simp [symOf, Value.ofConstExpr, lin] at h

theorem lo12Field_sym {S : SymMap} {k : RelocKind} {e : ConstExpr}
    {s : Kraken.Label} {a x : Int} (h : symOf (.lo12 e) e = .ok (s, a))
    (hL : S k s = some x) : lo12Field S k (.lo12 e) = imm (k.value (x + a) 0 % 4096) := by
  have hn := symOf_ok_not_sym h
  unfold lo12Field
  split
  · rename_i m l hl; cases hl; exact absurd rfl (hn m l)
  · rename_i e' he; cases he; simp [h, hL]
  · rename_i hne; exact absurd rfl (hne e)

/-- A constant `add` immediate folds to its literal in `addImm` too: a constant is never
`:lo12:` or `:tprel_hi12:`. -/
theorem addImm_of_constOf {S : SymMap} {e : ConstExpr} {v : Int} (h : constOf e = .ok v) :
    addImm S e = imm v := by
  cases e
  case lo12 e' => simp [constOf, Value.ofConstExpr, lin] at h
  case hi12 e' => simp [constOf, Value.ofConstExpr, lin] at h
  all_goals simp only [addImm]; exact fold_of_constOf h

/-- An `add` immediate `:lo12:` operand of kind `k` (`addLo12`), whose target's entry is `x`. -/
theorem addImm_lo12 {S : SymMap} {e : ConstExpr} {k : RelocKind} {s : Kraken.Label} {a x : Int}
    (h : addLo12 (.lo12 e) e = .ok (k, s, a)) (hx : S k s = some x) :
    addImm S (.lo12 e) = imm (k.value (x + a) 0 % 4096) := by
  simp [addImm, h, hx]

/-- An `add` immediate `:tprel_hi12:(s + k)`, whose thread-pointer offset is `x`. -/
theorem addImm_hi12 {S : SymMap} {e : ConstExpr} {s : Kraken.Label} {a x : Int}
    (h : tprelOf (.hi12 e) e = .ok (s, a)) (hx : S .tlsleAddTprelHi12 s = some x) :
    addImm S (.hi12 e) = imm (RelocKind.tlsleAddTprelHi12.value (x + a) 0 / 4096) := by
  simp [addImm, h, hx]

/-- `addLo12`'s kinds are the unscaled `add` kinds, none PC-relative. -/
theorem addLo12_kind {o e : ConstExpr} {k : RelocKind} {s : Kraken.Label} {a : Int}
    (h : addLo12 o e = .ok (k, s, a)) :
    k = .addAbsLo12Nc ∨ k = .tlsleAddTprelLo12Nc ∨ k = .tlsdescAddLo12 := by
  unfold addLo12 at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · cases h; simp

theorem addLo12_pcrel {o e : ConstExpr} {k : RelocKind} {s : Kraken.Label} {a : Int}
    (h : addLo12 o e = .ok (k, s, a)) : k.pcrel = false := by
  rcases addLo12_kind h with rfl | rfl | rfl <;> rfl

/-! ## A PC-relative branch -/

/-- A successful `branchRel` of one of the four branch kinds (none via the GOT), resolved: the
word is `base` with the field `q`, and the normalised target is `q` sign-extended, times 4. A
literal displacement is the encoder's own check; a symbol's is `apply_branch`. -/
theorem branchRel_ok {mn : String} {base : Nat} {k : RelocKind} {lo n : Nat} {t : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (hk : k = .call26 ∧ lo = 0 ∧ n = 26 ∨ k = .jump26 ∧ lo = 0 ∧ n = 26 ∨
      k = .condbr19 ∧ lo = 5 ∧ n = 19 ∨ k = .tstbr14 ∧ lo = 5 ∧ n = 14)
    (hb : base < 2 ^ 32) (hf : field base lo n = 0)
    (h : branchRel mn base k lo n t = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    ∃ q, q < 2 ^ n ∧ bs = Elf.le 4 (base ||| q <<< lo) ∧
      target S pc k t = imm (sext q n * 4) := by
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
    obtain ⟨rfl, h4, h1, h2⟩ := apply_branch hk hb hf hap
    refine ⟨_, bitsOf_lt _ _, rfl, ?_⟩
    rw [target_of_sym hrt hx]
    rw [show sext (bitsOf (k.value (x + a) pc / 4) n) n * 4 = k.value (x + a) pc from
      sext_bitsOf_mul (s := 2) hn h4 h1 h2]

end AArch64Asm.Decode
