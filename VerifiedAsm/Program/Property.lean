/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# The GNU property note

A `.note.gnu.property` section holds one `NT_GNU_PROPERTY_TYPE_0` note owned by `"GNU"`, whose
descriptor is an array of program properties (gABI, *Program Property*; for ELF64 each
property's data is padded to 8 bytes). The libraries declare one property, the architecture's
`*_FEATURE_1_AND` bit mask: `GNU_PROPERTY_X86_FEATURE_1_AND` (`0xc0000002`: IBT bit 0, SHSTK bit
1; the x86-64 psABI) or `GNU_PROPERTY_AARCH64_FEATURE_1_AND` (`0xc0000000`: BTI bit 0, PAC bit
1, GCS bit 2; AAELF64). Its `pr_datasz` is 4, so the note is 32 bytes, little-endian words:

| offset | field | value |
|---|---|---|
| 0 | `n_namesz` | 4 |
| 4 | `n_descsz` | 16: `pr_type`, `pr_datasz`, the 4-byte `pr_data` and 4 bytes of padding |
| 8 | `n_type` | 5 (`NT_GNU_PROPERTY_TYPE_0`) |
| 12 | name | `"GNU\0"` |
| 16 | `pr_type` | the property's type |
| 20 | `pr_datasz` | 4 |
| 24 | `pr_data` | the feature mask |
| 28 | padding | 0 |

`Property.payload` is those bytes. Every printer (`Arch.featureAndNote`) and every object
writer (`VerifiedAsm.Elf.propertyNote`) starts from it, so the note's text and its bytes are
one definition. `words32` reads bytes back as little-endian words, the form `.4byte` writes
(`words32_le32`, `payload_words`).
-/

@[expose] public section

namespace VerifiedAsm

/-- One GNU `*_FEATURE_1_AND` program property: its processor-specific type (`pr_type`) and its
4-byte feature mask (`pr_data`). -/
structure Property where
  prType : UInt32
  mask : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace Property

/-- The little-endian bytes of a 32-bit word. -/
def le32 (w : UInt32) : List UInt8 :=
  [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536),
    UInt8.ofNat (w.toNat / 16777216)]

/-- The 32-bit word whose little-endian bytes are `a`, `b`, `c`, `d`. -/
def word32 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)

/-- Bytes as little-endian 32-bit words, four at a time (a partial word at the end is
dropped). -/
def words32 : List UInt8 → List UInt32
  | a :: b :: c :: d :: rest => word32 a b c d :: words32 rest
  | _ => []

/-- `"GNU\0"` as a little-endian word. -/
def gnuName : UInt32 := 0x00554e47

/-- **The note's bytes** (see the module documentation). -/
def payload (p : Property) : List UInt8 :=
  le32 4 ++ le32 16 ++ le32 5 ++ [0x47, 0x4e, 0x55, 0] ++ le32 p.prType ++ le32 4 ++
    le32 p.mask ++ le32 0

theorem le32_length (w : UInt32) : (le32 w).length = 4 := rfl

/-- The note is 32 bytes. -/
theorem payload_length (p : Property) : p.payload.length = 32 := rfl

theorem le32_word32 (a b c d : UInt8) : le32 (word32 a b c d) = [a, b, c, d] := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  have hw : (word32 a b c d).toNat =
      a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat := by
    simp only [word32, UInt32.toNat_ofNat']; omega
  simp only [le32, hw, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega

theorem word32_le32 (w : UInt32) :
    word32 (UInt8.ofNat w.toNat) (UInt8.ofNat (w.toNat / 256)) (UInt8.ofNat (w.toNat / 65536))
      (UInt8.ofNat (w.toNat / 16777216)) = w := by
  have hw := w.toNat_lt
  apply UInt32.toNat_inj.mp
  simp only [word32, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

/-- **Reading bytes as words and writing the words back is the identity**, for a whole number
of words. -/
theorem words32_le32 : ∀ (bs : List UInt8), bs.length % 4 = 0 → (words32 bs).flatMap le32 = bs
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h => by simp at h
  | a :: b :: c :: d :: rest, h => by
    simp only [List.length_cons] at h
    simp only [words32, List.flatMap_cons, le32_word32, words32_le32 rest (by omega)]
    rfl

theorem words32_length : ∀ (bs : List UInt8), (words32 bs).length = bs.length / 4
  | [] | [_] | [_, _] | [_, _, _] => by simp [words32]
  | _ :: _ :: _ :: _ :: rest => by
    simp only [words32, List.length_cons, words32_length rest]; omega

theorem words32_append_le32 (w : UInt32) (bs : List UInt8) :
    words32 (le32 w ++ bs) = w :: words32 bs := by
  simp only [le32, List.cons_append, List.nil_append, words32, word32_le32]

/-- **The note's words**: the payload read as little-endian words. -/
theorem payload_words (p : Property) :
    words32 p.payload = [4, 16, 5, gnuName, p.prType, 4, p.mask, 0] := by
  have gnu : ([0x47, 0x4e, 0x55, 0] : List UInt8) = le32 gnuName := by decide
  simp only [payload, gnu, List.append_assoc, words32_append_le32]
  rfl

end Property

/-- How an architecture declares its `*_FEATURE_1_AND` property (`Arch.featureAndNote`): the
property's type, and the lines of the `.note.gnu.property` note holding a property of that type
(its section directive included), which assemble to `Property.payload`. -/
structure FeatureAndNote where
  prType : UInt32
  print : Property → List String

end VerifiedAsm
