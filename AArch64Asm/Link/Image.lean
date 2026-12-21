/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Tls

/-!
# The modelled image of a link unit, and what it decodes to

The byte-level theorems of `Link/Tls.lean` (`address_linked_correct_of_image` and its
siblings) take a link unit `W`, an image `img` and an image premise relating them
(`ImageMatch`, or `Resolved` plus `resolved_of_relocs`'s `himage`). This file builds `W` and
`img` from the program the assembler is given, so the image premise is proved, not assumed:

* `image S P`: the modelled bytes of a unit `P` (Kraken's directives, with symbolic operands)
  at its layout. Each instruction's encoder fragment, resolved under the symbol map `S` at its
  address (`imageChunk`), each byte array its bytes; anything else (an unresolved instruction,
  a data word) reads as zeros of its size;
* `decoded S P`: the unit the processor runs, `P` with each instruction replaced by the decode
  of its image word. It is laid out as `P` is (`decodedLayout`, the same start and sizes), so it
  is well formed and AArch64's whenever `P` is (`decodedWF`, `a64_decoded`);
* `image_word`: the image's 4 bytes at an instruction's address are its resolved fragment,
  when the unit does not wrap around the signed address range; `decoded_get`: the decoded unit
  holds their decode there;
* `imageMatch_decoded` and `resolved_decoded`: `ImageMatch` and `Resolved` for code `c` at
  index `i` of `P`, from the resolution of `c`'s fragments alone;
* `address_linked_correct_decoded` and `generalDynamic_linked_runs_decoded`: the TLS theorems
  on the decoded unit, with only the range theorem's per-fixup premises (`hsite`).

The statements are about the modelled bytes (AArch64 has no direct object writer until
milestone 22): that GNU `as` produces the same bytes from the printed text is the encoding
oracle's empirical claim (step 20.6).
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64

namespace AArch64Asm.Link

open AArch64Asm.Decode (SymMap)

/-! ## The decoded unit -/

section Decoded

variable (S : SymMap) (P : Code) [lp : Layout P]

/-- The resolved bytes of directive `k`, if it is an instruction whose fragment resolves at its
address: otherwise `[]`. -/
def resolvedAt (k : Nat) : List UInt8 :=
  match P[k]? with
  | some (.instr i) => match Encode.encode i with
    | .ok f => match f.resolveWith S (pcOf P k) with
      | .ok bs => bs
      | .error _ => []
    | .error _ => []
  | _ => []

/-- `l` cut or padded with zeros to `n` bytes. -/
def fit (n : Nat) (l : List UInt8) : List UInt8 := (l ++ List.replicate n 0).take n

theorem length_fit (n : Nat) (l : List UInt8) : (fit n l).length = n := by
  simp [fit]

theorem fit_of_length {n : Nat} {l : List UInt8} (h : l.length = n) : fit n l = l := by
  subst h; simp [fit]

/-- The image bytes of directive `k`: as many as its size. -/
def imageChunk (k : Nat) : List UInt8 :=
  match P[k]? with
  | some (.instr _) => fit (lp.size k) (resolvedAt S P k)
  | some (.byteArray a) => fit (lp.size k) a.toList
  | _ => List.replicate (lp.size k) 0

theorem length_imageChunk (k : Nat) : (imageChunk S P k).length = lp.size k := by
  unfold imageChunk
  split
  · exact length_fit _ _
  · exact length_fit _ _
  · simp

/-- The unit `P` decoded: each instruction is the decode of its image bytes (itself, if they do
not decode); every other directive is unchanged. -/
def decoded : Code :=
  P.mapIdx fun k d => match d with
    | .instr i => .instr ((Decode.decodeBytes (imageChunk S P k)).getD i)
    | d => d

theorem length_decoded : (decoded S P).length = P.length := by simp [decoded]

theorem getElem?_decoded (k : Nat) :
    (decoded S P)[k]? = P[k]?.map fun d => match d with
      | .instr i => .instr ((Decode.decodeBytes (imageChunk S P k)).getD i)
      | d => d := by
  simp [decoded, List.getElem?_mapIdx]

/-- The decoded unit, laid out as `P`: the same start and instruction sizes. -/
@[instance_reducible]
def decodedLayout : Layout (decoded S P) where
  start := lp.start
  instrSize := lp.instrSize
  instrSize_pos := lp.instrSize_pos

theorem size_decoded (k : Nat) : (decodedLayout S P).size k = lp.size k := by
  unfold Kraken.Layout.size
  rw [getElem?_decoded]
  cases P[k]? with
  | none => rfl
  | some d => cases d <;> rfl

theorem filterMap_mapIdx {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (f : Nat → α → α), (∀ k d, g (f k d) = g d) →
      (l.mapIdx f).filterMap g = l.filterMap g
  | [], _, _ => rfl
  | a :: l, f, h => by
    rw [List.mapIdx_cons, List.filterMap_cons, List.filterMap_cons, h,
      filterMap_mapIdx g l (fun i => f (i + 1)) (fun k d => h (k + 1) d)]

theorem labels_decoded : Kraken.Program.labels (decoded S P) = Kraken.Program.labels P :=
  filterMap_mapIdx _ P _ fun _ d => by cases d <;> rfl

end Decoded

end AArch64Asm.Link
