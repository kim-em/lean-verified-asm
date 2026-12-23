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
  wherever the unit starts (the image indexes by the address's offset modulo `2 ^ 64`, so a
  unit placed across the signed boundary is covered); `decoded_get`: the decoded unit holds
  their decode there;
* `himage_decoded`: `resolved_of_relocs`'s image premise, for code `c` at index `i` of `P`, in
  the decoded unit; `imageMatch_decoded`: `ImageMatch` there, from `Resolved`;
  `tls_imageMatch_decoded`: `ImageMatch` for TLS words from the range premises alone;
* `address_linked_correct_decoded` and `generalDynamic_linked_runs_decoded`: the TLS theorems
  on the decoded unit, with only the range theorem's per-fixup premises (`hsite`, the link's
  `ld` check, which `CheckedProgram.relocs_ok` also takes) at the code's places in `P`;
* `ImageMatch.of_agree`: the match moved to another image that agrees with the modelled one
  at the code's words (**linked-word agreement**).

**Scope: the modelled link.** `image S P` and `decoded S P` are the unit as the link model
(`LinkModel`, through its symbol map `S`) would link it, unrelaxed: each instruction's fragment
resolution is attempted in place, at its own address. Resolution can fail (a symbol `S` does not
map, a value out of range): the instruction's bytes are then zeros of its layout size
(`resolvedAt`, `fit`). For a 4-byte instruction (as `A64Layout` has) they decode to `udf #0`;
for any other size they do not decode, and `decoded` keeps the symbolic instruction. Only the
matched words are guaranteed resolved: the theorems' per-fixup premises (`hsite`) give it for
the access's words, and nothing here says it of the rest of the unit. Nor are these units GNU
`ld`'s output, and the theorems on them say nothing about that output. `ld` can rewrite the TLS
sequences, even with `--no-relax` (docs/ASM-aarch64.md, "Thread-local access": initial-exec past
`2 ^ 32` in an executable, a descriptor beside another input's initial-exec access in a shared
library), and the checker sees one unit only. That the model agrees with `ld`'s output is a
separate boundary, which no theorem crosses (PLAN.md, "Proofs": ELF loading, which a
machine-state triple does not give, is covered by the link model's assumptions and by tests).
The tests there are independent oracles, not checks of agreement with `image`: the TLS harness
compares each accessor's words in `ld`'s output with words it computes itself from the Arm ARM
and the TLS ABI, kept, or relaxed as its fixture matrix's executables relax them
(`tests/aarch64/tls/check_tls.py link`), and the link oracle runs the other links
(`tests/aarch64/link-oracle.sh`). A statement about an ELF image keeps the agreement as a
premise (linked-word agreement): `ImageMatch.of_agree` here, and `address_linked_correct_agree`
and `generalDynamic_linked_runs_agree` in `Link/Checked.lean`; `address_linked_correct_of_image`
and `generalDynamic_linked_runs_of_image` (20.12) take the same fact as `ImageMatch` against the
image's own bytes.

The statements are about the modelled bytes (AArch64 has no direct object writer until
milestone 22): that GNU `as` produces the same bytes from the printed text is the encoding
oracle's empirical claim (step 20.6).
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Link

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

theorem map_size_decoded :
    (@Kraken.Program.toExecutable _ _ (decoded S P) (decodedLayout S P)).program.map (·.size) =
      P.toExecutable.program.map (·.size) := by
  apply List.ext_getElem? ; intro i
  simp only [Kraken.Layout.apply, List.getElem?_map, List.getElem?_mapIdx]
  rcases Nat.lt_or_ge i P.length with h | h
  · simp [List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem (show i < (decoded S P).length by rw [length_decoded]; exact h),
      size_decoded]
  · simp [List.getElem?_eq_none h,
      List.getElem?_eq_none (show (decoded S P).length ≤ i by rw [length_decoded]; exact h)]

/-- The decoded unit's directives are at `P`'s addresses. -/
theorem addrOf_decoded (k : Nat) :
    (@Kraken.Program.toExecutable _ _ (decoded S P) (decodedLayout S P)).addrOf k =
      P.toExecutable.addrOf k := by
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
  rw [List.map_take, List.map_take, map_size_decoded]
  rfl

theorem pcOf_decoded (k : Nat) :
    @pcOf (decoded S P) (decodedLayout S P) k = pcOf P k := by
  simp only [pcOf, addrOf_decoded]

/-- The decoded unit is well formed when `P` is. -/
@[instance_reducible]
def decodedWF (S : SymMap) (P : Code) [l : WellFormedLayout P] :
    WellFormedLayout (decoded S P) where
  toLayout := decodedLayout S P
  no_overflow := by
    have h := l.no_overflow
    rw [← Kraken.Program.map_size_toExecutable_eq] at h ⊢
    rw [map_size_decoded]; exact h
  unique_labels := (labels_decoded S P).symm ▸ l.unique_labels

/-- An instruction of the decoded unit is one of `P`'s. -/
theorem instr_of_decoded {k : Nat} {ins : Instr} (h : (decoded S P)[k]? = some (.instr ins)) :
    ∃ i, P[k]? = some (.instr i) := by
  rw [getElem?_decoded] at h
  cases hk : P[k]? with
  | none => rw [hk] at h; cases h
  | some d =>
    rw [hk] at h
    cases d <;> simp at h
    exact ⟨_, rfl⟩

/-- The decoded unit is laid out as AArch64 wants when `P` is. -/
theorem a64_decoded (h4 : A64Layout P) :
    @A64Layout (decoded S P) (decodedLayout S P) := by
  refine ⟨fun k ins hk => ?_, fun k ins hk => ?_⟩
  · obtain ⟨i, hi⟩ := instr_of_decoded S P hk
    exact h4.1 k i hi
  · obtain ⟨i, hi⟩ := instr_of_decoded S P hk
    rw [addrOf_decoded]
    exact h4.2 k i hi

/-- **The decoded unit holds the decode of a resolved instruction**: where `P` has a 4-byte
instruction whose fragment resolves at its address to `bs`, the decoded unit has `bs`'s
decode. -/
theorem decoded_get {k : Nat} {d : Instr} {frag : VerifiedAsm.Encode.Fragment Encode.RelocKind}
    {bs : List UInt8} (hk : P[k]? = some (.instr d)) (h4 : lp.instrSize k = 4)
    (he : Encode.encode d = .ok frag) (hr : frag.resolveWith S (pcOf P k) = .ok bs) :
    ∃ d', Decode.decodeBytes bs = some d' ∧ (decoded S P)[k]? = some (.instr d') := by
  have hd := Decode.Inverse.encode_resolveWith_decode he hr
  have hl : bs.length = 4 := by
    unfold Decode.decodeBytes at hd
    split at hd
    · assumption
    · cases hd
  refine ⟨_, hd, ?_⟩
  have hc : imageChunk S P k = bs := by
    simp only [imageChunk, hk, resolvedAt, he, hr]
    rw [show lp.size k = 4 by simp [Kraken.Layout.size, hk, h4]]
    exact fit_of_length hl
  rw [getElem?_decoded, hk]
  simp only [Option.map_some, hc, hd, Option.getD_some]

/-- **`himage` by construction**: code `c` at index `i` of `P`, in `P`'s 4-byte instructions,
meets `resolved_of_relocs`'s image premise in the decoded unit, for every resolution. -/
theorem himage_decoded (h4 : A64Sized P) {i : Nat} {c : Code}
    (hc : ∀ j (hj : j < c.length), P[i + j]? = some c[j]) :
    ∀ j (hj : j < c.length) d frag bs, c[j] = .instr d → Encode.encode d = .ok frag →
      frag.resolveWith S (@pcOf (decoded S P) (decodedLayout S P) (i + j)) = .ok bs →
      ∃ d', Decode.decodeBytes bs = some d' ∧ (decoded S P)[i + j]? = some (.instr d') := by
  intro j hj d frag bs hcj he hr
  have hk : P[i + j]? = some (.instr d) := by rw [hc j hj, hcj]
  rw [pcOf_decoded] at hr
  exact decoded_get S P hk (h4 _ _ hk) he hr

end Decoded

/-! ## The image's bytes -/

section Bytes

/-- The chunks `f n, f (n + 1), …, f (n + m - 1)`, concatenated. -/
def chunks {α : Type} (f : Nat → List α) : Nat → Nat → List α
  | _, 0 => []
  | n, m + 1 => f n ++ chunks f (n + 1) m

/-- The total length of `f n, …, f (n + k - 1)`. -/
def lenBefore {α : Type} (f : Nat → List α) : Nat → Nat → Nat
  | _, 0 => 0
  | n, k + 1 => (f n).length + lenBefore f (n + 1) k

theorem drop_chunks {α : Type} (f : Nat → List α) :
    ∀ (k n m : Nat), k < m →
      (chunks f n m).drop (lenBefore f n k) = f (n + k) ++ chunks f (n + k + 1) (m - k - 1)
  | 0, n, m + 1, _ => by simp [chunks, lenBefore]
  | k + 1, n, m + 1, h => by
    simp only [chunks, lenBefore]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, drop_chunks f k (n + 1) m (by omega)]
    rw [show n + 1 + k = n + (k + 1) by omega, show m + 1 - (k + 1) - 1 = m - k - 1 by omega]

theorem lenBefore_succ {α : Type} (f : Nat → List α) :
    ∀ (n k : Nat), lenBefore f n (k + 1) = lenBefore f n k + (f (n + k)).length
  | n, 0 => by simp [lenBefore]
  | n, k + 1 => by
    rw [lenBefore, lenBefore_succ f (n + 1) k, lenBefore]
    rw [show n + 1 + k = n + (k + 1) by omega]; omega

variable (S : SymMap) (P : Code) [lp : Layout P]

/-- **The modelled bytes of the unit**, from its start: each directive's `imageChunk`, in
order. -/
def imageBytes : List UInt8 := chunks (imageChunk S P) 0 P.length

/-- **The modelled image**: the byte at address `x` is the unit's byte at `x` minus its start,
the difference taken modulo `2 ^ 64` (zero outside the unit). Addresses are 64-bit and wrap,
as the layout's do (`Executable.addrOf` adds in `Int64`): a unit placed across the signed
boundary has its bytes at the wrapped addresses, and a well-formed unit (`no_overflow`: fewer
than `2 ^ 64` bytes) has each byte at exactly one address modulo `2 ^ 64`. -/
def image (x : Int) : UInt8 :=
  (imageBytes S P)[((x - lp.start.toInt) % 2 ^ 64).toNat]?.getD 0

theorem sizeBefore_eq_lenBefore :
    ∀ k ≤ P.length, P.toExecutable.sizeBefore k = lenBefore (imageChunk S P) 0 k
  | 0, _ => by simp [Kraken.Executable.sizeBefore, lenBefore]
  | k + 1, h => by
    have hk : k < P.length := by omega
    rw [Kraken.Executable.sizeBefore_succ (List.toExecutable P) (c := ⟨P[k], lp.size k⟩)
      (by simp [Kraken.Layout.apply, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]),
      sizeBefore_eq_lenBefore k (by omega), lenBefore_succ, length_imageChunk, Nat.zero_add]

/-- The unit's size is its directives' offset past the last one. -/
theorem size_eq_sizeBefore : Kraken.Program.size P = P.toExecutable.sizeBefore P.length := by
  rw [← Kraken.Program.map_size_toExecutable_eq]
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [List.take_of_length_le (by simp)]

/-- **The image's index of an address in a directive**: byte `t` of directive `k` is at index
its offset plus `t`, for any start, as long as the unit has fewer than `2 ^ 64` bytes. -/
theorem image_index (hsize : Kraken.Program.size P < 2 ^ 64) {k t : Nat} (hk : k < P.length)
    (ht : t < lp.size k) :
    ((pcOf P k + t - lp.start.toInt) % 2 ^ 64).toNat = P.toExecutable.sizeBefore k + t := by
  have hend : P.toExecutable.sizeBefore k + lp.size k ≤ Kraken.Program.size P := by
    rw [size_eq_sizeBefore]
    have hm := P.toExecutable.sizeBefore_mono (Nat.succ_le_of_lt hk)
    rw [Kraken.Executable.sizeBefore_succ (List.toExecutable P) (c := ⟨P[k], lp.size k⟩)
      (by simp [Kraken.Layout.apply, List.getElem?_mapIdx, List.getElem?_eq_getElem hk])] at hm
    exact hm
  have hs : P.toExecutable.startAddr = lp.start := rfl
  simp only [pcOf, Kraken.Executable.addrOf, Int64.toInt_add, Int64.toInt_ofNat', hs]
  generalize lp.start.toInt = a
  generalize hn : P.toExecutable.sizeBefore k = n at hend ⊢
  rw [Int.bmod_def, Int.bmod_def]
  simp only [Int64.size]
  split <;> split <;> omega

/-- **The image's word at an instruction** is its resolved fragment: where `P` has a 4-byte
instruction whose fragment resolves at its address to `bs`, `imageWord (image S P)` there is
`bs`. For any start: the image indexes by the address's offset modulo `2 ^ 64`. -/
theorem image_word (hsize : Kraken.Program.size P < 2 ^ 64)
    {k : Nat} {d : Instr} {frag : VerifiedAsm.Encode.Fragment Encode.RelocKind}
    {bs : List UInt8} (hk : P[k]? = some (.instr d)) (h4 : lp.instrSize k = 4)
    (he : Encode.encode d = .ok frag) (hr : frag.resolveWith S (pcOf P k) = .ok bs) :
    imageWord (image S P) (pcOf P k) = bs := by
  have hkl : k < P.length := (List.getElem?_eq_some_iff.mp hk).1
  have hd := Decode.Inverse.encode_resolveWith_decode he hr
  have hl : bs.length = 4 := by
    unfold Decode.decodeBytes at hd
    split at hd
    · assumption
    · cases hd
  have hsz : lp.size k = 4 := by simp [Kraken.Layout.size, hk, h4]
  have hc : imageChunk S P k = bs := by
    simp only [imageChunk, hk, resolvedAt, he, hr]
    rw [hsz]
    exact fit_of_length hl
  have hdrop := drop_chunks (imageChunk S P) k 0 P.length hkl
  rw [Nat.zero_add, hc, ← sizeBefore_eq_lenBefore S P k (by omega)] at hdrop
  have hb : ∀ t : Nat, t < 4 → image S P (pcOf P k + t) = bs[t]! := by
    intro t ht
    have hget : (imageBytes S P)[P.toExecutable.sizeBefore k + t]? = bs[t]? := by
      rw [← List.getElem?_drop, imageBytes, hdrop, List.getElem?_append_left (by omega)]
    simp only [image]
    rw [image_index P hsize hkl (by omega), hget]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  match bs, hl with
  | [b0, b1, b2, b3], _ =>
    have h0 : image S P (pcOf P k) = b0 := by simpa using hb 0 (by omega)
    have h1 : image S P (pcOf P k + 1) = b1 := by simpa using hb 1 (by omega)
    have h2 : image S P (pcOf P k + 2) = b2 := by simpa using hb 2 (by omega)
    have h3 : image S P (pcOf P k + 3) = b3 := by simpa using hb 3 (by omega)
    simp only [imageWord, h0, h1, h2, h3]

/-- **The image-byte match on the decoded unit**: where the decoded unit holds `c` at `i`
resolved (`Resolved`), and `P`'s instructions are 4 bytes and it has fewer than `2 ^ 64` bytes
(`hsize`, as a well-formed layout has; wherever it starts), the modelled image matches it
(`ImageMatch`): each fragment's resolution is the image's word at its place. -/
theorem imageMatch_decoded (h4 : A64Sized P) (hsize : Kraken.Program.size P < 2 ^ 64)
    {i : Nat} {c : Code} (hc : ∀ j (hj : j < c.length), P[i + j]? = some c[j])
    (hW : @Resolved S (decoded S P) (decodedLayout S P) i c) :
    @ImageMatch S (image S P) (decoded S P) (decodedLayout S P) i c := by
  intro j hj
  obtain ⟨d, frag, bs, hcj, he, hr, d', hd, hw⟩ := hW j hj
  have hk : P[i + j]? = some (.instr d) := by rw [hc j hj, hcj]
  have hr' : frag.resolveWith S (pcOf P (i + j)) = .ok bs := by
    rw [← pcOf_decoded S P]; exact hr
  have himg := image_word S P hsize hk (h4 _ _ hk) he hr'
  refine ⟨d, frag, hcj, he, ?_, d', ?_, hw⟩
  · rw [pcOf_decoded, himg]; exact hr'
  · rw [pcOf_decoded, himg]; exact hd

/-- **The image-byte match on another image, by linked-word agreement**: an image `img` (the
linked output's bytes, say) that agrees with `img₀` at the words of `c` (`hagree`), on a unit
`W` that holds `c` from its own index `w` at the addresses where `W₀` holds it from `i`
(`hpc`: related by address, not by index, so `W` may split or merge directives elsewhere) and
holds the decode of `img`'s words there (`hW`), has `W₀`'s match. -/
theorem ImageMatch.of_agree {S : SymMap} {img₀ img : Int → UInt8} {W₀ W : Code}
    {l₀ : Layout W₀} [Layout W] {i w : Nat} {c : Code} (h : ImageMatch S img₀ W₀ i c)
    (hpc : ∀ j < c.length, pcOf W (w + j) = pcOf W₀ (i + j))
    (hagree : ∀ j < c.length,
      imageWord img (pcOf W (w + j)) = imageWord img₀ (pcOf W (w + j)))
    (hW : ∀ j < c.length, ∀ d',
      Decode.decodeBytes (imageWord img (pcOf W (w + j))) = some d' →
      W[w + j]? = some (.instr d')) :
    ImageMatch S img W w c := by
  intro j hj
  obtain ⟨d, frag, hcj, he, hr, d', hd, -⟩ := h j hj
  rw [← hpc j hj, ← hagree j hj] at hr hd
  exact ⟨d, frag, hcj, he, hr, d', hd, hW j hj d' hd⟩

end Bytes

/-! ## The TLS theorems on the decoded unit -/

section TlsDecoded

/-- **The TLS image-byte match by construction**: code `c` of TLS words (`TlsWordAt`) at
index `i` of `P`, each fixup meeting the range theorem's premises at its place (`hsite`), is
matched by the modelled image in the decoded unit (`ImageMatch`, the premise of
`address_linked_correct_of_image` and `generalDynamic_linked_runs_of_image`), wherever `P`
starts. The modelled image, not `ld`'s: `ImageMatch.of_agree` moves it to an image that agrees
with it at `c`'s words. -/
theorem tls_imageMatch_decoded (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (P : Code)
    [lw : WellFormedLayout P] (h4 : A64Sized P) (i : Nat) (c : Code)
    (hshape : ∀ j (hj : j < c.length), TlsWordAt c[j])
    (hc : ∀ j (hj : j < c.length), P[i + j]? = some c[j])
    (hsite : ∀ j (hj : j < c.length) d frag, c[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend (pcOf P (i + j) + f.offset) f.kind f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (pcOf P (i + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0) :
    @ImageMatch (M.symMap L G) (image (M.symMap L G) P) (decoded (M.symMap L G) P)
      (decodedLayout (M.symMap L G) P) i c := by
  letI := decodedLayout (M.symMap L G) P
  apply imageMatch_decoded _ P h4 lw.no_overflow hc
  apply resolved_of_relocs M L G null T _ i c hshape
  · intro j hj d frag hcj he f hf
    have h := hsite j hj d frag hcj he f hf
    rw [pcOf_decoded]; exact h
  · intro j hj d frag bs hcj he hr
    rw [pcOf_decoded] at hr
    exact decoded_get _ P (by rw [hc j hj, hcj]) (h4 _ _ (by rw [hc j hj, hcj])) he hr

variable [PACFunction]

/-- **`Tls.address`, static models, on the decoded unit**: `address_linked_correct_of_relocs`
with the unit the decode of the access's own unit `P` (`decoded`), so the image premise holds
by construction. What is left are the range theorem's per-fixup premises (`hsite`, the link's
`ld` check) at the code's places in `P`. This is the modelled link (see the module
documentation, "Scope"): it does not say that `ld`'s output holds these words. -/
theorem address_linked_correct_decoded (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (P : Code) [WellFormedLayout P]
    (h4 : A64Layout P) (i : Nat)
    (hc : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).seq.prog.length),
      P[i + j]? = some (Tls.access cm syms sym dst tmp iePic).seq.prog[j])
    (hsite : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).seq.prog.length) d frag,
      (Tls.access cm syms sym dst tmp iePic).seq.prog[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend (pcOf P (i + j) + f.offset) f.kind f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (pcOf P (i + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    letI := decodedWF (M.symMap L G) P
    Step.Run R (decoded (M.symMap L G) P) (fun st =>
        StaticPost M th sym a.result 0
          (P.toExecutable.addrOf i + Int64.ofNat (4 * a.seq.prog.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, P.toExecutable.addrOf i⟩ := by
  intro a
  letI := decodedWF (M.symMap L G) P
  have h := address_linked_correct_of_relocs M cm syms sym dst tmp iePic hm L G null T
    (decoded (M.symMap L G) P) (a64_decoded _ P h4) i
    (fun j hj d frag hcj he f hf => by
      have h := hsite j hj d frag hcj he f hf
      have e : @pcOf (decoded (M.symMap L G) P) (decodedWF (M.symMap L G) P).toLayout (i + j) =
          pcOf P (i + j) := pcOf_decoded _ P _
      rw [e]; exact h)
    (himage_decoded _ P h4.1 hc) R lv A th s hs hg
  have e : (List.toExecutable (decoded (M.symMap L G) P)).addrOf i = P.toExecutable.addrOf i :=
    addrOf_decoded _ P i
  rw [e] at h
  exact h

/-- **The descriptor call, on the decoded unit**: `generalDynamic_linked_runs_of_relocs` with
the image premise by construction, as in `address_linked_correct_decoded`. The modelled link
only: `ld` may relax the descriptor (its `add` and `blr` to `nop`s), which the decoded unit does
not model. -/
theorem generalDynamic_linked_runs_decoded (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (sym : Kraken.Label) (dst : XReg) (P : Code) [WellFormedLayout P] (h4 : A64Layout P)
    (i : Nat)
    (hc : ∀ j (hj : j < (Emit.descriptorSeq sym dst).prog.length),
      P[i + j]? = some (Emit.descriptorSeq sym dst).prog[j])
    (hsite : ∀ j (hj : j < (Emit.descriptorSeq sym dst).prog.length) d frag,
      (Emit.descriptorSeq sym dst).prog[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend (pcOf P (i + j) + f.offset) f.kind f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (pcOf P (i + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := P.toExecutable.addrOf i + 16
    letI := decodedWF (M.symMap L G) P
    Step.Run R (decoded (M.symMap L G) P) (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R (decoded (M.symMap L G) P) (fun st' =>
              st'.pc = P.toExecutable.addrOf i + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, P.toExecutable.addrOf i⟩ := by
  intro ret
  letI := decodedWF (M.symMap L G) P
  have h := generalDynamic_linked_runs_of_relocs M L G null T sym dst
    (decoded (M.symMap L G) P) (a64_decoded _ P h4) i
    (fun j hj d frag hcj he f hf => by
      have h := hsite j hj d frag hcj he f hf
      have e : @pcOf (decoded (M.symMap L G) P) (decodedWF (M.symMap L G) P).toLayout (i + j) =
          pcOf P (i + j) := pcOf_decoded _ P _
      rw [e]; exact h)
    (himage_decoded _ P h4.1 hc) R th fn arg n R' Lp s hd hs
  have e : (List.toExecutable (decoded (M.symMap L G) P)).addrOf i = P.toExecutable.addrOf i :=
    addrOf_decoded _ P i
  rw [e] at h
  exact h

end TlsDecoded

end AArch64Asm.Link
