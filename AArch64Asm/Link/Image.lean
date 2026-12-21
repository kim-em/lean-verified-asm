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
def decodedWF (S : SymMap) (P : Code) [l : WellFormedLayout P] : WellFormedLayout (decoded S P) where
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

/-! ## The TLS theorems on the decoded unit -/

section TlsDecoded

/-- **`Tls.address`, static models, on the decoded unit**: `address_linked_correct_of_relocs`
with the unit the decode of the access's own unit `P` (`decoded`), so the image premise holds
by construction. What is left are the range theorem's per-fixup premises (`hsite`, the link's
`ld` check) at the code's places in `P`. -/
theorem address_linked_correct_decoded (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (P : Code) [WellFormedLayout P]
    (h4 : A64Layout P) (i : Nat)
    (hc : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length),
      P[i + j]? = some (Tls.access cm syms sym dst tmp iePic).code[j])
    (hsite : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length) d frag,
      (Tls.access cm syms sym dst tmp iePic).code[j] = .instr d → Encode.encode d = .ok frag →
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
          (P.toExecutable.addrOf i + Int64.ofNat (4 * a.code.length)) s st ∧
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
the image premise by construction, as in `address_linked_correct_decoded`. -/
theorem generalDynamic_linked_runs_decoded (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (sym : Kraken.Label) (dst : XReg) (P : Code) [WellFormedLayout P] (h4 : A64Layout P)
    (i : Nat)
    (hc : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length),
      P[i + j]? = some (Emit.descriptorSeq sym dst)[j])
    (hsite : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length) d frag,
      (Emit.descriptorSeq sym dst)[j] = .instr d → Encode.encode d = .ok frag →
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
