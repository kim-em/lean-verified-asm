/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Resolve

/-!
# The encoder inverse: the ordered, exclusive and atomic accesses and the barriers

The inverse for milestone 20's forms (step 20.5): for each `encodeOp` arm of `dmb`, `clrex`, a
load-acquire, load-acquire RCpc or store-release, a load- or store-exclusive (single or pair), an
atomic memory operation, a compare and swap or a compare and swap pair,

  `encode i = .ok f → f.resolveWith S pc = .ok bs →
     decodeBytes bs = some (normalise S pc i)`.

`inverse` covers them all, under `Covers i` (one constructor per `Operation` constructor of the
class), for the dispatch over `encodeOp` (`AArch64Asm.Decode.Inverse.Main`).

Each word is one of two shapes, and each shape is read back once, with its fields as variables:
* `exclWord` (`decodeNat_exclWord`): the decoder's `exclusive` gives `exclFields` of the
  fields;
* `lseWord` (`decodeNat_lseWord`): the load/store class `singleOther`, at bit 21 set and bits
  11:10 clear, gives `atomicMem`, which is `lseFields` of the fields.

So each arm is the encoder's choice of fields, and `exclFields` or `lseFields` at those values:
the encoder's refusals (`storeExcl`, `storeExclPair`, `loadExclPair`, `casp`) are the
decoder's guards. The orderings come back by `atomicOrder_bits`, the atomic operations by
`atomicOp_bits` and the barrier options by `barrierOp_num`. These forms have no constants, so
`normalise` is the identity on them and no symbol map matters. `dmb` and `clrex` are system
words (`system_dmb`, and `clrex` by `decide`).
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse.Atomic

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment)

/-! ## Fields -/

theorem orderAcq_lt (o : AtomicOrder) : orderAcq o < 2 := by cases o <;> decide
theorem orderRel_lt (o : AtomicOrder) : orderRel o < 2 := by cases o <;> decide
theorem atomicO3_lt (op : AtomicOp) : atomicO3 op < 2 := by cases op <;> decide
theorem atomicOpc_lt (op : AtomicOp) : atomicOpc op < 8 := by cases op <;> decide

/-- An ordering comes back from its bits. -/
theorem atomicOrder_bits (o : AtomicOrder) : atomicOrder (orderAcq o) (orderRel o) = o := by
  cases o <;> rfl

/-- An atomic memory operation comes back from its `o3` and `opc`, which are not `ldapr`'s. -/
theorem atomicOp_bits (op : AtomicOp) :
    atomicOp (atomicO3 op) (atomicOpc op) = some op ∧ ¬(atomicO3 op = 1 ∧ atomicOpc op = 4) := by
  cases op <;> decide

/-- A barrier option comes back from its `CRm`. -/
theorem barrierOp_num (o : BarrierOp) : barrierOp (barrierNum o) = some o ∧ barrierNum o < 16 := by
  cases o <;> decide

theorem exclWord_lt {size o2 l o1 rs o0 rt2 rn rt : Nat} (hsize : size < 4) (ho2 : o2 < 2)
    (hl : l < 2) (ho1 : o1 < 2) (hrs : rs < 32) (ho0 : o0 < 2) (hrt2 : rt2 < 32) (hrn : rn < 32)
    (hrt : rt < 32) : exclWord size o2 l o1 rs o0 rt2 rn rt < 2 ^ 32 := by
  unfold exclWord; word_lt

/-- The exclusive class reads its fields back. -/
theorem decodeNat_exclWord {size o2 l o1 rs o0 rt2 rn rt : Nat} (hsize : size < 4)
    (ho2 : o2 < 2) (hl : l < 2) (ho1 : o1 < 2) (hrs : rs < 32) (ho0 : o0 < 2) (hrt2 : rt2 < 32)
    (hrn : rn < 32) (hrt : rt < 32) :
    decodeNat (exclWord size o2 l o1 rs o0 rt2 rn rt) = exclFields size o2 l o1 rs o0 rt2 rn rt := by
  unfold exclWord
  rw [decodeNat_exclusive (by word_fields)]
  simp only [exclusive]
  word_fields

theorem lseWord_lt {size a r rs o3 opc rn rt : Nat} (hsize : size < 4) (ha : a < 2) (hr : r < 2)
    (hrs : rs < 32) (ho3 : o3 < 2) (hopc : opc < 8) (hrn : rn < 32) (hrt : rt < 32) :
    lseWord size a r rs o3 opc rn rt < 2 ^ 32 := by
  unfold lseWord; word_lt

/-- The atomic memory operations read their fields back, through the load/store class. -/
theorem decodeNat_lseWord {size a r rs o3 opc rn rt : Nat} (hsize : size < 4) (ha : a < 2)
    (hr : r < 2) (hrs : rs < 32) (ho3 : o3 < 2) (hopc : opc < 8) (hrn : rn < 32) (hrt : rt < 32) :
    decodeNat (lseWord size a r rs o3 opc rn rt) = lseFields size a r rs o3 opc rn rt := by
  unfold lseWord
  rw [decodeNat_singleOther (by word_fields)]
  simp only [singleOther, atomicMem]
  word_fields

/-- An arm whose fragment is a word: the inverse from the decoding of the word. -/
theorem inverse_of_word {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    {i : Instr} {x : Nat} (hf : f = word x) (hx : x < 2 ^ 32)
    (hd : decodeNat x = some (normaliseCore S pc i)) (h : encode i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) : decodeBytes bs = some (normalise S pc i) := by
  subst hf; exact inverse_word h hx hd h hr

/-- An arm the encoder gives as an `exclWord`: the inverse from `exclFields` at its fields. -/
theorem excl_word {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    {i : Instr} {size o2 l o1 rs o0 rt2 rn rt : Nat}
    (he : encode i = .ok (word (exclWord size o2 l o1 rs o0 rt2 rn rt)))
    (hd : exclFields size o2 l o1 rs o0 rt2 rn rt = some (normaliseCore S pc i))
    (h : encode i = .ok f) (hr : f.resolveWith S pc = .ok bs)
    (hsize : size < 4 := by omega) (ho2 : o2 < 2 := by omega) (hl : l < 2 := by omega)
    (ho1 : o1 < 2 := by omega) (hrs : rs < 32 := by omega) (ho0 : o0 < 2 := by omega)
    (hrt2 : rt2 < 32 := by omega) (hrn : rn < 32 := by omega) (hrt : rt < 32 := by omega) :
    decodeBytes bs = some (normalise S pc i) :=
  inverse_word he (exclWord_lt hsize ho2 hl ho1 hrs ho0 hrt2 hrn hrt)
    (by rw [decodeNat_exclWord hsize ho2 hl ho1 hrs ho0 hrt2 hrn hrt]; exact hd) h hr

/-- An arm whose fragment, once its checks pass, is an `exclWord`. -/
theorem excl_ok {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    {i : Instr} {size o2 l o1 rs o0 rt2 rn rt : Nat}
    (hf : f = word (exclWord size o2 l o1 rs o0 rt2 rn rt))
    (hd : exclFields size o2 l o1 rs o0 rt2 rn rt = some (normaliseCore S pc i))
    (h : encode i = .ok f) (hr : f.resolveWith S pc = .ok bs)
    (hsize : size < 4 := by omega) (ho2 : o2 < 2 := by omega) (hl : l < 2 := by omega)
    (ho1 : o1 < 2 := by omega) (hrs : rs < 32 := by omega) (ho0 : o0 < 2 := by omega)
    (hrt2 : rt2 < 32 := by omega) (hrn : rn < 32 := by omega) (hrt : rt < 32 := by omega) :
    decodeBytes bs = some (normalise S pc i) :=
  inverse_of_word hf (exclWord_lt hsize ho2 hl ho1 hrs ho0 hrt2 hrn hrt)
    (by rw [decodeNat_exclWord hsize ho2 hl ho1 hrs ho0 hrt2 hrn hrt]; exact hd) h hr

/-- An arm the encoder gives as an `lseWord`: the inverse from `lseFields` at its fields. -/
theorem lse_word {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    {i : Instr} {size a r rs o3 opc rn rt : Nat}
    (he : encode i = .ok (word (lseWord size a r rs o3 opc rn rt)))
    (hd : lseFields size a r rs o3 opc rn rt = some (normaliseCore S pc i))
    (h : encode i = .ok f) (hr : f.resolveWith S pc = .ok bs)
    (hsize : size < 4 := by omega) (ha : a < 2 := by omega) (hr' : r < 2 := by omega)
    (hrs : rs < 32 := by omega) (ho3 : o3 < 2 := by omega) (hopc : opc < 8 := by omega)
    (hrn : rn < 32 := by omega) (hrt : rt < 32 := by omega) :
    decodeBytes bs = some (normalise S pc i) :=
  inverse_word he (lseWord_lt hsize ha hr' hrs ho3 hopc hrn hrt)
    (by rw [decodeNat_lseWord hsize ha hr' hrs ho3 hopc hrn hrt]; exact hd) h hr

/-- `normaliseCore` of a form with no constants: the form itself. -/
macro "atomic_fields" : tactic =>
  `(tactic| simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData])

/-- `exclFields` or `lseFields` at an arm's fields, reduced to the arm's instruction. -/
syntax "atomic_decode" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| atomic_decode [$args,*]) => `(tactic|
    simp [exclFields, lseFields, orderedOp, ldaprOp, loadExclOp, storeExclOp, loadExclPairOp,
      storeExclPairOp, casOp, caspOp, lseOp, regSize, zr_zrNum, sp_spNum, atomicOrder_bits,
      $args,*])

section arms

variable {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}

/-! ## Barriers and the monitor -/

/-- `dmb`. -/
theorem inverse_dmb {o : BarrierOp} (h : encode ⟨.W64, .DMB o⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .DMB o⟩) := by
  obtain ⟨hb, hlt⟩ := barrierOp_num o
  refine inverse_word rfl (by word_lt) ?_ h hr
  rw [decodeNat_system (by word_fields), system_dmb (by word_fields) (by word_fields)]
  simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields
  rw [hb]; rfl

/-- `clrex`. -/
theorem inverse_clrex (h : encode ⟨.W64, .CLREX⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .CLREX⟩) :=
  inverse_word rfl (by decide) (by
    simp only [normaliseCore, normaliseBranch, normaliseMem, normaliseData]; decide) h hr

/-! ## Load-acquire, load-acquire RCpc, store-release -/

/-- `ldar`, at either width. -/
theorem inverse_ldar {w : RegWidth} {d : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .LDAR d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDAR d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b; have := regSize_lt w
  refine excl_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode []

/-- `ldarb`. -/
theorem inverse_ldarb {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDARB d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDARB d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `ldarh`. -/
theorem inverse_ldarh {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDARH d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDARH d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `stlr`, at either width. -/
theorem inverse_stlr {w : RegWidth} {d : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .STLR d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .STLR d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b; have := regSize_lt w
  refine excl_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode []

/-- `stlrb`. -/
theorem inverse_stlrb {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .STLRB d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .STLRB d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `stlrh`. -/
theorem inverse_stlrh {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .STLRH d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .STLRH d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `ldapr`, at either width. -/
theorem inverse_ldapr {w : RegWidth} {d : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .LDAPR d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDAPR d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b; have := regSize_lt w
  refine lse_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode []

/-- `ldaprb`. -/
theorem inverse_ldaprb {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDAPRB d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDAPRB d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine lse_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `ldaprh`. -/
theorem inverse_ldaprh {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDAPRH d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDAPRH d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine lse_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-! ## Load-exclusive and store-exclusive -/

/-- `ldxr`, at either width. -/
theorem inverse_ldxr {w : RegWidth} {d : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .LDXR d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDXR d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b; have := regSize_lt w
  refine excl_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode []

/-- `ldxrb`. -/
theorem inverse_ldxrb {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDXRB d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDXRB d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `ldxrh`. -/
theorem inverse_ldxrh {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDXRH d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDXRH d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `ldaxr`, at either width. -/
theorem inverse_ldaxr {w : RegWidth} {d : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .LDAXR d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDAXR d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b; have := regSize_lt w
  refine excl_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode []

/-- `ldaxrb`. -/
theorem inverse_ldaxrb {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDAXRB d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDAXRB d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `ldaxrh`. -/
theorem inverse_ldaxrh {d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .LDAXRH d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .LDAXRH d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d; have := spNum_lt b
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `stxr`, at either width: the status register is not the stored one or the base. -/
theorem inverse_stxr {st : RegOrZr .W32} {w : RegWidth} {s : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .STXR st s a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .STXR st s a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s; have := spNum_lt b; have := regSize_lt w
  have h' : storeExcl "stxr" (regSize w) 0 (zrNum st) (zrNum s) ⟨b⟩ = .ok f := h
  simp only [storeExcl, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hc]

/-- `stxrb`: the status register is not the stored one or the base. -/
theorem inverse_stxrb {st : RegOrZr .W32} {s : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .STXRB st s a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .STXRB st s a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s; have := spNum_lt b
  have h' : storeExcl "stxrb" 0 0 (zrNum st) (zrNum s) ⟨b⟩ = .ok f := h
  simp only [storeExcl, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  atomic_decode [hc]

/-- `stxrh`: the status register is not the stored one or the base. -/
theorem inverse_stxrh {st : RegOrZr .W32} {s : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .STXRH st s a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .STXRH st s a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s; have := spNum_lt b
  have h' : storeExcl "stxrh" 1 0 (zrNum st) (zrNum s) ⟨b⟩ = .ok f := h
  simp only [storeExcl, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  atomic_decode [hc]

/-- `stlxr`, at either width: the status register is not the stored one or the base. -/
theorem inverse_stlxr {st : RegOrZr .W32} {w : RegWidth} {s : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .STLXR st s a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .STLXR st s a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s; have := spNum_lt b; have := regSize_lt w
  have h' : storeExcl "stlxr" (regSize w) 1 (zrNum st) (zrNum s) ⟨b⟩ = .ok f := h
  simp only [storeExcl, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hc]

/-- `stlxrb`: the status register is not the stored one or the base. -/
theorem inverse_stlxrb {st : RegOrZr .W32} {s : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .STLXRB st s a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .STLXRB st s a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s; have := spNum_lt b
  have h' : storeExcl "stlxrb" 0 1 (zrNum st) (zrNum s) ⟨b⟩ = .ok f := h
  simp only [storeExcl, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  atomic_decode [hc]

/-- `stlxrh`: the status register is not the stored one or the base. -/
theorem inverse_stlxrh {st : RegOrZr .W32} {s : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .STLXRH st s a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .STLXRH st s a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s; have := spNum_lt b
  have h' : storeExcl "stlxrh" 1 1 (zrNum st) (zrNum s) ⟨b⟩ = .ok f := h
  simp only [storeExcl, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  atomic_decode [hc]

/-- `ldxp`, at either width: not into one register twice. -/
theorem inverse_ldxp {w : RegWidth} {d1 d2 : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .LDXP d1 d2 a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDXP d1 d2 a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d1; have := zrNum_lt d2; have := spNum_lt b; have := regSize_lt w
  have h' : loadExclPair "ldxp" (regSize w) 0 (zrNum d1) (zrNum d2) ⟨b⟩ = .ok f := h
  simp only [loadExclPair, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hc]

/-- `ldaxp`, at either width: not into one register twice. -/
theorem inverse_ldaxp {w : RegWidth} {d1 d2 : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .LDAXP d1 d2 a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDAXP d1 d2 a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt d1; have := zrNum_lt d2; have := spNum_lt b; have := regSize_lt w
  have h' : loadExclPair "ldaxp" (regSize w) 1 (zrNum d1) (zrNum d2) ⟨b⟩ = .ok f := h
  simp only [loadExclPair, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hc]

/-- `stxp`, at either width: the status register is not stored or a base other than `sp`. -/
theorem inverse_stxp {st : RegOrZr .W32} {w : RegWidth} {s1 s2 : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .STXP st s1 s2 a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .STXP st s1 s2 a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s1; have := zrNum_lt s2; have := spNum_lt b
  have := regSize_lt w
  have h' : storeExclPair "stxp" (regSize w) 0 (zrNum st) (zrNum s1) (zrNum s2) ⟨b⟩ = .ok f := h
  simp only [storeExclPair, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hc]

/-- `stlxp`, at either width: the status register is not stored or a base other than `sp`. -/
theorem inverse_stlxp {st : RegOrZr .W32} {w : RegWidth} {s1 s2 : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .STLXP st s1 s2 a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .STLXP st s1 s2 a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt st; have := zrNum_lt s1; have := zrNum_lt s2; have := spNum_lt b
  have := regSize_lt w
  have h' : storeExclPair "stlxp" (regSize w) 1 (zrNum st) (zrNum s1) (zrNum s2) ⟨b⟩ = .ok f := h
  simp only [storeExclPair, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨hc, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hc]

/-! ## FEAT_LSE -/

/-- An atomic memory operation (`ldadd`, `ldclr`, `ldeor`, `ldset`, `swp`), at either width. -/
theorem inverse_atomic {op : AtomicOp} {o : AtomicOrder} {w : RegWidth} {s d : RegOrZr w}
    {a : BaseAddrExpr}
    (h : encode ⟨w, .ATOMIC op o s d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .ATOMIC op o s d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt s; have := zrNum_lt d; have := spNum_lt b; have := orderAcq_lt o
  have := orderRel_lt o; have := atomicO3_lt op; have := atomicOpc_lt op; have := regSize_lt w
  obtain ⟨hop, hnot⟩ := atomicOp_bits op
  refine lse_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode [hop, hnot]

/-- A byte atomic memory operation. -/
theorem inverse_atomicb {op : AtomicOp} {o : AtomicOrder} {s d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .ATOMICB op o s d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .ATOMICB op o s d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt s; have := zrNum_lt d; have := spNum_lt b; have := orderAcq_lt o
  have := orderRel_lt o; have := atomicO3_lt op; have := atomicOpc_lt op
  obtain ⟨hop, hnot⟩ := atomicOp_bits op
  refine lse_word rfl ?_ h hr
  atomic_fields
  atomic_decode [hop, hnot]

/-- A halfword atomic memory operation. -/
theorem inverse_atomich {op : AtomicOp} {o : AtomicOrder} {s d : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .ATOMICH op o s d a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .ATOMICH op o s d a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt s; have := zrNum_lt d; have := spNum_lt b; have := orderAcq_lt o
  have := orderRel_lt o; have := atomicO3_lt op; have := atomicOpc_lt op
  obtain ⟨hop, hnot⟩ := atomicOp_bits op
  refine lse_word rfl ?_ h hr
  atomic_fields
  atomic_decode [hop, hnot]

/-- `cas`, at either width. -/
theorem inverse_cas {o : AtomicOrder} {w : RegWidth} {c n : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .CAS o c n a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .CAS o c n a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt c; have := zrNum_lt n; have := spNum_lt b; have := orderAcq_lt o
  have := orderRel_lt o; have := regSize_lt w
  refine excl_word rfl ?_ h hr
  atomic_fields
  cases w <;> atomic_decode []

/-- `casb`. -/
theorem inverse_casb {o : AtomicOrder} {c n : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .CASB o c n a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .CASB o c n a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt c; have := zrNum_lt n; have := spNum_lt b; have := orderAcq_lt o
  have := orderRel_lt o
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `cash`. -/
theorem inverse_cash {o : AtomicOrder} {c n : RegOrZr .W32} {a : BaseAddrExpr}
    (h : encode ⟨.W32, .CASH o c n a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W32, .CASH o c n a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt c; have := zrNum_lt n; have := spNum_lt b; have := orderAcq_lt o
  have := orderRel_lt o
  refine excl_word rfl ?_ h hr
  atomic_fields
  atomic_decode []

/-- `casp`, at either width: two even-numbered pairs. -/
theorem inverse_casp {o : AtomicOrder} {w : RegWidth} {c1 c2 n1 n2 : RegOrZr w} {a : BaseAddrExpr}
    (h : encode ⟨w, .CASP o c1 c2 n1 n2 a⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .CASP o c1 c2 n1 n2 a⟩) := by
  obtain ⟨b⟩ := a
  have := zrNum_lt c1; have := zrNum_lt c2; have := zrNum_lt n1; have := zrNum_lt n2
  have := spNum_lt b; have := orderAcq_lt o; have := orderRel_lt o
  have h' : casp "casp" (if w = .W64 then 1 else 0) o (zrNum c1) (zrNum c2) (zrNum n1)
      (zrNum n2) ⟨b⟩ = .ok f := h
  simp only [casp, ↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h'
  obtain ⟨⟨hc1, hc2, hn1, hn2⟩, hf⟩ := h'
  refine excl_ok hf.symm ?_ h hr (by split <;> omega)
  atomic_fields
  cases w <;> atomic_decode [hc1, hn1, ← hc2, ← hn2]


end arms

/-! ## The class -/

/-- The instructions of milestone 20's forms: those of `encodeOp`'s arms for `dmb`, `clrex`, the
load-acquires, load-acquires RCpc and store-releases, the load- and store-exclusives, single and
pair, and FEAT_LSE's atomic memory operations, compare and swaps and compare and swap pairs. -/
inductive Covers : Instr → Prop
  | DMB (o : BarrierOp) : Covers ⟨.W64, .DMB o⟩
  | CLREX : Covers ⟨.W64, .CLREX⟩
  | LDAR {w : RegWidth} (d : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .LDAR d a⟩
  | LDARB (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDARB d a⟩
  | LDARH (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDARH d a⟩
  | LDAPR {w : RegWidth} (d : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .LDAPR d a⟩
  | LDAPRB (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDAPRB d a⟩
  | LDAPRH (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDAPRH d a⟩
  | STLR {w : RegWidth} (s : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .STLR s a⟩
  | STLRB (s : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .STLRB s a⟩
  | STLRH (s : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .STLRH s a⟩
  | LDXR {w : RegWidth} (d : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .LDXR d a⟩
  | LDXRB (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDXRB d a⟩
  | LDXRH (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDXRH d a⟩
  | LDAXR {w : RegWidth} (d : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .LDAXR d a⟩
  | LDAXRB (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDAXRB d a⟩
  | LDAXRH (d : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .LDAXRH d a⟩
  | LDXP {w : RegWidth} (d1 d2 : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .LDXP d1 d2 a⟩
  | LDAXP {w : RegWidth} (d1 d2 : RegOrZr w) (a : BaseAddrExpr) : Covers ⟨w, .LDAXP d1 d2 a⟩
  | STXR {w : RegWidth} (st : RegOrZr .W32) (s : RegOrZr w) (a : BaseAddrExpr) :
    Covers ⟨w, .STXR st s a⟩
  | STXRB (st s : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .STXRB st s a⟩
  | STXRH (st s : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .STXRH st s a⟩
  | STLXR {w : RegWidth} (st : RegOrZr .W32) (s : RegOrZr w) (a : BaseAddrExpr) :
    Covers ⟨w, .STLXR st s a⟩
  | STLXRB (st s : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .STLXRB st s a⟩
  | STLXRH (st s : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .STLXRH st s a⟩
  | STXP {w : RegWidth} (st : RegOrZr .W32) (s1 s2 : RegOrZr w) (a : BaseAddrExpr) :
    Covers ⟨w, .STXP st s1 s2 a⟩
  | STLXP {w : RegWidth} (st : RegOrZr .W32) (s1 s2 : RegOrZr w) (a : BaseAddrExpr) :
    Covers ⟨w, .STLXP st s1 s2 a⟩
  | ATOMIC {w : RegWidth} (op : AtomicOp) (o : AtomicOrder) (s d : RegOrZr w)
    (a : BaseAddrExpr) : Covers ⟨w, .ATOMIC op o s d a⟩
  | ATOMICB (op : AtomicOp) (o : AtomicOrder) (s d : RegOrZr .W32) (a : BaseAddrExpr) :
    Covers ⟨.W32, .ATOMICB op o s d a⟩
  | ATOMICH (op : AtomicOp) (o : AtomicOrder) (s d : RegOrZr .W32) (a : BaseAddrExpr) :
    Covers ⟨.W32, .ATOMICH op o s d a⟩
  | CAS {w : RegWidth} (o : AtomicOrder) (c n : RegOrZr w) (a : BaseAddrExpr) :
    Covers ⟨w, .CAS o c n a⟩
  | CASB (o : AtomicOrder) (c n : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .CASB o c n a⟩
  | CASH (o : AtomicOrder) (c n : RegOrZr .W32) (a : BaseAddrExpr) : Covers ⟨.W32, .CASH o c n a⟩
  | CASP {w : RegWidth} (o : AtomicOrder) (c1 c2 n1 n2 : RegOrZr w) (a : BaseAddrExpr) :
    Covers ⟨w, .CASP o c1 c2 n1 n2 a⟩

/-- The encoder inverse for milestone 20's forms (step 20.5). It covers exactly the `Operation`
constructors `DMB`, `CLREX`, `LDAR`, `LDARB`, `LDARH`, `LDAPR`, `LDAPRB`, `LDAPRH`, `STLR`,
`STLRB`, `STLRH`, `LDXR`, `LDXRB`, `LDXRH`, `LDAXR`, `LDAXRB`, `LDAXRH`, `LDXP`, `LDAXP`, `STXR`,
`STXRB`, `STXRH`, `STLXR`, `STLXRB`, `STLXRH`, `STXP`, `STLXP`, `ATOMIC`, `ATOMICB`, `ATOMICH`,
`CAS`, `CASB`, `CASH` and `CASP`, at every width and every value of their arguments
(`Covers`): every base register, `sp` included, every ordering, operation and barrier option,
and every register combination the encoder accepts. -/
theorem inverse {i : Instr} {f : Fragment RelocKind} {S : SymMap}
    {pc : Int} {bs : List UInt8} (hc : Covers i) (h : encode i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc i) := by
  cases hc with
  | DMB => exact inverse_dmb h hr
  | CLREX => exact inverse_clrex h hr
  | LDAR => exact inverse_ldar h hr
  | LDARB => exact inverse_ldarb h hr
  | LDARH => exact inverse_ldarh h hr
  | LDAPR => exact inverse_ldapr h hr
  | LDAPRB => exact inverse_ldaprb h hr
  | LDAPRH => exact inverse_ldaprh h hr
  | STLR => exact inverse_stlr h hr
  | STLRB => exact inverse_stlrb h hr
  | STLRH => exact inverse_stlrh h hr
  | LDXR => exact inverse_ldxr h hr
  | LDXRB => exact inverse_ldxrb h hr
  | LDXRH => exact inverse_ldxrh h hr
  | LDAXR => exact inverse_ldaxr h hr
  | LDAXRB => exact inverse_ldaxrb h hr
  | LDAXRH => exact inverse_ldaxrh h hr
  | LDXP => exact inverse_ldxp h hr
  | LDAXP => exact inverse_ldaxp h hr
  | STXR => exact inverse_stxr h hr
  | STXRB => exact inverse_stxrb h hr
  | STXRH => exact inverse_stxrh h hr
  | STLXR => exact inverse_stlxr h hr
  | STLXRB => exact inverse_stlxrb h hr
  | STLXRH => exact inverse_stlxrh h hr
  | STXP => exact inverse_stxp h hr
  | STLXP => exact inverse_stlxp h hr
  | ATOMIC => exact inverse_atomic h hr
  | ATOMICB => exact inverse_atomicb h hr
  | ATOMICH => exact inverse_atomich h hr
  | CAS => exact inverse_cas h hr
  | CASB => exact inverse_casb h hr
  | CASH => exact inverse_cash h hr
  | CASP => exact inverse_casp h hr

/-! ## Instances

`inverse` on words GNU `as` gives (2.46, `--fatal-warnings`; `ldadd` and `casp` after
`.arch_extension lse`), so that a vacuous statement shows: `ldaxr x1, [x0]`,
`stlxr w2, x1, [x0]`, `ldaddal x1, x2, [sp]`, `casp x0, x1, x2, x3, [x4]` and `dmb ish`. -/

section instances

variable (N : SymMap)

example : decodeBytes (Elf.le 4 0xC85FFC01) =
    some (normalise N 0 ⟨.W64, .LDAXR (.low (.reg .X1) .W64) ⟨.low (.reg .X0) .W64⟩⟩) :=
  inverse (.LDAXR _ _) rfl rfl

example : decodeBytes (Elf.le 4 0xC802FC01) =
    some (normalise N 0 ⟨.W64, .STLXR (.low (.reg .X2) .W32) (.low (.reg .X1) .W64)
      ⟨.low (.reg .X0) .W64⟩⟩) :=
  inverse (.STLXR _ _ _) rfl rfl

example : decodeBytes (Elf.le 4 0xF8E103E2) =
    some (normalise N 0 ⟨.W64, .ATOMIC .ADD .acquireRelease (.low (.reg .X1) .W64)
      (.low (.reg .X2) .W64) ⟨.low .SP .W64⟩⟩) :=
  inverse (.ATOMIC _ _ _ _ _) rfl rfl

example : decodeBytes (Elf.le 4 0x48207C82) =
    some (normalise N 0 ⟨.W64, .CASP .plain (.low (.reg .X0) .W64) (.low (.reg .X1) .W64)
      (.low (.reg .X2) .W64) (.low (.reg .X3) .W64) ⟨.low (.reg .X4) .W64⟩⟩) :=
  inverse (.CASP _ _ _ _ _ _) rfl rfl

example : decodeBytes (Elf.le 4 0xD5033BBF) = some (normalise N 0 ⟨.W64, .DMB .ISH⟩) :=
  inverse (.DMB _) rfl rfl

end instances

end AArch64Asm.Decode.Inverse.Atomic
