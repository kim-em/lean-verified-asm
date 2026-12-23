/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.WideStep
public import AArch64Asm.Atomic.Mapping
public import VerifiedAsm.Writes
import all Kraken.Mem

/-!
# The atomic blocks' instructions over raw effect paths

Step 20.22's instruction-level layer: for every line of the shape table
(`AArch64Asm.Atomic.Mapping.Line`), the nodes each of its raw resolutions passes
(`VerifiedAsm.Writes.Path`), under the premises the contracts already take (the object or the
slot framed off as a cell, aligned where the instruction checks alignment, not wrapping).

* **Raw base forms** (`interpLoad_raw`, ..., `storeExclusive_raw`): Kraken's memory semantics as
  effect trees, not as `Effects.All` (`AArch64Asm.Interp`'s `*_base` lemmas are their `All`
  images). Each is the `All` lemma's proof with Kraken's `load_sep` and `store_sep`, which are
  tree equations, in place of their `All` forms.
* **Nodes** (`nodes_ldrW`, ..., `nodes_reg`): each builder's paths to a next state pass exactly
  the nodes listed: the execute check, then the read and write requirements of its access. The
  store-exclusives (`paths_stxW`, `paths_stxp`) and the compare-and-swaps (`nodes_casW`,
  `nodes_caspIns`) branch, and their lemmas say which branch gives which nodes and which state:
  both `exclusive_pass` outcomes, both `Access` choices of a failure, and both write-back choices
  of a mismatch.
* **Existence**, the converse (`stxW_paths`, `stxp_paths`, `casW_paths`, `caspIns_paths`,
  `lseW_path`, `strW_path`, `stlrW_path`, `stpP_path`): under the same premises, each listed
  node list is a path. The store-exclusives reach their stated states; a `cas` or `casp` takes
  its write path when the comparison matches, and both mismatch paths when it does not.
* **Performed writes** of those node lists (`performed_*`): a passing store-exclusive, a matching
  `cas`/`casp` and one that writes back perform their span; a failing store-exclusive under
  either `Access` choice, and a mismatch without write-back, perform nothing; `stp` performs its
  two 8-byte halves, low first.

Where the successor state is all a proof needs, it comes from the builder's existing `All`
equation (`AArch64Asm.Atomic.Interp`), through `ResolvesTo.next_of_all`: the nodes come from the
raw tree, never from `All`.
-/

open Kraken (WellFormedLayout require_access)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic.RawStep

open AArch64Asm.Interp

/-- The span `[A, A + n)`, as `require_access` gives it when it does not wrap. -/
def spanOf (A : BitVec 64) (n : Nat) : Span := ⟨A.toFin.castSucc, Fin.ofNat _ (A.toNat + n)⟩

/-- An access that does not wrap is one requirement, of `spanOf`. -/
theorem require_access_eq {f : Span → (Unit → Effects) → Effects} {A : BitVec 64} {n : Nat}
    (h : A.toNat + n < 2 ^ 64) (k : Unit → Effects) :
    require_access f A (UInt64.ofNat n) k = f (spanOf A n) k := by
  have hb : (UInt64.ofNat n).toNat = n := by
    simp; have := A.isLt; omega
  unfold require_access
  simp only [hb]
  have h' : (A.toFin.castSucc : Kraken.AddressBound).val + n ≤ UInt64.size := by
    show A.toNat + n ≤ 2 ^ 64; omega
  simp only [h', dite_true, spanOf]
  congr
  simp [Nat.mod_eq_of_lt (show A.toNat + n < 2 ^ 64 + 1 by omega)]

theorem spanOf_lower (A : BitVec 64) (n : Nat) : (spanOf A n).lower.val = A.toNat := rfl

theorem spanOf_upper {A : BitVec 64} {n : Nat} (h : A.toNat + n < 2 ^ 64) :
    (spanOf A n).upper.val = A.toNat + n := by
  simp [spanOf, Nat.mod_eq_of_lt (show A.toNat + n < 2 ^ 64 + 1 by omega)]

/-- A span is not empty. -/
theorem spanOf_overlaps_self {A : BitVec 64} {n : Nat} (h : A.toNat + n < 2 ^ 64) (hn : 0 < n) :
    (spanOf A n).overlaps (spanOf A n) = true := by
  have := spanOf_upper h
  simp only [Span.overlaps, Bool.and_self, decide_eq_true_eq, Fin.lt_def, spanOf_lower, this]
  omega

/-- The high half's address, when the 16 bytes do not wrap. -/
theorem toNat_add8 {A : BitVec 64} (h : A.toNat + 16 < 2 ^ 64) :
    (A + BitVec.ofNat 64 8).toNat = A.toNat + 8 := by
  rw [BitVec.toNat_add]; simp; omega

/-- The two halves of a 16-byte span do not overlap. -/
theorem spanOf_halves {A : BitVec 64} (h : A.toNat + 16 < 2 ^ 64) :
    (spanOf A 8).overlaps (spanOf (A + BitVec.ofNat 64 8) 8) = false := by
  have h8 : (A + BitVec.ofNat 64 8).toNat = A.toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  have h1 := spanOf_upper (A := A) (n := 8) (by omega)
  simp only [Span.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not, Fin.lt_def,
    spanOf_lower, h1, h8]
  omega

/-! ## Raw base forms -/

section Base

variable {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64} {s : MachineData}
  {mem : BaseAddrExpr} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}

theorem interpLoad_raw {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (ret : w.type → MachineData → Effects) :
    mem.interpLoad (w := w) s ret = require_access .require_read_access A (UInt64.ofNat w.bytes)
      (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  simp only [BaseAddrExpr.interpLoad, baseCheckSPAlignment_ok hsp, hA, checkAlignment_ok hal]
  exact load_sep s A w ret bs Rest hm hl

theorem interpStore_raw {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) (v : w.type)
    (ret : MachineData → Effects) :
    mem.interpStore (w := w) s v ret = require_access .require_write_access A
      (UInt64.ofNat w.bytes)
        (fun _ => ret { s with dmem := Mem.storeInt s.dmem A w.bytes v.toInt }) := by
  simp only [BaseAddrExpr.interpStore, baseCheckSPAlignment_ok hsp, hA, checkAlignment_ok hal]
  exact store_sep s A w v ret bs Rest hm hl

theorem interpAtomic_raw {bytes : Nat} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A bytes)
    (body : BitVec 64 → Effects) :
    mem.interpAtomic s bytes body = require_access .require_read_access A (UInt64.ofNat bytes)
      (fun _ => require_access .require_write_access A (UInt64.ofNat bytes) (fun _ => body A)) := by
  simp only [BaseAddrExpr.interpAtomic, baseCheckSPAlignment_ok hsp, hA, checkAlignment_ok hal]

theorem interpAtomicOp_raw {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) (op : AtomicOp) (v : w.type)
    (ret : w.type → MachineData → Effects) :
    mem.interpAtomicOp (w := w) s op v ret =
      require_access .require_read_access A (UInt64.ofNat w.bytes) (fun _ =>
        require_access .require_write_access A (UInt64.ofNat w.bytes) (fun _ =>
          require_access .require_read_access A (UInt64.ofNat w.bytes) (fun _ =>
            require_access .require_write_access A (UInt64.ofNat w.bytes) (fun _ =>
              ret (.ofInt w.bits (Int.ofBytes bs)) { s with dmem := (Mem.storeInt s.dmem A w.bytes
                (op.apply (.ofInt w.bits (Int.ofBytes bs)) v).toInt) })))) := by
  simp only [BaseAddrExpr.interpAtomicOp]
  rw [interpAtomic_raw hA hsp hal, load_sep s A w _ bs Rest hm hl,
    store_sep s A w _ _ bs Rest hm hl]

theorem interpCAS_raw {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) (cmp new : w.type)
    (ret : w.type → MachineData → Effects) :
    mem.interpCAS (w := w) s cmp new ret =
      require_access .require_read_access A (UInt64.ofNat w.bytes) (fun _ =>
        require_access .require_write_access A (UInt64.ofNat w.bytes) (fun _ =>
          require_access .require_read_access A (UInt64.ofNat w.bytes) (fun _ =>
            if (.ofInt w.bits (Int.ofBytes bs) : w.type) = cmp then
              require_access .require_write_access A (UInt64.ofNat w.bytes) (fun _ =>
                ret (.ofInt w.bits (Int.ofBytes bs))
                  { s with dmem := Mem.storeInt s.dmem A w.bytes new.toInt })
            else .undefined fun written : Bool => if written then
              require_access .require_write_access A (UInt64.ofNat w.bytes) (fun _ =>
                ret (.ofInt w.bits (Int.ofBytes bs)) s)
              else ret (.ofInt w.bits (Int.ofBytes bs)) s))) := by
  simp only [BaseAddrExpr.interpCAS]
  rw [interpAtomic_raw hA hsp hal, load_sep s A w _ bs Rest hm hl]
  by_cases h : (.ofInt w.bits (Int.ofBytes bs) : w.type) = cmp
  · simp only [h, beq_self_eq_true, ite_true]
    rw [store_sep s A w _ _ bs Rest hm hl]
  · simp only [beq_iff_eq, h, ite_false, writeFailedCAS]
    rw [store_sep s A w _ _ bs Rest hm hl, storeInt_self hm hl (MemWidth.bits_eq w)]

theorem interpLoadExclusive_raw {bytes : Nat} {pair : Bool} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = bytes)
    (load : BitVec 64 → MachineData → Effects) :
    mem.interpLoadExclusive s bytes pair load =
      load A { s with excl := .exclusiveAccess ⟨A, bytes, pair, mem.tagChecked⟩ } := by
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  simp only [BaseAddrExpr.interpLoadExclusive, baseCheckSPAlignment_ok hsp, hA, htag, hmap,
    checkAlignment_ok hal, MachineData.reserve, Bool.false_eq_true, ite_false, ite_true]

/-- **The reserved store-exclusive's paths**: the pass, `pass true` then the write; the failure,
`pass false` and a choice, then the write under `Access.check` and nothing under `skip`. -/
theorem paths_storeExclusive {st : RegOrZr .W32} {bytes : Nat} {pair : Bool} {n : Nat}
    {v : BitVec n} (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (htag : tagged A = false) (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = bytes) (hkn : Known s A bytes) (hres : Reserved mem bytes pair s)
    (hbase : st.isBase mem.base = false) (hnw : A.toNat + bytes < 2 ^ 64)
    {next : MachineData → Effects} {ns : List Node} {o : Outcome MachineData}
    (h : Writes.Path (mem.interpStoreExclusiveOverlaps s st false bytes pair v next) ns o) :
    (∃ ns', ns = .pass true :: .write (spanOf A bytes) :: ns' ∧
        Writes.Path (next (passSt s st A bytes v)) ns' o) ∨
      (∃ ns', (ns = .pass false :: .choice :: .write (spanOf A bytes) :: ns' ∨
        ns = .pass false :: .choice :: ns') ∧ Writes.Path (next (failSt s st)) ns' o) := by
  subst hA
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  have hk' : Known { s with excl := .openAccess } (mem.eval s)
      (Int.toBytes bytes v.toInt).length := by
    rw [Int.toBytes_length]; exact hkn
  have hmap' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmap
  simp only [BaseAddrExpr.interpStoreExclusiveOverlaps, hbase, Bool.false_eq_true, ite_false,
    BaseAddrExpr.interpStoreExclusive, BaseAddrExpr.checkSPAlignment_ok mem s _ (spOk hsp),
    MachineData.storeExclusiveAt] at h
  simp only [Reserved] at hres
  simp only [hres, hal, htag, hmap', Bool.not_true, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, require_access_eq hnw] at h
  obtain ⟨b, ns₁, rfl, h₁⟩ := path_pass_iff.mp h
  clear h
  cases b
  · obtain ⟨c, ns₂, rfl, h₂⟩ := path_undefined_iff.mp h₁
    clear h₁
    right
    cases c
    · obtain ⟨ns₃, rfl, h₃⟩ := path_write_iff.mp h₂
      exact ⟨ns₃, .inl rfl, by simpa [MachineData.setRegOrZr, failSt] using h₃⟩
    · exact ⟨ns₂, .inr rfl, by simpa [MachineData.setRegOrZr, failSt] using h₂⟩
  · obtain ⟨ns₂, rfl, h₂⟩ := path_write_iff.mp h₁
    left
    refine ⟨ns₂, rfl, ?_⟩
    rw [write_of_known hk'] at h₂
    simpa [MachineData.setRegOrZr, Mem.storeInt, passSt] using h₂

/-- **The reserved store-exclusive's paths exist** (the converse of `paths_storeExclusive`):
each of its three node prefixes leads to its state, so every continuation path from that state
extends it. -/
theorem storeExclusive_paths {st : RegOrZr .W32} {bytes : Nat} {pair : Bool} {n : Nat}
    {v : BitVec n} (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (htag : tagged A = false) (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = bytes) (hkn : Known s A bytes) (hres : Reserved mem bytes pair s)
    (hbase : st.isBase mem.base = false) (hnw : A.toNat + bytes < 2 ^ 64)
    {next : MachineData → Effects} {nsP nsF : List Node} {oP oF : Outcome MachineData}
    (hp : Writes.Path (next (passSt s st A bytes v)) nsP oP)
    (hf : Writes.Path (next (failSt s st)) nsF oF) :
    Writes.Path (mem.interpStoreExclusiveOverlaps s st false bytes pair v next)
        (.pass true :: .write (spanOf A bytes) :: nsP) oP ∧
      Writes.Path (mem.interpStoreExclusiveOverlaps s st false bytes pair v next)
        (.pass false :: .choice :: .write (spanOf A bytes) :: nsF) oF ∧
      Writes.Path (mem.interpStoreExclusiveOverlaps s st false bytes pair v next)
        (.pass false :: .choice :: nsF) oF := by
  subst hA
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  have hk' : Known { s with excl := .openAccess } (mem.eval s)
      (Int.toBytes bytes v.toInt).length := by
    rw [Int.toBytes_length]; exact hkn
  have hmap' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmap
  simp only [BaseAddrExpr.interpStoreExclusiveOverlaps, hbase, Bool.false_eq_true, ite_false,
    BaseAddrExpr.interpStoreExclusive, BaseAddrExpr.checkSPAlignment_ok mem s _ (spOk hsp),
    MachineData.storeExclusiveAt]
  simp only [Reserved] at hres
  simp only [hres, hal, htag, hmap', Bool.not_true, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, require_access_eq hnw]
  refine ⟨.pass true (.write ?_), .pass false (.undefined Access.check (.write ?_)),
    .pass false (.undefined Access.skip ?_)⟩
  · rw [write_of_known hk']
    simpa [MachineData.setRegOrZr, Mem.storeInt, passSt] using hp
  · simpa [MachineData.setRegOrZr, failSt] using hf
  · simpa [MachineData.setRegOrZr, failSt] using hf

/-- `load_sep` after the monitor changes. -/
theorem load_excl {w : MemWidth} {X : Monitor} (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.bytes) (ret : w.type → MachineData → Effects) :
    ({ s with excl := X } : MachineData).load A w ret =
      require_access .require_read_access A (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) { s with excl := X }) :=
  load_sep _ A w ret bs Rest hm hl

/-- `store_sep` after a store. -/
theorem store_dmem {w : MemWidth} {m : DataMem} (hm : m =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.bytes) (v : w.type) (ret : MachineData → Effects) :
    ({ s with dmem := m } : MachineData).store A v ret =
      require_access .require_write_access A (UInt64.ofNat w.bytes)
        (fun _ => ret { s with dmem := Mem.storeInt m A w.bytes v.toInt }) :=
  store_sep { s with dmem := m } A w v ret bs Rest hm hl

/-- `[a]`'s address and (absent) writeback. -/
theorem at0_eval (a : XReg) :
    @AddrExpr.eval L R (at0 a) s q = (xval s a, s) := by
  rw [at0, eval_imm, Interp.immAddr_at0]
  rfl

theorem addrOrLit_load {w : MemWidth} (x : AddrExpr) (ret : w.type → MachineData → Effects) :
    @AddrOrLit.interpLoad L R w (.addr x) s q ret = @AddrExpr.interpLoad L R w x s q ret := rfl

theorem at0_load_raw {w : MemWidth} {a : XReg} (hm : s.dmem =⋆ Eq (bs.At (xval s a)) ⋆ Rest)
    (hl : bs.length = w.bytes) (ret : w.type → MachineData → Effects) :
    @AddrExpr.interpLoad L R w (at0 a) s q ret =
      require_access .require_read_access (xval s a) (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  simp only [AddrExpr.interpLoad, at0_eval]
  exact load_sep s _ w ret bs Rest hm hl

theorem at0_store_raw {w : MemWidth} {a : XReg} (hm : s.dmem =⋆ Eq (bs.At (xval s a)) ⋆ Rest)
    (hl : bs.length = w.bytes) (v : w.type) (ret : MachineData → Effects) :
    @AddrExpr.interpStore L R w (at0 a) s q v ret =
      require_access .require_write_access (xval s a) (UInt64.ofNat w.bytes)
        (fun _ => ret { s with dmem := Mem.storeInt s.dmem (xval s a) w.bytes v.toInt }) := by
  simp only [AddrExpr.interpStore, at0_eval]
  exact store_sep s _ w v ret bs Rest hm hl

end Base

/-! ## Nodes -/

section Nodes

variable [PACFunction] {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64}
  {s : MachineData} {pc' : Int64} {w : Width} {v : BitVec w.mem.bits} {F : DataMem → Prop}
  {ns : List Node} {st' : MachineState}

/-- One step of the directive `d` from `s`, with the continuations of a step (L3). -/
abbrev T (L : Kraken.Labels) (R : SymbolResolver) (d : Directive) (s : MachineData)
    (q : Std.Rco Int64) (pc' : Int64) : Effects :=
  @Directive.interp L _ R d s q (fun s' => .done ⟨s', pc'⟩) (fun a s' => .done ⟨s', a⟩)

theorem nodes_ldarW {d a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (ldarW w d a) s q pc') ns o) :
    ns = [.exec, .read (spanOf (xval s a) w.mem.bytes)] := by
  cases w <;>
  · simp only [ldarW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpLoad_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v),
      require_access_eq hnw] at h
    simp only [path_exec_iff, path_read_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, rfl, -⟩ := h
    rfl

theorem nodes_ldrW {d a : XReg} (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (ldrW w d a) s q pc') ns o) :
    ns = [.exec, .read (spanOf (xval s a) w.mem.bytes)] := by
  have hm' : s.dmem =⋆ Cell w.mem (immAddr s.regs (.reg a) 0 none) v ⋆ F := by
    rw [Interp.immAddr_at0]; exact hm
  cases w <;>
  · simp only [ldrW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    try simp only [AddrOrLit.interpLoad] at h
    erw [at0_load_raw hm (cell_len _ v), require_access_eq hnw] at h
    simp only [path_exec_iff, path_read_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, rfl, -⟩ := h
    rfl

theorem nodes_ldaprW {d a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (ldaprW w d a) s q pc') ns o) :
    ns = [.exec, .read (spanOf (xval s a) w.mem.bytes)] := by
  cases w <;>
  · simp only [ldaprW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpLoad_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v),
      require_access_eq hnw] at h
    simp only [path_exec_iff, path_read_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, rfl, -⟩ := h
    rfl

theorem nodes_strW {x a : XReg} (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (strW w x a) s q pc') ns o) :
    ns = [.exec, .write (spanOf (xval s a) w.mem.bytes)] := by
  cases w <;>
  · simp only [strW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [at0_store_raw hm (cell_len _ v), require_access_eq hnw] at h
    simp only [path_exec_iff, path_write_iff, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, rfl, -⟩ := h
    rfl

theorem nodes_stlrW {x a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (stlrW w x a) s q pc') ns o) :
    ns = [.exec, .write (spanOf (xval s a) w.mem.bytes)] := by
  cases w <;>
  · simp only [stlrW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpStore_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v),
      require_access_eq hnw] at h
    simp only [path_exec_iff, path_write_iff, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, rfl, -⟩ := h
    rfl

theorem nodes_ldxW {acq : Bool} {d a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (ldxW w acq d a) s q pc') ns o) :
    ns = [.exec, .read (spanOf (xval s a) w.mem.bytes)] := by
  cases w <;> cases acq <;>
  · simp only [ldxW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpLoadExclusive_raw (eval_baseOf s a) baseOf_sp htag hal hm (cell_len _ v)] at h
    erw [load_excl hm (cell_len _ v), require_access_eq hnw] at h
    simp only [path_exec_iff, path_read_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, rfl, -⟩ := h
    rfl

theorem nodes_lseW {op : AtomicOp} {ord : AtomicOrder} {x d a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (lseW w op ord x d a) s q pc') ns o) :
    let sp := spanOf (xval s a) w.mem.bytes
    ns = [.exec, .read sp, .write sp, .read sp, .write sp] := by
  cases w <;>
  · simp only [lseW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpAtomicOp_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v)] at h
    simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff,
      MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl, -⟩ := h
    rfl

/-- **The plain store's path exists** (the converse of `nodes_strW`). -/
theorem strW_path {x a : XReg} (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) :
    ∃ o, Writes.Path (T L R (strW w x a) s q pc')
      [.exec, .write (spanOf (xval s a) w.mem.bytes)] o := by
  cases w <;>
  · simp only [strW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp]
    erw [at0_store_raw hm (cell_len _ v), require_access_eq hnw]
    exact ⟨_, .exec (.write (.done _))⟩

/-- **The release store's path exists** (the converse of `nodes_stlrW`). -/
theorem stlrW_path {x a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) :
    ∃ o, Writes.Path (T L R (stlrW w x a) s q pc')
      [.exec, .write (spanOf (xval s a) w.mem.bytes)] o := by
  cases w <;>
  · simp only [stlrW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp]
    erw [interpStore_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v),
      require_access_eq hnw]
    exact ⟨_, .exec (.write (.done _))⟩

/-- **The LSE read-modify-write's path exists** (the converse of `nodes_lseW`). -/
theorem lseW_path {op : AtomicOp} {ord : AtomicOrder} {x d a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) :
    let sp := spanOf (xval s a) w.mem.bytes
    ∃ o, Writes.Path (T L R (lseW w op ord x d a) s q pc')
      [.exec, .read sp, .write sp, .read sp, .write sp] o := by
  intro sp
  cases w <;>
  · simp only [lseW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp]
    erw [interpAtomicOp_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v)]
    simp only [require_access_eq hnw]
    exact ⟨_, .exec (.read (.write (.read (.write (.done _)))))⟩

/-- **The compare-and-swap's paths**: the match, and the mismatch with and without write-back. -/
theorem nodes_casW {ord : AtomicOrder} {c n a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (casW w ord c n a) s q pc') ns o) :
    let sp := spanOf (xval s a) w.mem.bytes
    ns = [.exec, .read sp, .write sp, .read sp, .write sp] ∨
      ns = [.exec, .read sp, .write sp, .read sp, .choice, .write sp] ∨
      ns = [.exec, .read sp, .write sp, .read sp, .choice] := by
  cases w <;>
  · simp only [casW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpCAS_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v)] at h
    simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff] at h
    obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, h⟩ := h
    split at h
    · simp only [path_write_iff, MachineData.setRegOrZr, path_done_iff] at h
      obtain ⟨_, rfl, rfl, -⟩ := h
      exact .inl rfl
    · obtain ⟨b, ns', rfl, h⟩ := path_undefined_iff.mp h
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, path_write_iff, MachineData.setRegOrZr,
          path_done_iff] at h
      · obtain ⟨rfl, -⟩ := h
        exact .inr (.inr rfl)
      · obtain ⟨_, rfl, rfl, -⟩ := h
        exact .inr (.inl rfl)

/-- **The compare-and-swap matches only on its write path.** -/
theorem nodes_casW_match {ord : AtomicOrder} {c n a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (casW w ord c n a) s q pc') ns o) :
    let sp := spanOf (xval s a) w.mem.bytes
    (v = low w (xval s c) → ns = [.exec, .read sp, .write sp, .read sp, .write sp]) := by
  intro sp hv
  cases w <;>
  · simp only [casW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
    erw [interpCAS_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v)] at h
    simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff] at h
    obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, h⟩ := h
    split at h
    · simp only [path_write_iff, MachineData.setRegOrZr, path_done_iff] at h
      obtain ⟨_, rfl, rfl, -⟩ := h
      rfl
    · rename_i hc
      exfalso
      apply hc
      rw [cell_val]
      revert hv
      generalize v = v'
      intro hv
      subst hv
      simp [reg, BitVec.take, low, xval, extractLsb'_zero_eq_setWidth,
        BitVec.setWidth_setWidth_of_le]
      all_goals rfl

/-- **The compare-and-swap's mismatch paths** are its two write-back choices. -/
theorem nodes_casW_mismatch {ord : AtomicOrder} {c n a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (casW w ord c n a) s q pc') ns o) :
    let sp := spanOf (xval s a) w.mem.bytes
    (v ≠ low w (xval s c) → ns = [.exec, .read sp, .write sp, .read sp, .choice, .write sp] ∨
      ns = [.exec, .read sp, .write sp, .read sp, .choice]) := by
  intro sp hv
  rcases nodes_casW hal hm hnw h with h' | h' | h'
  · exfalso
    apply hv
    cases w <;>
    · simp only [casW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
      erw [interpCAS_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v)] at h
      simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff] at h
      obtain ⟨_, hns, _, rfl, _, rfl, _, rfl, h⟩ := h
      split at h
      · rename_i hc
        rw [cell_val] at hc
        rw [hc]
        simp [reg, BitVec.take, low, xval, extractLsb'_zero_eq_setWidth,
          BitVec.setWidth_setWidth_of_le]
        all_goals rfl
      · obtain ⟨b, ns', rfl, -⟩ := path_undefined_iff.mp h
        rw [h'] at hns
        simp at hns
  · exact .inl h'
  · exact .inr h'

/-- **The compare-and-swap's paths exist** (the converse of `nodes_casW`): on a match, the
write path; on a mismatch, the paths with and without write-back. -/
theorem casW_paths {ord : AtomicOrder} {c n a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) :
    let sp := spanOf (xval s a) w.mem.bytes
    (v = low w (xval s c) →
        ∃ o, Writes.Path (T L R (casW w ord c n a) s q pc')
          [.exec, .read sp, .write sp, .read sp, .write sp] o) ∧
      (v ≠ low w (xval s c) →
        (∃ o, Writes.Path (T L R (casW w ord c n a) s q pc')
          [.exec, .read sp, .write sp, .read sp, .choice, .write sp] o) ∧
        ∃ o, Writes.Path (T L R (casW w ord c n a) s q pc')
          [.exec, .read sp, .write sp, .read sp, .choice] o) := by
  intro sp
  cases w <;>
  · simp only [casW, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp]
    erw [interpCAS_raw (eval_baseOf s a) baseOf_sp hal hm (cell_len _ v)]
    simp only [require_access_eq hnw]
    split
    · rename_i hc
      refine ⟨fun _ => ⟨_, .exec (.read (.write (.read (.write (.done _)))))⟩, fun hv => ?_⟩
      exfalso
      apply hv
      rw [cell_val] at hc
      rw [hc]
      simp [reg, BitVec.take, low, xval, extractLsb'_zero_eq_setWidth,
        BitVec.setWidth_setWidth_of_le]
      all_goals rfl
    · rename_i hc
      refine ⟨fun hv => ?_, fun _ => ⟨⟨_, .exec (.read (.write (.read
        (.undefined true (.write (.done _))))))⟩,
        ⟨_, .exec (.read (.write (.read (.undefined false (.done _)))))⟩⟩⟩
      exfalso
      apply hc
      rw [cell_val]
      revert hv
      generalize v = v'
      intro hv
      subst hv
      simp [reg, BitVec.take, low, xval, extractLsb'_zero_eq_setWidth,
        BitVec.setWidth_setWidth_of_le]
      all_goals rfl

/-- **The store-exclusive's paths**, with the reservation: the pass, and the failure under
both `Access` choices, each with its state. -/
theorem paths_stxW {rel : Bool} {st x a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hkn : Known s (xval s a) w.mem.bytes) (hres : Reserved (baseOf a) w.mem.bytes false s)
    (hsx : st ≠ x) (hsa : st ≠ a) (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (stxW w rel st x a) s q pc') ns o) :
    let sp := spanOf (xval s a) w.mem.bytes
    (ns = [.exec, .pass true, .write sp] ∧
        o = .next ⟨passSt s (reg .W32 st) (xval s a) w.mem.bytes (low w (xval s x)), pc'⟩) ∨
      ((ns = [.exec, .pass false, .choice, .write sp] ∨ ns = [.exec, .pass false, .choice]) ∧
        o = .next ⟨failSt s (reg .W32 st), pc'⟩) := by
  simp only [T] at h
  rw [Atomic.Interp.stxW_raw hsx] at h
  obtain ⟨ns₁, rfl, h₁⟩ := path_exec_iff.mp h
  clear h
  rcases paths_storeExclusive (eval_baseOf s a) baseOf_sp htag hal hm (cell_len _ v) hkn hres
    (isBase_reg hsa) hnw h₁ with ⟨ns', rfl, h₂⟩ | ⟨ns', hns, h₂⟩
  · obtain ⟨rfl, rfl⟩ := path_done_iff.mp h₂
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := path_done_iff.mp h₂
    rcases hns with rfl | rfl
    · exact .inr ⟨.inl rfl, rfl⟩
    · exact .inr ⟨.inr rfl, rfl⟩

/-- **The pair store-exclusive's paths**, likewise. -/
theorem paths_stxp {rel : Bool} {st a : XReg} {x : Pair} {v : BitVec 128}
    (htag : tagged (xval s a) = false) (hal : Aligned (xval s a) 16)
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hkn : Known s (xval s a) 16)
    (hres : Reserved (baseOf a) 16 true s) (hl : st ≠ x.lo) (hh : st ≠ x.hi) (hsa : st ≠ a)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (stxp rel st x a) s q pc') ns o) :
    let sp := spanOf (xval s a) 16
    (ns = [.exec, .pass true, .write sp] ∧
        o = .next ⟨passSt s (reg .W32 st) (xval s a) 16 (pval s x), pc'⟩) ∨
      ((ns = [.exec, .pass false, .choice, .write sp] ∨ ns = [.exec, .pass false, .choice]) ∧
        o = .next ⟨failSt s (reg .W32 st), pc'⟩) := by
  simp only [T] at h
  rw [Atomic.Interp.stxp_raw hl hh] at h
  obtain ⟨ns₁, rfl, h₁⟩ := path_exec_iff.mp h
  clear h
  rcases paths_storeExclusive (eval_baseOf s a) baseOf_sp htag hal hm (cell_len .W128 v) hkn hres
    (isBase_reg hsa) hnw h₁ with ⟨ns', rfl, h₂⟩ | ⟨ns', hns, h₂⟩
  · obtain ⟨rfl, rfl⟩ := path_done_iff.mp h₂
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := path_done_iff.mp h₂
    rcases hns with rfl | rfl
    · exact .inr ⟨.inl rfl, rfl⟩
    · exact .inr ⟨.inr rfl, rfl⟩

/-- **The store-exclusive's paths exist** (the converse of `paths_stxW`): with the
reservation, the pass and both `Access` choices of the failure each reach their state. -/
theorem stxW_paths {rel : Bool} {st x a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hkn : Known s (xval s a) w.mem.bytes) (hres : Reserved (baseOf a) w.mem.bytes false s)
    (hsx : st ≠ x) (hsa : st ≠ a) (hnw : (xval s a).toNat + w.mem.bytes < 2 ^ 64) :
    let sp := spanOf (xval s a) w.mem.bytes
    let t := T L R (stxW w rel st x a) s q pc'
    Writes.Path t [.exec, .pass true, .write sp]
        (.next ⟨passSt s (reg .W32 st) (xval s a) w.mem.bytes (low w (xval s x)), pc'⟩) ∧
      Writes.Path t [.exec, .pass false, .choice, .write sp]
        (.next ⟨failSt s (reg .W32 st), pc'⟩) ∧
      Writes.Path t [.exec, .pass false, .choice] (.next ⟨failSt s (reg .W32 st), pc'⟩) := by
  intro sp t
  simp only [t, T]
  rw [Atomic.Interp.stxW_raw hsx]
  obtain ⟨h₁, h₂, h₃⟩ := storeExclusive_paths (eval_baseOf s a) baseOf_sp htag hal hm
    (cell_len _ v) hkn hres (isBase_reg hsa) hnw
    (next := fun s' => .done ⟨s', pc'⟩) (.done _) (.done _)
  exact ⟨.exec h₁, .exec h₂, .exec h₃⟩

/-- **The pair store-exclusive's paths exist** (the converse of `paths_stxp`), likewise. -/
theorem stxp_paths {rel : Bool} {st a : XReg} {x : Pair} {v : BitVec 128}
    (htag : tagged (xval s a) = false) (hal : Aligned (xval s a) 16)
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hkn : Known s (xval s a) 16)
    (hres : Reserved (baseOf a) 16 true s) (hl : st ≠ x.lo) (hh : st ≠ x.hi) (hsa : st ≠ a)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64) :
    let sp := spanOf (xval s a) 16
    let t := T L R (stxp rel st x a) s q pc'
    Writes.Path t [.exec, .pass true, .write sp]
        (.next ⟨passSt s (reg .W32 st) (xval s a) 16 (pval s x), pc'⟩) ∧
      Writes.Path t [.exec, .pass false, .choice, .write sp]
        (.next ⟨failSt s (reg .W32 st), pc'⟩) ∧
      Writes.Path t [.exec, .pass false, .choice] (.next ⟨failSt s (reg .W32 st), pc'⟩) := by
  intro sp t
  simp only [t, T]
  rw [Atomic.Interp.stxp_raw hl hh]
  obtain ⟨h₁, h₂, h₃⟩ := storeExclusive_paths (eval_baseOf s a) baseOf_sp htag hal hm
    (cell_len .W128 v) hkn hres (isBase_reg hsa) hnw
    (next := fun s' => .done ⟨s', pc'⟩) (.done _) (.done _)
  exact ⟨.exec h₁, .exec h₂, .exec h₃⟩

/-- The pair load-exclusive reads, and requires no write. -/
theorem nodes_ldxp {acq : Bool} {lo : RegOrZr .W64} {hi a : XReg} {v : BitVec 128}
    (htag : tagged (xval s a) = false) (hal : Aligned (xval s a) 16)
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hne : lo.same (reg .W64 hi) = false)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (ldxp acq lo hi a) s q pc') ns o) :
    required ns = [] := by
  have hm1 : s.dmem =⋆ Cell .W64 (xval s a) (Atomic.lo v) ⋆
      (Cell .W64 (xval s a + BitVec.ofNat 64 8) (Atomic.hi v) ⋆ F) := by
    rw [cell128_split, sep_assoc] at hm; exact hm
  have hm2 := hm1
  rw [sep_comm_l] at hm2
  have h8 := toNat_add8 hnw
  have hnw1 : (xval s a).toNat + 8 < 2 ^ 64 := by omega
  have hnw2 : (xval s a + BitVec.ofNat 64 8).toNat + 8 < 2 ^ 64 := by omega
  cases acq <;>
  · simp only [ldxp, Bool.false_eq_true, ↓reduceIte, Emit.ins, T, Directive.interp,
      Instr.interp, Operation.interp, hne] at h
    erw [interpLoadExclusive_raw (eval_baseOf s a) baseOf_sp htag hal hm (cell_len .W128 v),
      load_excl hm1 (cell_len .W64 _), require_access_eq hnw1] at h
    erw [load_excl hm2 (cell_len .W64 _), require_access_eq hnw2] at h
    simp only [path_exec_iff, path_read_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, _, rfl, _, rfl, rfl, -⟩ := h
    rfl

/-- The `casp`'s paths: the match, and the mismatch with and without write-back. -/
theorem nodes_caspIns {ord : AtomicOrder} {c n : Pair} {a : XReg} {v : BitVec 128}
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (caspIns ord c n a) s q pc') ns o) :
    let sp := spanOf (xval s a) 16
    ns = [.exec, .read sp, .write sp, .read sp, .write sp] ∨
      ns = [.exec, .read sp, .write sp, .read sp, .choice, .write sp] ∨
      ns = [.exec, .read sp, .write sp, .read sp, .choice] := by
  simp only [caspIns, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp,
    BaseAddrExpr.interpCASP] at h
  erw [interpAtomic_raw (eval_baseOf s a) baseOf_sp hal, load_sep _ _ _ _ _ _ hm
    (cell_len .W128 v)] at h
  simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff] at h
  obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, h⟩ := h
  split at h
  · erw [store_sep _ _ _ _ _ _ _ hm (cell_len .W128 v)] at h
    simp only [require_access_eq hnw, path_write_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, rfl, -⟩ := h
    exact .inl rfl
  · simp only [writeFailedCAS] at h
    obtain ⟨b, ns', rfl, h⟩ := path_undefined_iff.mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, MachineData.setRegOrZr, path_done_iff] at h
      obtain ⟨rfl, -⟩ := h
      exact .inr (.inr rfl)
    · erw [ite_eq_left (c := true = true) rfl, store_sep _ _ _ _ _ _ _ hm (cell_len .W128 v)] at h
      simp only [require_access_eq hnw, path_write_iff, MachineData.setRegOrZr,
        path_done_iff] at h
      obtain ⟨_, rfl, rfl, -⟩ := h
      exact .inr (.inl rfl)

/-- **The pair compare-and-swap matches only on its write path.** -/
theorem nodes_caspIns_match {ord : AtomicOrder} {c n : Pair} {a : XReg} {v : BitVec 128}
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (caspIns ord c n a) s q pc') ns o) :
    let sp := spanOf (xval s a) 16
    v = pval s c → ns = [.exec, .read sp, .write sp, .read sp, .write sp] := by
  intro sp hv
  simp only [caspIns, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp,
    BaseAddrExpr.interpCASP] at h
  erw [interpAtomic_raw (eval_baseOf s a) baseOf_sp hal, load_sep _ _ _ _ _ _ hm
    (cell_len .W128 v)] at h
  simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff] at h
  obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, h⟩ := h
  split at h
  · erw [store_sep _ _ _ _ _ _ _ hm (cell_len .W128 v)] at h
    simp only [require_access_eq hnw, path_write_iff, MachineData.setRegOrZr, path_done_iff] at h
    obtain ⟨_, rfl, rfl, -⟩ := h
    rfl
  · rename_i hc
    exfalso
    apply hc
    have e1 := lo_pair (xval s c.hi) (xval s c.lo)
    have e2 := hi_pair (xval s c.hi) (xval s c.lo)
    rw [cell_val]
    subst hv
    simp only [lo, hi] at e1 e2
    simp [reg, pval, xval, e1, e2]

/-- **The pair compare-and-swap's mismatch paths** are its two write-back choices. -/
theorem nodes_caspIns_mismatch {ord : AtomicOrder} {c n : Pair} {a : XReg} {v : BitVec 128}
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64) {o : Outcome MachineData}
    (h : Writes.Path (T L R (caspIns ord c n a) s q pc') ns o) :
    let sp := spanOf (xval s a) 16
    v ≠ pval s c → ns = [.exec, .read sp, .write sp, .read sp, .choice, .write sp] ∨
      ns = [.exec, .read sp, .write sp, .read sp, .choice] := by
  intro sp hv
  rcases nodes_caspIns hal hm hnw h with h' | h' | h'
  · exfalso
    apply hv
    simp only [caspIns, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp,
      BaseAddrExpr.interpCASP] at h
    erw [interpAtomic_raw (eval_baseOf s a) baseOf_sp hal, load_sep _ _ _ _ _ _ hm
      (cell_len .W128 v)] at h
    simp only [require_access_eq hnw, path_exec_iff, path_read_iff, path_write_iff] at h
    obtain ⟨_, hns, _, rfl, _, rfl, _, rfl, h⟩ := h
    split at h
    · rename_i hc
      rw [cell_val] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h₁, h₂⟩ := hc
      have hl : lo v = xval s c.lo := by simpa [reg, xval] using h₁
      have hh : hi v = xval s c.hi := by simpa [reg, xval] using h₂
      rw [← pair_hi_lo v, hl, hh]
    · simp only [writeFailedCAS] at h
      obtain ⟨b, ns', rfl, -⟩ := path_undefined_iff.mp h
      rw [h'] at hns
      simp at hns
  · exact .inl h'
  · exact .inr h'

/-- **The pair compare-and-swap's paths exist** (the converse of `nodes_caspIns`): on a
match, the write path; on a mismatch, the paths with and without write-back. -/
theorem caspIns_paths {ord : AtomicOrder} {c n : Pair} {a : XReg} {v : BitVec 128}
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (hnw : (xval s a).toNat + 16 < 2 ^ 64) :
    let sp := spanOf (xval s a) 16
    let t := T L R (caspIns ord c n a) s q pc'
    (v = pval s c → ∃ o, Writes.Path t [.exec, .read sp, .write sp, .read sp, .write sp] o) ∧
      (v ≠ pval s c →
        (∃ o, Writes.Path t [.exec, .read sp, .write sp, .read sp, .choice, .write sp] o) ∧
        ∃ o, Writes.Path t [.exec, .read sp, .write sp, .read sp, .choice] o) := by
  intro sp t
  simp only [t, caspIns, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp,
    BaseAddrExpr.interpCASP]
  erw [interpAtomic_raw (eval_baseOf s a) baseOf_sp hal, load_sep _ _ _ _ _ _ hm
    (cell_len .W128 v)]
  simp only [require_access_eq hnw]
  have e1 := lo_pair (xval s c.hi) (xval s c.lo)
  have e2 := hi_pair (xval s c.hi) (xval s c.lo)
  simp only [lo, hi] at e1 e2
  split
  · rename_i hc
    erw [store_sep _ _ _ _ _ _ _ hm (cell_len .W128 v)]
    simp only [require_access_eq hnw]
    refine ⟨fun _ => ⟨_, .exec (.read (.write (.read (.write (.done _)))))⟩, fun hv => ?_⟩
    exfalso
    apply hv
    rw [cell_val] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨h₁, h₂⟩ := hc
    have hl : lo v = xval s c.lo := by simpa [reg, xval] using h₁
    have hh : hi v = xval s c.hi := by simpa [reg, xval] using h₂
    rw [← pair_hi_lo v, hl, hh]
  · rename_i hc
    simp only [writeFailedCAS]
    erw [store_sep _ _ _ _ _ _ _ hm (cell_len .W128 v)]
    simp only [require_access_eq hnw]
    refine ⟨fun hv => ?_, fun _ => ⟨⟨_, .exec (.read (.write (.read
      (.undefined true (.write (.done _))))))⟩,
      ⟨_, .exec (.read (.write (.read (.undefined false (.done _)))))⟩⟩⟩
    exfalso
    apply hc
    rw [cell_val]
    subst hv
    simp [reg, pval, xval, e1, e2]

/-- `ldp` reads both halves, and requires no write. -/
theorem nodes_ldpP {x : Pair} {a : XReg} {v : BitVec 128}
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hnw : (xval s a).toNat + 16 < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (ldpP x a) s q pc') ns o) :
    required ns = [] := by
  have hm1 : s.dmem =⋆ Cell .W64 (xval s a) (Atomic.lo v) ⋆
      (Cell .W64 (xval s a + BitVec.ofNat 64 8) (Atomic.hi v) ⋆ F) := by
    rw [cell128_split, sep_assoc] at hm; exact hm
  have hm2 := hm1
  rw [sep_comm_l] at hm2
  have h8 := toNat_add8 hnw
  have hnw1 : (xval s a).toNat + 8 < 2 ^ 64 := by omega
  have hnw2 : (xval s a + BitVec.ofNat 64 8).toNat + 8 < 2 ^ 64 := by omega
  simp only [ldpP, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
  simp only [at0_eval] at h
  simp only [AddrExpr.checkSPAlignment, at0] at h
  erw [load_sep _ _ _ _ _ _ hm1 (cell_len .W64 _), require_access_eq hnw1] at h
  erw [load_sep _ _ _ _ _ _ hm2 (cell_len .W64 _), require_access_eq hnw2] at h
  simp only [path_exec_iff, path_read_iff, MachineData.setRegOrZr, path_done_iff] at h
  obtain ⟨_, rfl, _, rfl, _, rfl, rfl, -⟩ := h
  rfl

/-- **`stp`'s nodes**: its two 8-byte writes, the low half first. -/
theorem nodes_stpP {x : Pair} {a : XReg} {v : BitVec 128}
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hnw : (xval s a).toNat + 16 < 2 ^ 64)
    {o : Outcome MachineData} (h : Writes.Path (T L R (stpP x a) s q pc') ns o) :
    ns = [.exec, .write (spanOf (xval s a) 8),
      .write (spanOf (xval s a + BitVec.ofNat 64 8) 8)] := by
  have hm1 : s.dmem =⋆ Cell .W64 (xval s a) (Atomic.lo v) ⋆
      (Cell .W64 (xval s a + BitVec.ofNat 64 8) (Atomic.hi v) ⋆ F) := by
    rw [cell128_split, sep_assoc] at hm; exact hm
  have h8 := toNat_add8 hnw
  have hnw1 : (xval s a).toNat + 8 < 2 ^ 64 := by omega
  have hnw2 : (xval s a + BitVec.ofNat 64 8).toNat + 8 < 2 ^ 64 := by omega
  have hm2 := cell_store hm1 (s.regs.getRegOrZr (reg .W64 x.lo))
  rw [sep_comm_l] at hm2
  simp only [stpP, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp] at h
  simp only [at0_eval] at h
  simp only [AddrExpr.checkSPAlignment, at0] at h
  erw [store_sep _ _ _ _ _ _ _ hm1 (cell_len .W64 _), require_access_eq hnw1] at h
  erw [store_dmem hm2 (cell_len .W64 _), require_access_eq hnw2] at h
  simp only [path_exec_iff, path_write_iff, path_done_iff] at h
  obtain ⟨_, rfl, _, rfl, _, rfl, rfl, -⟩ := h
  rfl

/-- **`stp`'s path exists** (the converse of `nodes_stpP`). -/
theorem stpP_path {x : Pair} {a : XReg} {v : BitVec 128}
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hnw : (xval s a).toNat + 16 < 2 ^ 64) :
    ∃ o, Writes.Path (T L R (stpP x a) s q pc') [.exec, .write (spanOf (xval s a) 8),
      .write (spanOf (xval s a + BitVec.ofNat 64 8) 8)] o := by
  have hm1 : s.dmem =⋆ Cell .W64 (xval s a) (Atomic.lo v) ⋆
      (Cell .W64 (xval s a + BitVec.ofNat 64 8) (Atomic.hi v) ⋆ F) := by
    rw [cell128_split, sep_assoc] at hm; exact hm
  have h8 := toNat_add8 hnw
  have hnw1 : (xval s a).toNat + 8 < 2 ^ 64 := by omega
  have hnw2 : (xval s a + BitVec.ofNat 64 8).toNat + 8 < 2 ^ 64 := by omega
  have hm2 := cell_store hm1 (s.regs.getRegOrZr (reg .W64 x.lo))
  rw [sep_comm_l] at hm2
  simp only [stpP, Emit.ins, T, Directive.interp, Instr.interp, Operation.interp]
  simp only [at0_eval]
  simp only [AddrExpr.checkSPAlignment, at0]
  erw [store_sep _ _ _ _ _ _ _ hm1 (cell_len .W64 _), require_access_eq hnw1]
  erw [store_dmem hm2 (cell_len .W64 _), require_access_eq hnw2]
  exact ⟨_, .exec (.write (.write (.done _)))⟩

open Mapping in
/-- The lines that touch no memory and the monitor's state only through registers. -/
def regOnly : Line → Bool
  | .dmb _ | .mov .. | .mvn .. | .neg .. | .alu .. | .cmp .. | .ccmp .. | .csel .. | .cset _
  | .movFlag .. | .b _ | .bcond .. | .cbnz .. => true
  | _ => false

open Mapping in
theorem nodes_regOnly {ρ : RoleRegs} {L' : Mapping.Labels} {l : Line} (hl : regOnly l = true)
    {o : Outcome MachineData}
    (h : Writes.Path (T L R (renderLine ρ L' l) s q pc') ns o) : ns = [.exec] := by
  cases l <;> simp only [regOnly, Bool.false_eq_true] at hl
  case' alu op _ _ _ _ => cases op
  case' cmp w _ _ => cases w
  all_goals
    simp only [Mapping.renderLine, Emit.ins, T, Directive.interp, Instr.interp,
      Operation.interp, MachineData.setRegOrZr, path_exec_iff] at h
    obtain ⟨_, rfl, h⟩ := h
    (try split at h) <;> simp_all [path_done_iff]

end Nodes
