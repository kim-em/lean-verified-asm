/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Tls
public import AArch64Asm.Linked
public import AArch64Asm.Step
public import AArch64Asm.Aligned
public import AArch64Asm.Link.Lowering
public import AArch64Asm.Frame.Proof.Step
public import AArch64Asm.Decode.Inverse.Main
public import AArch64Asm.Link.Relocs

/-!
# The TLS lowering proofs

Each sequence `Tls.address` emits (`AArch64Asm.Tls`) computes the address of the thread-local
symbol under the link model (`AArch64Asm.Link.Model`): local-exec and initial-exec as linked
fragments, the descriptor call at its call boundary, and all three again on the linked image's
decoded words. The AArch64 counterpart of `X86Asm.Link.Tls` (milestone 20, step 20.11).

**The static blocks** (`localExec`, `initialExec`) are `Linked ThreadTls` values. The ghost
state is the thread (`ThreadTls`): the precondition is that it is well formed
(`ThreadTls.Wf`), that `tpidr_el0` is its thread pointer and that the symbol has a static offset
(`M.tprel sym = some o`), with, for local-exec, `TPREL(S) + A` in `[0, 2^24)` (the range of
`TLSLE_ADD_TPREL_HI12`), and for initial-exec, the GOT slot filled (`GotTprelFilled`) and
`tmp ≠ dst`. The postcondition (`StaticPost`) is the end of the block, the symbol's address in
that thread (`M.tlsAddr th sym`) plus the addend in `dst`, and memory unchanged; the clobbers
are the registers written. The requirement is agreement with the model's resolver on the
block's references (`AgreesOn R M.resolver (progRefs prog)`), discharged at the model's own
resolver when the model has the entry (`localExec_req`, `initialExec_req`); there are no
externs. `address_static_correct` identifies `Tls.address`'s code, clobbers and result under
the static models with these fragments (`staticAccess`). The aligned forms are
`Linked.toAligned`'s.

**The descriptor call** (`generalDynamic_runs`) is a call to the resolver, not a fragment that
falls through. From a state ready for the call (`TlsDescReady`), the run reaches the resolver
function in a state where the call's entry premise holds (`TlsDescEntry`), having written only
`x0`, `x1` and `x30`; and from **every** return state the resolver's contract allows
(`TlsDescRet`, in whatever thread `th'` it returns in, its blocks extended) the rest of the
sequence reaches its end with the symbol's address in `th'` in `dst`, having changed only the
access's clobbers (`descClobbers`: `tlsDescClobbers` and `dst`), with memory as the resolver
left it. `generalDynamic_runs_aligned` states the same of aligned runs.

**The linked image.** The theorems above run the symbolic sequences, linked against a resolver
(Kraken's `withResolver`). `Resolved S W i c` says that the image `W` holds `c` at `i` as the
linker leaves it: each instruction encodes, its fragment resolves under the symbol map `S` at
its own address, and `W` has there the instruction the words decode to. The decoder's inverse
theorem (`Decode.Inverse.encode_resolveWith_decode`) makes that the normal form
(`normaliseCore`): page displacements, low 12 bits and `TPREL` halves as literals, and the
`.tlsdesccall` marker dropped from `blr`. Under the link's symbol map `LinkModel.symMap`
(`withLink` with `M`'s TLS tables), each normalised instruction steps as its symbolic form does
under the model's resolver, so `localExec_linked`, `initialExec_linked` and
`generalDynamic_linked_runs` restate the runs on `W`, under any resolver (the decoded words
name no symbol), and `address_linked_correct` is `address_static_correct`'s run on the image.
They take the AArch64 layout (`A64Layout`: every instruction 4 bytes and at a multiple of 4,
where A64 can fetch it; Kraken's layout allows other sizes and addresses), so the descriptor
call's return address, which the `blr` writes to `x30`, is the
sequence's start plus 16, and each sequence ends 4 bytes per instruction from its start.
`resolved_of_relocs` derives `Resolved` from the premises the range theorem
(`CheckedProgram.relocs_ok`) takes at each fixup's place (the model's target, the kind's range,
its `:lo12:` alignment) and the premise that the image's words there are the model-resolved
words; the encoder's word for each instruction of the sequences is computed (`TlsWordAt`), and
`address_linked_correct_of_relocs` and `generalDynamic_linked_runs_of_relocs` are the corollaries.
The image premise is stated on the image's bytes by `ImageMatch`: at each instruction's place
the fragment resolves, under the link's symbol map, to the word the image holds, and `W` holds
its decode. It gives `Resolved`, so the public forms, `address_linked_correct_of_image` and
`generalDynamic_linked_runs_of_image`, take it and nothing else about the image.
The descriptor call's return address is 4-aligned (`TlsDescEntry`): the symbolic theorems take
the unit's instructions 4-aligned, and the linked ones get it from `A64Layout`.
Sequences the linker
relaxes (GNU `ld` rewrites initial-exec and the descriptor call in an executable) are not
these words: `AArch64Asm.Link.TlsRelax` proves, symbolically, that from the same state the
rewritten initial-exec pair ends in the kept one's end state when the GOT slot and the rewrite's immediates supply the same offset, and the rewritten descriptor in a
state that meets the register part of the call's contract (`DescRegRet`).
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Link

namespace AArch64Asm.Link

/-! ## Arithmetic and single steps -/

theorem toNat_and_4095 (y : BitVec 64) : (y &&& 4095#64).toNat = y.toNat % 4096 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod y.toNat 12

theorem toInt_ofNat_small {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = n :=
  Int64.toInt_ofNat_of_lt h

theorem hi12_add_lo12 {v : Int64} (h0 : 0 ≤ v.toInt) (h1 : v.toInt < 2 ^ 24) :
    BitVec.ofInt RegWidth.W64.bits
        ((Int64.ofNat ((v.toBitVec >>> 12) &&& 4095#64).toNat).toInt <<< 12) +
      (Int64.ofNat (v.toBitVec &&& 4095#64).toNat).toBitVec = v.toBitVec := by
  rw [← ofInt_int64_toInt (Int64.ofNat _)]
  change BitVec.ofInt 64 _ + _ = _
  have hv : v.toInt = (v.toBitVec.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond v.toBitVec
    have h2 : v.toInt = v.toBitVec.toInt := rfl
    split at this <;> omega
  have hn : v.toBitVec.toNat < 2 ^ 24 := by omega
  rw [toNat_and_4095, toNat_and_4095, BitVec.toNat_ushiftRight,
    toInt_ofNat_small (by omega), toInt_ofNat_small (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [Int.shiftLeft_eq, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem interp_tprelOf {L : Labels} {R : SymbolResolver} {sym : Kraken.Label} {o : Int64}
    (h : R.symbol? .tprel sym = some o) (a : Int64) (q : Std.Rco Int64) :
    @ConstExpr.interp! L R (Emit.tprelOf sym a) q = o + a := by
  unfold Emit.tprelOf
  split
  · rename_i ha
    simp only [beq_iff_eq] at ha
    subst ha
    simp [ConstExpr.interp!, SymbolResolver.symbol!_of_symbol? h]
  · simp [ConstExpr.interp!, SymbolResolver.symbol!_of_symbol? h]

theorem codeAt_get {p : Kraken.AArch64.Program} {k : Nat} {c : Code} (h : Frame.CodeAt p k c)
    {i : Nat} (hi : i < c.length) : p[k + i]? = c[i]? := by
  rw [h i hi, List.getElem?_eq_getElem hi]

variable {R : SymbolResolver} {p : Code} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

theorem Step.mrsTp {dst : XReg} (hk : p[k]? = some (Emit.mrsTp dst))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst s.tpidrEL0.toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.next hk (fun _ _ _ => by
    simp only [Emit.mrsTp, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
      MachineData.setRegOrZr, setRegOrZr_low_reg]
    rfl) h

theorem localExec_at {sym : Kraken.Label} {dst : XReg} {a o : Int64}
    (hk : Frame.CodeAt p k (Emit.localExecSeq sym dst a))
    (ho : R.symbol? .tprel sym = some o) (h0 : 0 ≤ (o + a).toInt) (h1 : (o + a).toInt < 2 ^ 24)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst (s.tpidrEL0.toBitVec + (o + a).toBitVec) },
        p.toExecutable.addrOf (k + 3)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.mrsTp (codeAt_get hk (i := 0) (by simp [Emit.localExecSeq])) ?_
  refine Step.next (codeAt_get hk (i := 1) (by simp [Emit.localExecSeq])) (fun _ _ _ => by
    simp only [Emit.addImmHi, Emit.ins, Directive.interp, Instr.interp,
      Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!, interp_tprelOf ho,
      MachineData.setRegOrSp]
    rfl) ?_
  refine Step.next (codeAt_get hk (i := 2) (by simp [Emit.localExecSeq])) (fun _ _ _ => by
    simp only [Emit.addImm, Emit.ins, Directive.interp, Instr.interp,
      Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!, interp_tprelOf ho,
      MachineData.setRegOrSp]
    rfl) ?_
  simp only [getRegOrSp_low_reg, setRegOrSp_low_reg, getXReg_setXReg_self, setXReg_overwrite]
  simp only [BitVec.setWidth_eq, ofInt_int64_toInt, BitVec.add_assoc]
  rw [hi12_add_lo12 h0 h1]
  exact h

theorem toBitVec_ofNat_toNat (x : BitVec 64) : (Int64.ofNat x.toNat).toBitVec = x := by
  rw [← ofInt_int64_toInt]; exact ofInt_ofNat_toNat x

/-- The page of `slot` (bits 11:0 cleared): what `adrp Xd, :m:sym` leaves for a slot at `slot`. -/
abbrev pageOf (slot : Int64) : BitVec 64 := slot.toBitVec &&& ~~~4095#64

theorem Step.adrpSym {r : XReg} {md : SymModifier} {sym : Kraken.Label} {slot : Int64}
    (hk : p[k]? = some (Emit.adrp r (.pg_hi21 (.sym md sym))))
    (hs : R.symbol? md sym = some slot)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r (pageOf slot) }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.next hk (fun _ _ _ => by
    simp only [Emit.adrp, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
      ConstExpr.interp!, SymbolResolver.symbol!_of_symbol? hs, MachineData.setRegOrZr,
      setRegOrZr_low_reg, ofInt_int64_toInt, toBitVec_ofNat_toNat, BitVec.and_assoc,
      BitVec.and_self, BitVec.setWidth_eq]
    rfl) h

theorem Step.ldrLo12Sym {dst base : XReg} {md : SymModifier} {sym : Kraken.Label} {slot : Int64}
    (hk : p[k]? = some (Emit.ldr dst base (.lo12 (.sym md sym))))
    (hs : R.symbol? md sym = some slot) (hb : (s.regs.getXReg base).toBitVec = pageOf slot)
    {v : UInt64} {Rest : DataMem → Prop} (hm : s.dmem =⋆ Eq (v.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst v.toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.next hk (fun _ _ _ => by
    simp only [Emit.ldr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
      Kraken.Effects.All, AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
      getRegOrSp_reg, hb, ConstExpr.interp!, SymbolResolver.symbol!_of_symbol? hs,
      ofInt_int64_toInt, pageOf]
    rw [ofInt_signed_add, ofInt_int64_toInt, page_add_lo12_bv,
      load_sep s _ _ _ v.toBytes Rest hm (UInt64.toBytes_length _)]
    simp only [Kraken.Effects.All_require_read_access, MachineData.setRegOrZr, setRegOrZr_low_reg,
      load_bytes_u, BitVec.setWidth_eq]) h

theorem Step.addLo12Sym {dst src : XReg} {md : SymModifier} {sym : Kraken.Label} {slot : Int64}
    (hk : p[k]? = some (Emit.addImm dst src (.lo12 (.sym md sym))))
    (hs : R.symbol? md sym = some slot) (hb : (s.regs.getXReg src).toBitVec = pageOf slot)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst slot.toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.next hk (fun _ _ _ => by
    simp only [Emit.addImm, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
      Kraken.Effects.All, ExtOrImmReg.interp, ConstExpr.interp!,
      SymbolResolver.symbol!_of_symbol? hs, MachineData.setRegOrSp, setRegOrSp_low_reg,
      getRegOrSp_low_reg, BitVec.setWidth_eq, hb, ofInt_int64_toInt, pageOf]
    rw [page_add_lo12_bv]) h

theorem Step.addReg {dst n m : XReg} (hk : p[k]? = some (Emit.addReg dst n m))
    (h : Step.Run R p post
      ⟨{ s with
          regs := s.regs.setXReg dst ((s.regs.getXReg n).toBitVec + (s.regs.getXReg m).toBitVec) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.next hk (fun _ _ _ => by
    simp only [Emit.addReg, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
      Kraken.Effects.All, ShiftRegExpr.interp, MachineData.setRegOrZr, setRegOrZr_low_reg,
      getRegOrZr_low_reg, BitVec.setWidth_eq]
    simp) h

theorem Step.blrTlsdesc {sym : Kraken.Label} {r : XReg} (hk : p[k]? = some (Emit.blrTlsdesc sym r))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg .X30 (p.toExecutable.addrOf (k + 1)).toBitVec },
        Int64.ofBitVec (s.regs.getXReg r).toBitVec⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.jump hk (fun _ _ _ => by
    simp only [Emit.blrTlsdesc, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
      Kraken.Effects.All, MachineData.setRegOrZr, setRegOrZr_low_reg, getRegOrZr_low_reg,
      BitVec.setWidth_eq, ofInt_int64_toInt, ofInt_signed]) h

theorem getXReg_setXReg_toBitVec (rs : Reg64s) (r : XReg) (v : BitVec 64) :
    ((rs.setXReg r v).getXReg r).toBitVec = v := by
  rw [getXReg_setXReg_self]

theorem initialExec_at {sym : Kraken.Label} {dst tmp : XReg} (htd : tmp ≠ dst)
    (hk : Frame.CodeAt p k (Emit.initialExecSeq sym dst tmp))
    {slot o : Int64} (hs : R.symbol? .gottprel sym = some slot) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (o.toUInt64.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := (s.regs.setXReg tmp s.tpidrEL0.toBitVec).setXReg dst (o.toBitVec +
          s.tpidrEL0.toBitVec) }, p.toExecutable.addrOf (k + 4)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.adrpSym (codeAt_get hk (i := 0) (by simp [Emit.initialExecSeq])) hs ?_
  refine Step.ldrLo12Sym (codeAt_get hk (i := 1) (by simp [Emit.initialExecSeq])) hs
    (getXReg_setXReg_toBitVec _ _ _) hm ?_
  refine Step.mrsTp (codeAt_get hk (i := 2) (by simp [Emit.initialExecSeq])) ?_
  refine Step.addReg (codeAt_get hk (i := 3) (by simp [Emit.initialExecSeq])) ?_
  simp only [getXReg_setXReg_ne _ _ (Ne.symm htd), getXReg_setXReg_toBitVec, setXReg_overwrite]
  rw [setXReg_comm _ _ _ (Ne.symm htd), setXReg_overwrite]
  exact h

theorem descriptorOut_at {sym : Kraken.Label} {dst : XReg}
    (hk : Frame.CodeAt p k (Emit.descriptorSeq sym dst))
    {desc fn : Int64} (hs : R.symbol? .tlsdesc sym = some desc) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (fn.toUInt64.At desc.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with
          regs := ((s.regs.setXReg .X1 fn.toBitVec).setXReg .X0 desc.toBitVec).setXReg .X30
            (p.toExecutable.addrOf (k + 4)).toBitVec }, fn⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.adrpSym (codeAt_get hk (i := 0) (by simp [Emit.descriptorSeq])) hs ?_
  refine Step.ldrLo12Sym (codeAt_get hk (i := 1) (by simp [Emit.descriptorSeq])) hs
    (getXReg_setXReg_toBitVec s.regs .X0 _) hm ?_
  refine Step.addLo12Sym (codeAt_get hk (i := 2) (by simp [Emit.descriptorSeq])) hs (by
    rw [getXReg_setXReg_ne _ _ (by decide), getXReg_setXReg_toBitVec]) ?_
  refine Step.blrTlsdesc (codeAt_get hk (i := 3) (by simp [Emit.descriptorSeq])) ?_
  rw [getXReg_setXReg_ne _ _ (by decide), getXReg_setXReg_toBitVec,
    setXReg_comm _ _ _ (show XReg.X0 ≠ .X1 by decide), setXReg_overwrite]
  exact h

theorem descriptorBack_at {sym : Kraken.Label} {dst : XReg}
    (hk : Frame.CodeAt p k (Emit.descriptorSeq sym dst)) {t : MachineData}
    (h : Step.Run R p post
      ⟨{ t with
          regs := (t.regs.setXReg .X1 t.tpidrEL0.toBitVec).setXReg dst
            ((t.regs.getXReg .X0).toBitVec + t.tpidrEL0.toBitVec) },
        p.toExecutable.addrOf (k + 6)⟩) :
    Step.Run R p post ⟨t, p.toExecutable.addrOf (k + 4)⟩ := by
  refine Step.mrsTp (codeAt_get hk (i := 4) (by simp [Emit.descriptorSeq])) ?_
  refine Step.addReg (codeAt_get hk (i := 5) (by simp [Emit.descriptorSeq])) ?_
  rw [getXReg_setXReg_ne _ _ (by decide), getXReg_setXReg_toBitVec]
  exact h

/-! ## The references -/

theorem refs_localExecSeq (sym : Kraken.Label) (dst : XReg) (a : Int64) :
    progRefs (M := machine) (Emit.localExecSeq sym dst a) = [(.tprel, sym), (.tprel, sym)] := by
  unfold Emit.localExecSeq Emit.tprelOf
  split <;> rfl

theorem refs_initialExecSeq (sym : Kraken.Label) (dst tmp : XReg) :
    progRefs (M := machine) (Emit.initialExecSeq sym dst tmp) =
      [(.gottprel, sym), (.gottprel, sym)] := rfl

theorem refs_descriptorSeq (sym : Kraken.Label) (dst : XReg) :
    progRefs (M := machine) (Emit.descriptorSeq sym dst) =
      [(.tlsdesc, sym), (.tlsdesc, sym), (.tlsdesc, sym), (.tlsdesc, sym)] := rfl

theorem keepsSp_localExecSeq (sym : Kraken.Label) (dst : XReg) (a : Int64) :
    keepsSpB (Emit.localExecSeq sym dst a) = true := rfl

theorem keepsSp_initialExecSeq (sym : Kraken.Label) (dst tmp : XReg) :
    keepsSpB (Emit.initialExecSeq sym dst tmp) = true := rfl

theorem keepsSp_descriptorSeq (sym : Kraken.Label) (dst : XReg) :
    keepsSpB (Emit.descriptorSeq sym dst) = true := rfl

theorem codeAt_of_sub {c W : Code} [Layout c] [Layout W] {i : Nat} (h : Sub c W i) :
    Frame.CodeAt W i c := fun j hj => by
  rw [h.get j hj, List.getElem?_eq_getElem hj]

/-- A resolver that agrees with the model on a key gives the model's value. -/
theorem symbol?_of_agrees {R : SymbolResolver} {M : LinkModel} {ks : List (SymModifier × Kraken.Label)}
    (h : AgreesOn (M := machine) R M.resolver ks) {md : SymModifier} {l : Kraken.Label}
    (hk : (md, l) ∈ ks) : ∃ v, M.resolver.symbol? md l = some v ∧ R.symbol? md l = some v := by
  obtain ⟨hp, he⟩ := h _ hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp
  exact ⟨v, hv, he.trans hv⟩

theorem tprel_inRange {o a : Int64} {P : Int}
    (h : Encode.RelocKind.tlsleAddTprelHi12.InRange (o.toInt + a.toInt) P) :
    0 ≤ (o + a).toInt ∧ (o + a).toInt < 2 ^ 24 := by
  simp only [Encode.RelocKind.InRange, Encode.RelocKind.Fits, Encode.RelocKind.value_eq_bmod,
    Encode.RelocKind.exact] at h
  rw [Int64.toInt_add]
  exact h

/-! ## The static blocks as linked fragments -/

/-- What a static block leaves, from `s`, at its end `fin`: `dst` holds the symbol's address in
the thread `th` plus `a`, and memory is unchanged. -/
def StaticPost (M : LinkModel) (th : ThreadTls) (sym : Kraken.Label) (dst : XReg) (a fin : Int64)
    (s : MachineData) (st : MachineState) : Prop :=
  st.pc = fin ∧ (∃ t, M.tlsAddr th sym = some t ∧ st.data.regs.getXReg dst = (t + a).toUInt64) ∧
    memory st.data = memory s

theorem agree_setXReg {rs : List XReg} {r : XReg} (hr : r ∈ rs) (s : MachineData) (v : BitVec 64) :
    ({ xregs := rs } : Clobbers).Agree s { s with regs := s.regs.setXReg r v } :=
  ⟨fun _ hr' => getXReg_setXReg_ne _ _ (fun h => hr' (h ▸ hr)), fun _ => SP_setXReg .., fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- **Local-exec**, as a linked fragment: `mrs Xd, tpidr_el0; add Xd, Xd, :tprel_hi12:sym+a,
lsl #12; add Xd, Xd, :tprel_lo12_nc:sym+a`. -/
def localExec (M : LinkModel) (sym : Kraken.Label) (dst : XReg) (a : Int64) : Linked ThreadTls where
  prog := Emit.localExecSeq sym dst a
  clobbers := { xregs := [dst] }
  externs := []
  pre lv _ th s := th.Wf M.toLinkCore ∧ s.tpidrEL0 = th.tp.toUInt64 ∧
    ∃ o, M.tprel sym = some o ∧
      Encode.RelocKind.tlsleAddTprelHi12.InRange (o.toInt + a.toInt)
        (addrIn (Emit.localExecSeq sym dst a) lv 1).toInt
  post lv _ th s st := StaticPost M th sym dst a (addrIn (Emit.localExecSeq sym dst a) lv 3) s st
  req R := AgreesOn (M := machine) R M.resolver (progRefs (M := machine) (Emit.localExecSeq sym dst a))
  spec R hreq W _ i lv hsub A th _ s hs := by
    obtain ⟨hwf, htp, o, ho, hr⟩ := hs
    obtain ⟨h0, h1⟩ := tprel_inRange hr
    obtain ⟨v, hv, hRv⟩ := symbol?_of_agrees hreq (md := .tprel) (l := sym)
      (by rw [refs_localExecSeq]; simp)
    have hvo : v = o := by
      rw [LinkModel.resolver_tprel, ho] at hv; exact (Option.some.inj hv).symm
    subst hvo
    have hend := hsub.addr 3 (by simp [Emit.localExecSeq])
    refine localExec_at (codeAt_of_sub hsub) hRv h0 h1 (.done _ ⟨⟨?_, ?_, rfl⟩, ?_⟩)
    · exact hend.symm
    · refine ⟨th.tp + v, LinkModel.tlsAddr_of_tprel hwf ho, ?_⟩
      rw [getXReg_setXReg_self, htp]
      apply UInt64.toBitVec_inj.mp
      simp [Int64.toBitVec_add, BitVec.add_assoc]
    · exact agree_setXReg (List.mem_singleton_self _) s _

theorem agree_setXReg₂ {rs : List XReg} {r r' : XReg} (hr : r ∈ rs) (hr' : r' ∈ rs)
    (s : MachineData) (v v' : BitVec 64) :
    ({ xregs := rs } : Clobbers).Agree s
      { s with regs := (s.regs.setXReg r' v').setXReg r v } :=
  ⟨fun x hx => by
      have h1 : x ≠ r := fun h => hx (h ▸ hr)
      have h2 : x ≠ r' := fun h => hx (h ▸ hr')
      exact (getXReg_setXReg_ne _ _ h1).trans (getXReg_setXReg_ne _ _ h2),
    fun _ => by rw [SP_setXReg, SP_setXReg], fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- **Initial-exec**, as a linked fragment: `adrp Xd, :gottprel:sym;
ldr Xd, [Xd, :gottprel_lo12:sym]; mrs Xtmp, tpidr_el0; add Xd, Xd, Xtmp`. -/
def initialExec (M : LinkModel) (sym : Kraken.Label) (dst tmp : XReg) : Linked ThreadTls where
  prog := Emit.initialExecSeq sym dst tmp
  clobbers := { xregs := [dst, tmp] }
  externs := []
  pre _ _ th s := tmp ≠ dst ∧ th.Wf M.toLinkCore ∧ s.tpidrEL0 = th.tp.toUInt64 ∧
    ∃ o, M.tprel sym = some o ∧ ∃ Rest, s.dmem =⋆ M.GotTprelFilled sym o ⋆ Rest
  post lv _ th s st := StaticPost M th sym dst 0 (addrIn (Emit.initialExecSeq sym dst tmp) lv 4) s st
  req R := AgreesOn (M := machine) R M.resolver (progRefs (M := machine) (Emit.initialExecSeq sym dst tmp))
  spec R hreq W _ i lv hsub A th _ s hs := by
    obtain ⟨htd, hwf, htp, o, ho, Rest, hm⟩ := hs
    obtain ⟨slot, hv, hRv⟩ := symbol?_of_agrees hreq (md := .gottprel) (l := sym)
      (by rw [refs_initialExecSeq]; simp)
    rw [LinkModel.resolver_gottprel] at hv
    rw [M.gotTprelFilled_eq hv] at hm
    have hend := hsub.addr 4 (by simp [Emit.initialExecSeq])
    refine initialExec_at htd (codeAt_of_sub hsub) hRv hm (.done _ ⟨⟨?_, ?_, rfl⟩, ?_⟩)
    · exact hend.symm
    · refine ⟨th.tp + o, LinkModel.tlsAddr_of_tprel hwf ho, ?_⟩
      rw [getXReg_setXReg_self, htp]
      apply UInt64.toBitVec_inj.mp
      simp [BitVec.add_comm]
    · exact agree_setXReg₂ (by simp) (by simp) s _ _

theorem localExec_fallsThrough (M : LinkModel) (sym : Kraken.Label) (dst : XReg) (a : Int64) :
    (localExec M sym dst a).FallsThrough :=
  fun _ _ _ _ _ h => h.1

theorem initialExec_fallsThrough (M : LinkModel) (sym : Kraken.Label) (dst tmp : XReg) :
    (initialExec M sym dst tmp).FallsThrough :=
  fun _ _ _ _ _ h => h.1

/-- **Discharging local-exec's requirement** at the model's own resolver: its one key,
`(:tprel:, sym)`, has a value in the model. -/
theorem localExec_req {M : LinkModel} {sym : Kraken.Label} (h : (M.tprel sym).isSome)
    (dst : XReg) (a : Int64) : (localExec M sym dst a).req M.resolver :=
  AgreesOn.of_eq rfl fun k hk => by
    change k ∈ progRefs (M := machine) (Emit.localExecSeq sym dst a) at hk
    rw [refs_localExecSeq] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hk
    subst hk
    exact h

/-- **Discharging initial-exec's requirement** at the model's own resolver: its one key,
`(:gottprel:, sym)`, has a value in the model. -/
theorem initialExec_req {M : LinkModel} {sym : Kraken.Label} (h : (M.gottprel sym).isSome)
    (dst tmp : XReg) : (initialExec M sym dst tmp).req M.resolver :=
  AgreesOn.of_eq rfl fun k hk => by
    change k ∈ progRefs (M := machine) (Emit.initialExecSeq sym dst tmp) at hk
    rw [refs_initialExecSeq] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hk
    subst hk
    exact h

/-- **Local-exec, aligned** (`Linked.toAligned`): from an aligned state its runs are aligned
runs of the unit, ending with `sp` unchanged. -/
theorem localExec_aligned (M : LinkModel) (sym : Kraken.Label) (dst : XReg) (a : Int64)
    (R : SymbolResolver) (hreq : (localExec M sym dst a).req R) (W : Code) [WellFormedLayout W]
    (i : Nat) (lv : WellFormedLayout (Emit.localExecSeq sym dst a))
    (hsub : @Sub _ _ (Emit.localExecSeq sym dst a) lv.toLayout W _ i) (A : Kraken.Label → Int64)
    (th : ThreadTls) (s : MachineData) (hpre : (localExec M sym dst a).pre lv A th s)
    (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver W.toExecutable R))
      (fun st => ((localExec M sym dst a).post lv A th s st ∧
          Clobbers.Agree { xregs := [dst] } s st.data) ∧ st.data.regs.SP = s.regs.SP)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  Linked.toAligned (localExec M sym dst a) (keepsSp_localExecSeq sym dst a) R hreq W i lv hsub A
    th (fun _ h => nomatch h) s hpre ha

/-- **Initial-exec, aligned** (`Linked.toAligned`). -/
theorem initialExec_aligned (M : LinkModel) (sym : Kraken.Label) (dst tmp : XReg)
    (R : SymbolResolver) (hreq : (initialExec M sym dst tmp).req R) (W : Code)
    [WellFormedLayout W] (i : Nat) (lv : WellFormedLayout (Emit.initialExecSeq sym dst tmp))
    (hsub : @Sub _ _ (Emit.initialExecSeq sym dst tmp) lv.toLayout W _ i)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hpre : (initialExec M sym dst tmp).pre lv A th s) (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver W.toExecutable R))
      (fun st => ((initialExec M sym dst tmp).post lv A th s st ∧
          Clobbers.Agree { xregs := [dst, tmp] } s st.data) ∧ st.data.regs.SP = s.regs.SP)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  Linked.toAligned (initialExec M sym dst tmp) (keepsSp_initialExecSeq sym dst tmp) R hreq W i lv
    hsub A th (fun _ h => nomatch h) s hpre ha

/-! ### `Tls.address`, static models -/

/-- The linked fragment of `Tls.access` for a static model (local-exec, initial-exec): see
`address_static_correct`. Under the dynamic models the access is the descriptor call
(`address_generalDynamic`), which is not a linked fragment, and this is not its code. -/
def staticAccess (M : LinkModel) (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst tmp : XReg) (iePic : Bool := false) : Linked ThreadTls :=
  match Tls.model cm syms sym iePic with
  | .initialExec => initialExec M sym dst tmp
  | _ => localExec M sym dst 0

/-- **`Tls.address`, static models** (`A = 0`): when `Tls.access` picks local-exec or initial-exec
(always in an executable, for a name that is not undefined weak: `Tls.model_exec`), its code and
clobbers are those of the linked fragment `staticAccess`, whose requirement is agreement with
the model on the code's references, and whose postcondition leaves the symbol's address in this
thread in the access's result register, with memory unchanged, at the end of the code. -/
theorem address_static_correct (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec) :
    let a := Tls.access cm syms sym dst tmp iePic
    let L := staticAccess M cm syms sym dst tmp iePic
    L.prog = a.code ∧ L.clobbers = a.clobbers ∧ L.externs = [] ∧
      (∀ R, L.req R = AgreesOn (M := machine) R M.resolver (progRefs (M := machine) a.code)) ∧
      L.FallsThrough ∧
      ∀ lv A th s st, L.post lv A th s st →
        StaticPost M th sym a.result 0 (addrIn L.prog lv L.prog.length) s st := by
  intro a L
  simp only [a, L, Tls.access, staticAccess] at hm ⊢
  rcases hm with h | h <;> rw [h] <;>
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h⟩

/-! ## The descriptor call -/

theorem tlsDescReady_setRegs {M : LinkModel} {th : ThreadTls} {l : Kraken.Label} {fn arg : Int64}
    {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop} {s : MachineData}
    (h : M.TlsDescReady th l fn arg n R' Lp s) (r : Reg64s) (hsp : r.SP = s.regs.SP) :
    M.TlsDescReady th l fn arg n R' Lp { s with regs := r } := by
  unfold LinkModel.TlsDescReady at *
  simp only [hsp]
  exact h

theorem agree_setXReg₃ {rs : List XReg} {r r' r'' : XReg} (hr : r ∈ rs) (hr' : r' ∈ rs)
    (hr'' : r'' ∈ rs) (s : MachineData) (v v' v'' : BitVec 64) :
    ({ xregs := rs } : Clobbers).Agree s
      { s with regs := ((s.regs.setXReg r'' v'').setXReg r' v').setXReg r v } :=
  ⟨fun x hx => by
      have h1 : x ≠ r := fun h => hx (h ▸ hr)
      have h2 : x ≠ r' := fun h => hx (h ▸ hr')
      have h3 : x ≠ r'' := fun h => hx (h ▸ hr'')
      exact (getXReg_setXReg_ne _ _ h1).trans
        ((getXReg_setXReg_ne _ _ h2).trans (getXReg_setXReg_ne _ _ h3)),
    fun _ => by rw [SP_setXReg, SP_setXReg, SP_setXReg], fun _ => rfl, fun _ => rfl, fun _ => rfl,
    rfl, rfl⟩

theorem X_eq_getXReg_X0 (r : Reg64s) : r.X0 = r.getXReg .X0 := rfl
theorem X_eq_getXReg_X1 (r : Reg64s) : r.X1 = r.getXReg .X1 := rfl
theorem X_eq_getXReg_X30 (r : Reg64s) : r.X30 = r.getXReg .X30 := rfl

/-- The clobbers of the descriptor access (`Tls.clobbersOf .generalDynamic`): the resolver's
summary and `dst`. -/
abbrev descClobbers (dst : XReg) : Clobbers := LinkModel.tlsDescClobbers ∪ { xregs := [dst] }

/-- `generalDynamic_runs` from the two runs of the sequence's pieces: `hout`, its first four
instructions from the start to the resolver function `fn` read from the descriptor `desc`, and
`hback`, its last two from the return address to the end. Shared by the symbolic unit
(`descriptorOut_at`, `descriptorBack_at`) and the linked image (`generalDynamic_linked_runs`). -/
theorem generalDynamic_runs_of (M : LinkModel) (sym : Kraken.Label) (dst : XReg)
    (R : SymbolResolver) (W : Code) [WellFormedLayout W] (i : Nat) {desc : Int64}
    (hv : M.tlsdesc sym = some desc)
    (hret : (W.toExecutable.addrOf (i + 4)).toBitVec.toNat % 4 = 0)
    (hout : ∀ {post : MachineState → Prop} {s : MachineData} {fn : Int64} {Rest : DataMem → Prop},
      (s.dmem =⋆ Eq (fn.toUInt64.At desc.toBitVec) ⋆ Rest) →
      Step.Run R W post
        ⟨{ s with
            regs := ((s.regs.setXReg .X1 fn.toBitVec).setXReg .X0 desc.toBitVec).setXReg .X30
              (W.toExecutable.addrOf (i + 4)).toBitVec }, fn⟩ →
      Step.Run R W post ⟨s, W.toExecutable.addrOf i⟩)
    (hback : ∀ {post : MachineState → Prop} {t : MachineData},
      Step.Run R W post
        ⟨{ t with
            regs := (t.regs.setXReg .X1 t.tpidrEL0.toBitVec).setXReg dst
              ((t.regs.getXReg .X0).toBitVec + t.tpidrEL0.toBitVec) },
          W.toExecutable.addrOf (i + 6)⟩ →
      Step.Run R W post ⟨t, W.toExecutable.addrOf (i + 4)⟩)
    (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop) (Lp : BitVec 64 → Prop)
    (s : MachineData) (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf (i + 4)
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf (i + 6) ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, W.toExecutable.addrOf i⟩ := by
  intro ret
  have hm := hs.2.2.2.2.2.2.2.1
  rw [M.tlsDescFilled_eq hv] at hm
  simp only [Std.ExtHashMap.sep_assoc] at hm
  have hsp3 : ∀ (v v' v'' : BitVec 64),
      (((s.regs.setXReg .X1 v'').setXReg .X0 v').setXReg .X30 v).SP = s.regs.SP := fun _ _ _ => by
    rw [SP_setXReg, SP_setXReg, SP_setXReg]
  refine hout hm (.done _ ⟨⟨rfl, ⟨desc, hv, ?_⟩, ?_, hret, tlsDescReady_setRegs hs _
    (hsp3 _ _ _)⟩, ?_, agree_setXReg₃ (by simp) (by simp) (by simp) s _ _ _, rfl, ?_⟩)
  · simp only [X_eq_getXReg_X0, getXReg_setXReg_ne _ _ (show XReg.X0 ≠ .X30 by decide),
      getXReg_setXReg_self]; rfl
  · simp only [X_eq_getXReg_X30, getXReg_setXReg_self]; rfl
  · simp only [X_eq_getXReg_X1, getXReg_setXReg_ne _ _ (show XReg.X1 ≠ .X30 by decide),
      getXReg_setXReg_ne _ _ (show XReg.X1 ≠ .X0 by decide), getXReg_setXReg_self]; rfl
  · intro th' t' hret
    obtain ⟨hpc, -, -, ⟨a, ha, hx0⟩, hag, -⟩ := hret
    obtain ⟨td, pc⟩ := t'
    simp only at hpc
    subst hpc
    refine hback (.done _ ⟨rfl, ⟨a, ha, ?_⟩, ?_, rfl⟩)
    · have htp : td.tpidrEL0 = th.tp.toUInt64 := hag.2.2.2.2.2.2.trans hs.1
      simp only at hx0
      rw [getXReg_setXReg_self, ← X_eq_getXReg_X0, hx0, htp]
      apply UInt64.toBitVec_inj.mp
      simp [BitVec.sub_add_cancel]
    · have h1 := agree_setXReg₃ (rs := [.X0, .X1, .X30]) (r := .X30) (r' := .X0) (r'' := .X1) (by simp) (by simp) (by simp) s
        ((List.toExecutable W).addrOf (i + 4)).toBitVec desc.toBitVec fn.toBitVec
      have h3 := agree_setXReg₂ (rs := [dst, .X1]) (r := dst) (r' := .X1) (by simp) (by simp) td
        ((td.regs.getXReg XReg.X0).toBitVec + td.tpidrEL0.toBitVec) td.tpidrEL0.toBitVec
      refine Clobbers.Agree.mono ?_ ((h1.trans hag).trans h3)
      refine ⟨fun r hr => ?_, by simp, by simp [LinkModel.tlsDescClobbers],
        by simp [LinkModel.tlsDescClobbers], by simp [LinkModel.tlsDescClobbers]⟩
      simp only [Clobbers.union_xregs, LinkModel.tlsDescClobbers, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr ⊢
      rcases hr with (h | h) | h | h <;> simp_all

/-- `generalDynamic_runs` with the return address's alignment as the premise. -/
theorem generalDynamic_runs_ret (M : LinkModel) (sym : Kraken.Label) (dst : XReg)
    (R : SymbolResolver)
    (hreq : AgreesOn (M := machine) R M.resolver
      (progRefs (M := machine) (Emit.descriptorSeq sym dst)))
    (W : Code) [WellFormedLayout W] (i : Nat) (hk : Frame.CodeAt W i (Emit.descriptorSeq sym dst))
    (hret : (W.toExecutable.addrOf (i + 4)).toBitVec.toNat % 4 = 0)
    (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop) (Lp : BitVec 64 → Prop)
    (s : MachineData) (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf (i + 4)
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf (i + 6) ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, W.toExecutable.addrOf i⟩ := by
  obtain ⟨desc, hv, hRv⟩ := symbol?_of_agrees hreq (md := .tlsdesc) (l := sym)
    (by rw [refs_descriptorSeq]; simp)
  rw [LinkModel.resolver_tlsdesc] at hv
  exact generalDynamic_runs_of M sym dst R W i hv hret (fun hm h => descriptorOut_at hk hRv hm h)
    (fun h => descriptorBack_at hk h) th fn arg n R' Lp s hs

/-- The descriptor sequence's return address, the address of its fifth instruction, is 4-aligned
when the unit's instructions are. -/
theorem descriptorSeq_ret_aligned {W : Code} [Layout W] {i : Nat} {sym : Kraken.Label} {dst : XReg}
    (hk : Frame.CodeAt W i (Emit.descriptorSeq sym dst))
    (hal : ∀ j ins, W[j]? = some (.instr ins) → (W.toExecutable.addrOf j).toBitVec.toNat % 4 = 0) :
    (W.toExecutable.addrOf (i + 4)).toBitVec.toNat % 4 = 0 :=
  hal _ _ (hk 4 (by simp [Emit.descriptorSeq]))

/-- **The descriptor call, at the call boundary.** From a state `s` at the start of the sequence
`Emit.descriptorSeq sym dst` (at index `i` of the unit `W`, linked against a resolver `R` that
agrees with the model on its references), ready for the call (`TlsDescReady`), the run reaches
the resolver function `fn` in a state where the call's entry premise holds (`TlsDescEntry`: `x0`
the descriptor `desc`, `x30` the return address `ret`, the end of the `blr`), having changed only
`x0`, `x1` (`fn`) and `x30`. Then from **every** return state `t'` the resolver's contract allows
(`TlsDescRet`), the rest of the sequence reaches its end with `dst` holding the symbol's address
in the thread `th'` the resolver returns in, having changed only the descriptor access's clobbers
(`descClobbers`) since `s`, and memory as the resolver left it. Such a return exists from every
entry state (`LinkModel.tlsDescRet_of_entry`), so the second part is never vacuous. -/
theorem generalDynamic_runs (M : LinkModel) (sym : Kraken.Label) (dst : XReg) (R : SymbolResolver)
    (hreq : AgreesOn (M := machine) R M.resolver
      (progRefs (M := machine) (Emit.descriptorSeq sym dst)))
    (W : Code) [WellFormedLayout W] (i : Nat) (hk : Frame.CodeAt W i (Emit.descriptorSeq sym dst))
    (hal : ∀ j ins, W[j]? = some (.instr ins) → (W.toExecutable.addrOf j).toBitVec.toNat % 4 = 0)
    (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop) (Lp : BitVec 64 → Prop)
    (s : MachineData) (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf (i + 4)
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf (i + 6) ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, W.toExecutable.addrOf i⟩ :=
  generalDynamic_runs_ret M sym dst R hreq W i hk (descriptorSeq_ret_aligned hk hal) th fn arg n
    R' Lp s hs

/-- **`Tls.address`, the descriptor**: when `Tls.access` picks a dynamic model (under `pic`
without `iePic`), its code is the descriptor sequence of `generalDynamic_runs`, its clobbers are
that theorem's, and its result is `dst`. -/
theorem address_generalDynamic (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst tmp : XReg) (iePic : Bool)
    (h : (Tls.access cm syms sym dst tmp iePic).isCall = true) :
    (Tls.access cm syms sym dst tmp iePic).code = Emit.descriptorSeq sym dst ∧
      (Tls.access cm syms sym dst tmp iePic).clobbers = descClobbers dst ∧
      (Tls.access cm syms sym dst tmp iePic).result = dst := by
  simp only [Tls.Access.isCall, Tls.access, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;>
    exact ⟨by simp [Tls.access, h, Emit.tlsAddrSeq], by simp [Tls.access, h, Tls.clobbersOf], rfl⟩

/-! ### Aligned -/

theorem toExecutable_spFreeWF (W : Code) [WellFormedLayout W] :
    @Kraken.Program.toExecutable _ _ (W.map spFree) (spFreeWF W).toLayout =
      spFreeExec W.toExecutable :=
  toExecutable_spFree W

/-- Code that keeps `sp` is unchanged in `W.map spFree`. -/
theorem codeAt_spFree {W c : Code} {i : Nat} (hk : Frame.CodeAt W i c) (hc : keepsSpB c = true) :
    Frame.CodeAt (W.map spFree) i c := fun j hj => by
  rw [List.getElem?_map, hk j hj, Option.map_some,
    spFree_of_keepsSp (List.all_eq_true.mp hc _ (List.getElem_mem hj))]

/-- **The descriptor call, aligned**: `generalDynamic_runs` for aligned runs (`alignedStep`, the
machine of the frame contracts), from an aligned state (`TlsDescReady` says `sp` is aligned) to
the call, and from every return state the resolver's contract allows to the end. Each run ends
with `sp` as it started. -/
theorem generalDynamic_runs_aligned (M : LinkModel) (sym : Kraken.Label) (dst : XReg)
    (R : SymbolResolver)
    (hreq : AgreesOn (M := machine) R M.resolver
      (progRefs (M := machine) (Emit.descriptorSeq sym dst)))
    (W : Code) [WellFormedLayout W] (i : Nat) (hk : Frame.CodeAt W i (Emit.descriptorSeq sym dst))
    (hal : ∀ j ins, W[j]? = some (.instr ins) → (W.toExecutable.addrOf j).toBitVec.toNat % 4 = 0)
    (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop) (Lp : BitVec 64 → Prop)
    (s : MachineData) (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf (i + 4)
    Eventually (alignedStep (Executable.withResolver W.toExecutable R))
      (fun st => (M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Eventually (alignedStep (Executable.withResolver W.toExecutable R))
            (fun st' => (st'.pc = W.toExecutable.addrOf (i + 6) ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) ∧
              st'.data.regs.SP = t'.data.regs.SP) t') ∧
        st.data.regs.SP = s.regs.SP)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  intro ret
  letI := spFreeWF W
  have hret : ((W.map spFree).toExecutable.addrOf (i + 4)).toBitVec.toNat % 4 = 0 := by
    simp only [toExecutable_spFreeWF, addrOf_spFreeExec]; exact descriptorSeq_ret_aligned hk hal
  have h := generalDynamic_runs_ret M sym dst R hreq (W.map spFree) i
    (codeAt_spFree hk (keepsSp_descriptorSeq sym dst)) hret th fn arg n R' Lp s hs
  simp only [Step.Run, toExecutable_spFreeWF, addrOf_spFreeExec, withResolver_spFreeExec] at h
  refine eventually_weaken _ _ _ _ ?_
    (eventually_aligned (fun st _ => step1_spFree st) h hs.2.2.2.2.2.1)
  rintro st ⟨⟨he, hx1, hag, hmem, hback⟩, hsp⟩
  refine ⟨⟨he, hx1, hag, hmem, fun th' t' hret => ?_⟩, hsp⟩
  have hsp' : t'.data.regs.SP = s.regs.SP := (hret.2.2.2.2.1.2.1 rfl).trans hsp
  exact eventually_aligned (fun st _ => step1_spFree st) (hback th' t' hret)
    (by simp only [SpAligned, hsp']; exact hs.2.2.2.2.2.1)

/-! ## The hypotheses can hold

In `sampleModel` (`AArch64Asm.Link.Range`), whose `t` has a static offset (16), an initial-exec
slot and a descriptor, the static blocks' requirements hold at the model's resolver, and their
preconditions hold in its thread `sampleThread`, for every layout and place: local-exec's for
every state whose thread pointer is the thread's, initial-exec's also with the slot filled. For
the descriptor, `tlsDescRet_exists` gives return states. -/

theorem sample_static_hyps (dst tmp : XReg) (htd : tmp ≠ dst) (A : Kraken.Label → Int64) :
    (localExec LinkModel.sampleModel "t" dst 0).req LinkModel.sampleModel.resolver ∧
    (initialExec LinkModel.sampleModel "t" dst tmp).req LinkModel.sampleModel.resolver ∧
    (∀ lv (s : MachineData), s.tpidrEL0 = LinkModel.sampleThread.tp.toUInt64 →
      (localExec LinkModel.sampleModel "t" dst 0).pre lv A LinkModel.sampleThread s) ∧
    (∀ lv (s : MachineData), s.tpidrEL0 = LinkModel.sampleThread.tp.toUInt64 →
      s.dmem = (16 : Int64).toUInt64.At (0x30000 : Int64).toBitVec →
      (initialExec LinkModel.sampleModel "t" dst tmp).pre lv A LinkModel.sampleThread s) := by
  obtain ⟨-, -, hth, htp, hgot, -, -⟩ := LinkModel.sampleModel_hyps
  refine ⟨localExec_req (by rw [htp]; rfl) dst 0, initialExec_req (by rw [hgot]; rfl) dst tmp,
    fun lv s hs => ⟨hth, hs, 16, htp, by
      simp only [Encode.RelocKind.InRange, Encode.RelocKind.Fits, Encode.RelocKind.value_eq_bmod,
        Encode.RelocKind.exact, show Encode.RelocKind.tlsleAddTprelHi12.pcrel = false from rfl,
        Bool.false_eq_true, ite_false]
      decide⟩, fun lv s hs hm => ⟨htd, hth, hs, 16, htp,
      Std.ExtHashMap.emp, ?_⟩⟩
  rw [Std.ExtHashMap.sep_emp, LinkModel.gotTprelFilled_eq _ hgot]
  exact hm.symm

/-! ## The linked image

The sequences as the linker leaves them: each instruction encoded, its fixup resolved under the
link's symbol map, and the words decoded back (`Decode.Inverse.encode_resolveWith_decode`). -/

open Decode (SymMap normaliseCore)


theorem toNat_toBitVec_int64 (x : Int64) : (x.toBitVec.toNat : Int) = x.toInt % 2 ^ 64 := by
  have := BitVec.toInt_eq_toNat_cond x.toBitVec
  have h2 : x.toInt = x.toBitVec.toInt := rfl
  have h3 := x.toBitVec.isLt
  split at this <;> omega

theorem toInt_ofInt_small {v : Int} (h0 : -2 ^ 63 ≤ v) (h1 : v < 2 ^ 63) : (Int64.ofInt v).toInt = v := by
  rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)

theorem int64_bounds (x : Int64) : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 := by
  have h1 := Int64.toInt_le x
  have h2 := Int64.minValue_le_toInt x
  have e1 : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  have e2 : Int64.minValue.toInt = -2 ^ 63 := by decide
  omega

theorem pageMask (y : BitVec 64) : (y &&& ~~~4095#64).toNat = y.toNat / 4096 * 4096 := by
  have h := BitVec.add_eq_or_of_and_eq_zero (y &&& ~~~4095#64) (y &&& 4095#64) (by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases (4095#64)[i] <;> simp)
  rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes] at h
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, toNat_and_4095] at h2
  have := y.isLt
  have := (y &&& ~~~4095#64).isLt
  omega

theorem lo12_toBitVec (x : Int64) :
    (Int64.ofInt (Int.bmod x.toInt (2 ^ 64) % 4096)).toBitVec = x.toBitVec &&& 4095#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_4095]
  have h := toNat_toBitVec_int64 x
  have hb : Int.bmod x.toInt (2 ^ 64) = x.toInt := by
    have := int64_bounds x
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hb]
  have h3 := toNat_toBitVec_int64 (Int64.ofInt (x.toInt % 4096))
  rw [toInt_ofInt_small (by omega) (by omega)] at h3
  omega

theorem adrp_page (x pc : Int64) :
    BitVec.ofInt 64 (pc.toInt + (Int64.ofInt (Int.bmod (Encode.page x.toInt - Encode.page pc.toInt) (2 ^ 64))).toInt)
      &&& ~~~4095#64 = pageOf x := by
  apply BitVec.eq_of_toNat_eq
  rw [pageMask, pageOf, pageMask, BitVec.toNat_ofInt, Int64.toInt_ofInt]
  have h := toNat_toBitVec_int64 x
  have e1 : Int64.size = 2 ^ 64 := rfl
  rw [e1, Int.bmod_bmod]
  have e2 := Int.bmod_emod (x := Encode.page x.toInt - Encode.page pc.toInt) (m := 2 ^ 64)
  have hN : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  simp only [Encode.page, hN] at e2 ⊢
  generalize (x.toInt / 4096 * 4096 - pc.toInt / 4096 * 4096).bmod (2 ^ 64) = v at e2 ⊢
  have h5 : 0 ≤ (pc.toInt + v) % 18446744073709551616 := Int.emod_nonneg _ (by decide)
  have h6 := Int.toNat_of_nonneg h5
  omega

/-- A directive as the decoder gives it back from its resolved words at `pc` under `S`
(`normaliseCore`); a directive that is not an instruction unchanged. -/
def normDir (S : SymMap) (pc : Int) : Kraken.AArch64.Directive → Kraken.AArch64.Directive
  | .instr d => .instr (normaliseCore S pc d)
  | d => d

/-- **The linked image holds `c` at `i`.** Each item of `c` is an instruction that encodes, whose
fragment resolves under `S` at the address of its directive in `W`, and `W` has there the
instruction those words decode to. -/
def Resolved (S : SymMap) (W : Kraken.AArch64.Program) [Layout W] (i : Nat) (c : Code) : Prop :=
  ∀ j (h : j < c.length), ∃ d f bs, c[j] = .instr d ∧ Encode.encode d = .ok f ∧
    f.resolveWith S (W.toExecutable.addrOf (i + j)).toInt = .ok bs ∧
    ∃ d', Decode.decodeBytes bs = some d' ∧ W[i + j]? = some (.instr d')

theorem Resolved.get {S : SymMap} {W : Kraken.AArch64.Program} [Layout W] {i : Nat} {c : Code}
    (h : Resolved S W i c) {j : Nat} (hj : j < c.length) :
    W[i + j]? = some (normDir S (W.toExecutable.addrOf (i + j)).toInt c[j]) := by
  obtain ⟨d, f, bs, hc, he, hr, d', hd, hw⟩ := h j hj
  rw [hw, hc]
  rw [Decode.Inverse.encode_resolveWith_decode he hr, Option.some.injEq] at hd
  subst hd
  simp only [normDir, Decode.normalise, he, hr]

theorem Resolved.instr {S : SymMap} {W : Kraken.AArch64.Program} [Layout W] {i : Nat} {c : Code}
    (h : Resolved S W i c) {j : Nat} (hj : j < c.length) :
    ∃ ins, W[i + j]? = some (.instr ins) := by
  obtain ⟨_, _, _, _, _, _, d', _, hw⟩ := h j hj
  exact ⟨d', hw⟩

/-- Under the AArch64 layout (`A64Sized`), the code the image holds at `i` takes 4 bytes per
instruction: `k` of them from its start end `4 k` bytes on. -/
theorem Resolved.addrOf {S : SymMap} {W : Kraken.AArch64.Program} [Layout W] {i : Nat} {c : Code}
    (h4 : A64Sized W) (h : Resolved S W i c) {k : Nat} (hk : k ≤ c.length) :
    W.toExecutable.addrOf (i + k) = W.toExecutable.addrOf i + Int64.ofNat (4 * k) :=
  addrOf_instrs h4 i fun _ hj => h.instr (by omega)


section Linked

variable {R : SymbolResolver} {p : Code} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {S : SymMap}

/-- The address of directive `k`, as the place of its fixups. -/
abbrev pcOf (p : Code) [Layout p] (k : Nat) : Int := (p.toExecutable.addrOf k).toInt

theorem value_page {md : SymModifier} {kd : Encode.RelocKind} (h : Encode.RelocKind.modPage md = some kd)
    (x pc : Int) : Encode.RelocKind.value kd x pc = Int.bmod (Encode.page x - Encode.page pc) (2 ^ 64) := by
  cases md <;> simp only [Encode.RelocKind.modPage, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem value_ld64 {md : SymModifier} {kd : Encode.RelocKind} (h : Encode.RelocKind.modLd64 md = some kd)
    (x : Int) : Encode.RelocKind.value kd x 0 = Int.bmod x (2 ^ 64) := by
  cases md <;> simp only [Encode.RelocKind.modLd64, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem Step.adrpLinked {r : XReg} {md : SymModifier} {sym : Kraken.Label} {kd : Encode.RelocKind}
    {slot : Int64}
    (hk : p[k]? = some (normDir S (pcOf p k) (Emit.adrp r (.pg_hi21 (.sym md sym)))))
    (hmd : Encode.RelocKind.modPage md = some kd) (hs : S kd sym = some slot.toInt)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r (pageOf slot) }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  simp only [normDir, Emit.adrp, Emit.ins, normaliseCore, Decode.normaliseBranch, Decode.adrpTarget,
    hmd, hs, value_page hmd] at hk
  refine Step.next hk (fun _ _ _ => ?_) h
  simp only [Directive.interp, Instr.interp, Operation.interp, Decode.imm, MachineData.setRegOrZr,
    setRegOrZr_low_reg]
  rw [show (0xFFF#64 : BitVec 64) = 4095#64 from rfl, adrp_page]
  rfl

theorem pageOf_add_lo12 (x : Int64) : pageOf x + (x.toBitVec &&& 4095#64) = x.toBitVec := by
  have h := page_add_lo12_bv x
  rwa [toBitVec_ofNat_toNat] at h

theorem Step.ldrLinked {dst base : XReg} {md : SymModifier} {sym : Kraken.Label}
    {kd : Encode.RelocKind} {slot : Int64}
    (hk : p[k]? = some (normDir S (pcOf p k) (Emit.ldr dst base (.lo12 (.sym md sym)))))
    (hmd : Encode.RelocKind.modLd64 md = some kd) (hs : S kd sym = some slot.toInt)
    (hb : (s.regs.getXReg base).toBitVec = pageOf slot)
    {v : UInt64} {Rest : DataMem → Prop} (hm : s.dmem =⋆ Eq (v.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst v.toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold UInt64.At at hm
  simp only [normDir, Emit.ldr, Emit.ins, normaliseCore, Decode.normaliseBranch,
    Decode.normaliseData, Decode.normaliseMem, Decode.normAddrOrLit, Decode.normAddr,
    Decode.lo12Field, hmd, hs, value_ld64 hmd, Decode.imm] at hk
  refine Step.ldr (b := .reg base) (bs := v.toBytes) (Rest := Rest) hk (fun h => nomatch h) ?_ (UInt64.toBytes_length _) ?_
  · simpa only [immAddr_none, getRegOrSp64_reg, hb, lo12_toBitVec, pageOf_add_lo12] using hm
  · simpa only [immWb, setRegOrZr_low_reg, load_bytes_u, BitVec.setWidth_eq] using h

theorem normDir_mrsTp (pc : Int) (dst : XReg) : normDir S pc (Emit.mrsTp dst) = Emit.mrsTp dst := rfl

theorem normDir_addReg (pc : Int) (dst n m : XReg) :
    normDir S pc (Emit.addReg dst n m) = Emit.addReg dst n m := rfl

theorem normDir_blrTlsdesc (pc : Int) (sym : Kraken.Label) (r : XReg) :
    normDir S pc (Emit.blrTlsdesc sym r) = .instr ⟨.W64, .BLR (.low (.reg r) .W64)⟩ := rfl

theorem Step.addDescLinked {dst src : XReg} {sym : Kraken.Label} {slot : Int64}
    (hk : p[k]? = some (normDir S (pcOf p k) (Emit.addImm dst src (.lo12 (.sym .tlsdesc sym)))))
    (hs : S .tlsdescAddLo12 sym = some slot.toInt) (hb : (s.regs.getXReg src).toBitVec = pageOf slot)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst slot.toBitVec }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  simp only [normDir, Emit.addImm, Emit.ins, normaliseCore, Decode.normaliseBranch,
    Decode.normaliseData, Decode.normaliseMem, Decode.normImm, Decode.addImm, Encode.addLo12, hs,
    Int.add_zero, Decode.imm] at hk
  refine Step.add_imm hk ?_
  have hv : Encode.RelocKind.value .tlsdescAddLo12 slot.toInt 0 = Int.bmod slot.toInt (2 ^ 64) := rfl
  simpa only [hv, immValue_S0, ofInt_int64_toInt, lo12_toBitVec, getRegOrSp_low_reg, hb,
    BitVec.setWidth_eq, pageOf_add_lo12, setRegOrSp_low_reg] using h

theorem Step.blrLinked {sym : Kraken.Label} {r : XReg}
    (hk : p[k]? = some (normDir S (pcOf p k) (Emit.blrTlsdesc sym r)))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg .X30 (p.toExecutable.addrOf (k + 1)).toBitVec },
        Int64.ofBitVec (s.regs.getXReg r).toBitVec⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [normDir_blrTlsdesc] at hk
  exact Step.jump hk (fun _ _ _ => by
    simp only [Directive.interp, Instr.interp, Operation.interp,
      Kraken.Effects.All, MachineData.setRegOrZr, setRegOrZr_low_reg, getRegOrZr_low_reg,
      BitVec.setWidth_eq, ofInt_int64_toInt, ofInt_signed]) h

theorem normDir_addImmHi (pc : Int) (sym : Kraken.Label) (dst : XReg) (a : Int64) {x : Int}
    (h : S .tlsleAddTprelHi12 sym = some x) :
    normDir S pc (Emit.addImmHi dst dst (.hi12 (Emit.tprelOf sym a))) =
      Emit.addImmHi dst dst
        (Decode.imm (Encode.RelocKind.value .tlsleAddTprelHi12 (x + a.toInt) 0 / 4096)) := by
  unfold Emit.tprelOf
  split
  · rename_i ha; simp only [beq_iff_eq] at ha; subst ha
    simp [normDir, Emit.addImmHi, Emit.ins, normaliseCore, Decode.normaliseBranch,
      Decode.normaliseData, Decode.normaliseMem, Decode.normImm, Decode.addImm, Encode.tprelOf,
      Encode.linTprel, h]
  · simp [normDir, Emit.addImmHi, Emit.ins, normaliseCore, Decode.normaliseBranch,
      Decode.normaliseData, Decode.normaliseMem, Decode.normImm, Decode.addImm, Encode.tprelOf,
      Encode.linTprel, h]

theorem normDir_addImmLo (pc : Int) (sym : Kraken.Label) (dst : XReg) (a : Int64) {x : Int}
    (h : S .tlsleAddTprelLo12Nc sym = some x) :
    normDir S pc (Emit.addImm dst dst (.lo12 (Emit.tprelOf sym a))) =
      Emit.addImm dst dst
        (Decode.imm (Encode.RelocKind.value .tlsleAddTprelLo12Nc (x + a.toInt) 0 % 4096)) := by
  unfold Emit.tprelOf
  split
  · rename_i ha; simp only [beq_iff_eq] at ha; subst ha
    simp [normDir, Emit.addImm, Emit.ins, normaliseCore, Decode.normaliseBranch,
      Decode.normaliseData, Decode.normaliseMem, Decode.normImm, Decode.addImm, Encode.addLo12,
      Encode.tprelOf, Encode.linTprel, h]
  · simp [normDir, Emit.addImm, Emit.ins, normaliseCore, Decode.normaliseBranch,
      Decode.normaliseData, Decode.normaliseMem, Decode.normImm, Decode.addImm, Encode.addLo12,
      Encode.tprelOf, Encode.linTprel, h]

theorem hi_add_lo {v : Int64} (h0 : 0 ≤ v.toInt) (h1 : v.toInt < 2 ^ 24) :
    BitVec.ofInt 64 ((Int64.ofInt (v.toInt / 4096)).toInt <<< 12) +
      BitVec.ofInt 64 (Int64.ofInt (v.toInt % 4096)).toInt = v.toBitVec := by
  rw [toInt_ofInt_small (by omega) (by omega), toInt_ofInt_small (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hv := toNat_toBitVec_int64 v
  rw [BitVec.toNat_add]
  simp only [Int.shiftLeft_eq, BitVec.toNat_ofInt]
  omega

theorem value_tprel_hi (o a : Int64) :
    Encode.RelocKind.value .tlsleAddTprelHi12 (o.toInt + a.toInt) 0 = (o + a).toInt := by
  rw [Int64.toInt_add]; rfl

theorem value_tprel_lo (o a : Int64) :
    Encode.RelocKind.value .tlsleAddTprelLo12Nc (o.toInt + a.toInt) 0 = (o + a).toInt := by
  rw [Int64.toInt_add]; rfl

theorem localExec_linked_at {sym : Kraken.Label} {dst : XReg} {a o : Int64}
    (hk : Resolved S p k (Emit.localExecSeq sym dst a))
    (hhi : S .tlsleAddTprelHi12 sym = some o.toInt) (hlo : S .tlsleAddTprelLo12Nc sym = some o.toInt)
    (h0 : 0 ≤ (o + a).toInt) (h1 : (o + a).toInt < 2 ^ 24)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg dst (s.tpidrEL0.toBitVec + (o + a).toBitVec) },
        p.toExecutable.addrOf (k + 3)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have k0 := hk.get (j := 0) (by simp [Emit.localExecSeq])
  have k1 := hk.get (j := 1) (by simp [Emit.localExecSeq])
  have k2 := hk.get (j := 2) (by simp [Emit.localExecSeq])
  simp only [Emit.localExecSeq, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero,
    normDir_mrsTp, normDir_addImmHi _ _ _ _ hhi, normDir_addImmLo _ _ _ _ hlo, value_tprel_hi,
    value_tprel_lo] at k0 k1 k2
  refine Step.mrsTp k0 ?_
  refine Step.add_imm k1 ?_
  refine Step.add_imm k2 ?_
  simp only [getRegOrSp_low_reg, setRegOrSp_low_reg, getXReg_setXReg_self, setXReg_overwrite,
    BitVec.setWidth_eq, immValue, BitVec.add_assoc]
  rw [hi_add_lo h0 h1]
  exact h

theorem initialExec_linked_at {sym : Kraken.Label} {dst tmp : XReg} (htd : tmp ≠ dst)
    (hk : Resolved S p k (Emit.initialExecSeq sym dst tmp)) {slot o : Int64}
    (hpg : S .tlsieAdrGottprelPage21 sym = some slot.toInt)
    (hlo : S .tlsieLd64GottprelLo12Nc sym = some slot.toInt) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (o.toUInt64.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := (s.regs.setXReg tmp s.tpidrEL0.toBitVec).setXReg dst (o.toBitVec +
          s.tpidrEL0.toBitVec) }, p.toExecutable.addrOf (k + 4)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have k0 := hk.get (j := 0) (by simp [Emit.initialExecSeq])
  have k1 := hk.get (j := 1) (by simp [Emit.initialExecSeq])
  have k2 := hk.get (j := 2) (by simp [Emit.initialExecSeq])
  have k3 := hk.get (j := 3) (by simp [Emit.initialExecSeq])
  simp only [Emit.initialExecSeq, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero,
    normDir_mrsTp, normDir_addReg] at k0 k1 k2 k3
  refine Step.adrpLinked k0 rfl hpg ?_
  refine Step.ldrLinked k1 rfl hlo (getXReg_setXReg_toBitVec _ _ _) hm ?_
  refine Step.mrsTp k2 ?_
  refine Step.addReg k3 ?_
  simp only [getXReg_setXReg_ne _ _ (Ne.symm htd), getXReg_setXReg_toBitVec, setXReg_overwrite]
  rw [setXReg_comm _ _ _ (Ne.symm htd), setXReg_overwrite]
  exact h

theorem descriptorOut_linked_at {sym : Kraken.Label} {dst : XReg}
    (hk : Resolved S p k (Emit.descriptorSeq sym dst)) {desc fn : Int64}
    (hpg : S .tlsdescAdrPage21 sym = some desc.toInt) (hld : S .tlsdescLd64Lo12 sym = some desc.toInt)
    (hadd : S .tlsdescAddLo12 sym = some desc.toInt) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (fn.toUInt64.At desc.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with
          regs := ((s.regs.setXReg .X1 fn.toBitVec).setXReg .X0 desc.toBitVec).setXReg .X30
            (p.toExecutable.addrOf (k + 4)).toBitVec }, fn⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have k0 := hk.get (j := 0) (by simp [Emit.descriptorSeq])
  have k1 := hk.get (j := 1) (by simp [Emit.descriptorSeq])
  have k2 := hk.get (j := 2) (by simp [Emit.descriptorSeq])
  have k3 := hk.get (j := 3) (by simp [Emit.descriptorSeq])
  simp only [Emit.descriptorSeq, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.add_zero] at k0 k1 k2 k3
  refine Step.adrpLinked k0 rfl hpg ?_
  refine Step.ldrLinked k1 rfl hld (getXReg_setXReg_toBitVec s.regs .X0 _) hm ?_
  refine Step.addDescLinked k2 hadd (by
    rw [getXReg_setXReg_ne _ _ (by decide), getXReg_setXReg_toBitVec]) ?_
  refine Step.blrLinked k3 ?_
  rw [getXReg_setXReg_ne _ _ (by decide), getXReg_setXReg_toBitVec,
    setXReg_comm _ _ _ (show XReg.X0 ≠ .X1 by decide), setXReg_overwrite]
  exact h

theorem descriptorBack_linked_at {sym : Kraken.Label} {dst : XReg}
    (hk : Resolved S p k (Emit.descriptorSeq sym dst)) {t : MachineData}
    (h : Step.Run R p post
      ⟨{ t with
          regs := (t.regs.setXReg .X1 t.tpidrEL0.toBitVec).setXReg dst
            ((t.regs.getXReg .X0).toBitVec + t.tpidrEL0.toBitVec) },
        p.toExecutable.addrOf (k + 6)⟩) :
    Step.Run R p post ⟨t, p.toExecutable.addrOf (k + 4)⟩ := by
  have k4 := hk.get (j := 4) (by simp [Emit.descriptorSeq])
  have k5 := hk.get (j := 5) (by simp [Emit.descriptorSeq])
  simp only [Emit.descriptorSeq, List.getElem_cons_zero, List.getElem_cons_succ,
    normDir_mrsTp, normDir_addReg] at k4 k5
  refine Step.mrsTp k4 ?_
  refine Step.addReg k5 ?_
  rw [getXReg_setXReg_ne _ _ (by decide), getXReg_setXReg_toBitVec]
  exact h

end Linked

/-- **The link's symbol map** (`withLink`), for a link model `M`: the image's symbol addresses
`L` and GOT slots `G`, and `M`'s three TLS tables, the thread-pointer offsets (`tprel`), the
initial-exec GOT slots (`gottprel`) and the descriptors (`tlsdesc`). The words of the linked
image are the sequences' fragments resolved under it. -/
def LinkModel.symMap (M : LinkModel) (L G : Kraken.Label → Option Int) : SymMap :=
  VerifiedAsm.Encode.withLink L G (fun l => (M.tprel l).map Int64.toInt)
    (fun l => (M.gottprel l).map Int64.toInt) (fun l => (M.tlsdesc l).map Int64.toInt)

/-- **Local-exec, in the linked image.** If the image `W` holds the local-exec sequence resolved
under `M`'s symbol map at `i` (`Resolved`), a run from its start, in any thread `th` whose
pointer is `tpidr_el0`, under any resolver (the decoded words name no symbol), reaches its end
with `dst` holding the symbol's address in `th` plus `a`, having changed only `dst`: the
postcondition and clobbers of the linked fragment `localExec`. -/
theorem localExec_linked (M : LinkModel) (L G : Kraken.Label → Option Int) (sym : Kraken.Label)
    (dst : XReg) (a : Int64) (W : Code) [WellFormedLayout W] (h4 : A64Layout W) (i : Nat)
    (hW : Resolved (M.symMap L G) W i (Emit.localExecSeq sym dst a)) (R : SymbolResolver)
    (th : ThreadTls) (s : MachineData) (hwf : th.Wf M.toLinkCore)
    (htp : s.tpidrEL0 = th.tp.toUInt64) {o : Int64} (ho : M.tprel sym = some o)
    {P : Int} (hr : Encode.RelocKind.tlsleAddTprelHi12.InRange (o.toInt + a.toInt) P) :
    Step.Run R W (fun st => StaticPost M th sym dst a (W.toExecutable.addrOf i + 12) s st ∧
        ({ xregs := [dst] } : Clobbers).Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  rw [show W.toExecutable.addrOf i + 12 = W.toExecutable.addrOf (i + 3) from
    (hW.addrOf h4.1 (k := 3) (by simp [Emit.localExecSeq])).symm]
  obtain ⟨h0, h1⟩ := tprel_inRange hr
  have hS : ∀ k, Encode.RelocKind.targetClass k = .tprel →
      M.symMap L G k sym = some o.toInt := fun k hk => by
    simp only [LinkModel.symMap, VerifiedAsm.Encode.withLink]
    rw [show Encode.RelocInfo.targetClass k = .tprel from hk]; simp [ho]
  refine localExec_linked_at hW (hS _ rfl) (hS _ rfl) h0 h1 (.done _ ⟨⟨rfl, ?_, rfl⟩, ?_⟩)
  · refine ⟨th.tp + o, LinkModel.tlsAddr_of_tprel hwf ho, ?_⟩
    rw [getXReg_setXReg_self, htp]
    apply UInt64.toBitVec_inj.mp
    simp [Int64.toBitVec_add, BitVec.add_assoc]
  · exact agree_setXReg (List.mem_singleton_self _) s _

/-- **Initial-exec, in the linked image**: as `localExec_linked`, from the precondition of the
linked fragment `initialExec` (the symbol's GOT slot holds its offset). -/
theorem initialExec_linked (M : LinkModel) (L G : Kraken.Label → Option Int) (sym : Kraken.Label)
    (dst tmp : XReg) (W : Code) [WellFormedLayout W] (h4 : A64Layout W) (i : Nat)
    (hW : Resolved (M.symMap L G) W i (Emit.initialExecSeq sym dst tmp)) (R : SymbolResolver)
    (th : ThreadTls) (s : MachineData) (htd : tmp ≠ dst) (hwf : th.Wf M.toLinkCore)
    (htp : s.tpidrEL0 = th.tp.toUInt64) {o : Int64} (ho : M.tprel sym = some o)
    (hg : (M.gottprel sym).isSome) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ M.GotTprelFilled sym o ⋆ Rest) :
    Step.Run R W (fun st => StaticPost M th sym dst 0 (W.toExecutable.addrOf i + 16) s st ∧
        ({ xregs := [dst, tmp] } : Clobbers).Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  rw [show W.toExecutable.addrOf i + 16 = W.toExecutable.addrOf (i + 4) from
    (hW.addrOf h4.1 (k := 4) (by simp [Emit.initialExecSeq])).symm]
  cases hv : M.gottprel sym with
  | none => simp [hv] at hg
  | some slot =>
    rw [M.gotTprelFilled_eq hv] at hm
    have hS : ∀ k, Encode.RelocKind.targetClass k = .gottprel →
        M.symMap L G k sym = some slot.toInt := fun k hk => by
      simp only [LinkModel.symMap, VerifiedAsm.Encode.withLink]
      rw [show Encode.RelocInfo.targetClass k = .gottprel from hk]; simp [hv]
    refine initialExec_linked_at htd hW (hS _ rfl) (hS _ rfl) hm (.done _ ⟨⟨rfl, ?_, rfl⟩, ?_⟩)
    · refine ⟨th.tp + o, LinkModel.tlsAddr_of_tprel hwf ho, ?_⟩
      rw [getXReg_setXReg_self, htp]
      apply UInt64.toBitVec_inj.mp
      simp [BitVec.add_comm]
    · exact agree_setXReg₂ (by simp) (by simp) s _ _

/-- **The descriptor call, in the linked image**: `generalDynamic_runs` for the image `W` holding
the descriptor sequence resolved under `M`'s symbol map at `i`, in the AArch64 layout
(`A64Layout`: every instruction 4 bytes and 4-aligned), under any resolver. The resolved `blr x1`
(`.tlsdesccall` dropped) runs as the symbolic one, and its return address is the sequence's
start plus 16, the end of its fourth instruction; the sequence ends at its start plus 24. -/
theorem generalDynamic_linked_runs (M : LinkModel) (L G : Kraken.Label → Option Int)
    (sym : Kraken.Label) (dst : XReg) (W : Code) [WellFormedLayout W] (h4 : A64Layout W) (i : Nat)
    (hW : Resolved (M.symMap L G) W i (Emit.descriptorSeq sym dst)) (R : SymbolResolver)
    (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop) (Lp : BitVec 64 → Prop)
    (s : MachineData) (hd : (M.tlsdesc sym).isSome) (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf i + 16
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf i + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, W.toExecutable.addrOf i⟩ := by
  intro ret
  simp only [ret]
  rw [show W.toExecutable.addrOf i + 16 = W.toExecutable.addrOf (i + 4) from
      (hW.addrOf h4.1 (k := 4) (by simp [Emit.descriptorSeq])).symm,
    show W.toExecutable.addrOf i + 24 = W.toExecutable.addrOf (i + 6) from
      (hW.addrOf h4.1 (k := 6) (by simp [Emit.descriptorSeq])).symm]
  cases hv : M.tlsdesc sym with
  | none => simp [hv] at hd
  | some desc =>
    have hS : ∀ k, Encode.RelocKind.targetClass k = .tlsdesc →
        M.symMap L G k sym = some desc.toInt := fun k hk => by
      simp only [LinkModel.symMap, VerifiedAsm.Encode.withLink]
      rw [show Encode.RelocInfo.targetClass k = .tlsdesc from hk]; simp [hv]
    obtain ⟨ins, hins⟩ := hW.instr (j := 4) (by simp [Emit.descriptorSeq])
    exact generalDynamic_runs_of M sym dst R W i hv (h4.2 _ ins hins)
      (fun hm h => descriptorOut_linked_at hW (hS _ rfl) (hS _ rfl) (hS _ rfl) hm h)
      (fun h => descriptorBack_linked_at hW h) th fn arg n R' Lp s hs

/-- **`Tls.address`, static models, in the linked image.** When `Tls.access` picks local-exec or
initial-exec, and the image `W`, in the AArch64 layout (`A64Layout`), holds its code resolved
under `M`'s symbol map at `i`, then from any state meeting the precondition of the linked
fragment `staticAccess` (with the symbol's GOT slot in the model for initial-exec, `hg`, as
`initialExec_req` needs), a run of `W` under any resolver reaches the end of the code, 4 bytes
per instruction from its start, with the symbol's address in this thread in the access's result
register, having changed only the access's clobbers: the run of `address_static_correct`, on
the linked image's decoded words. -/
theorem address_linked_correct (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (W : Code) [WellFormedLayout W] (h4 : A64Layout W) (i : Nat)
    (hW : Resolved (M.symMap L G) W i (Tls.access cm syms sym dst tmp iePic).code)
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64)
    (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    Step.Run R W (fun st =>
        StaticPost M th sym a.result 0
          (W.toExecutable.addrOf i + Int64.ofNat (4 * a.code.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  intro a
  revert lv hs
  simp only [a, Tls.access, staticAccess] at hm hW hg ⊢
  rcases hm with h | h <;> rw [h] at hW hg ⊢ <;> intro lv hs
  · obtain ⟨hwf, htp, o, ho, hr⟩ := hs
    exact localExec_linked M L G sym dst 0 W h4 i hW R th s hwf htp ho hr
  · obtain ⟨htd, hwf, htp, o, ho, Rest, hmem⟩ := hs
    exact initialExec_linked M L G sym dst tmp W h4 i hW R th s htd hwf htp ho (hg rfl) hmem

/-! ## From the relocation facts to the linked image

`Resolved` asks each instruction's fragment to resolve. For the TLS sequences that follows from
the facts the range theorem (`Program.relocs_ok`, `CheckedProgram.relocs_ok`) takes at each
fixup's place: its target from the model (`hS`, `LinkModel.relocSym`, which for the TLS kinds is
`symMap`'s table), its range (`hR`) and its `:lo12:` alignment (`hAl`). Each instruction of the
sequences encodes to one word with at most one fixup, of a TLS kind (`TlsWordAt`, computed from
the encoder); the image premise is then only that the words there are those resolved words. -/

/-- A fragment of one of the TLS sequences: a word with no fixup, or with one fixup at offset 0
against an entry of one of the TLS tables (`TargetClass.tls`). -/
def TlsWord (f : VerifiedAsm.Encode.Fragment Encode.RelocKind) : Prop :=
  (∃ w, f = Encode.word w) ∨ ∃ w k s a, f = Encode.wordFix w k s a ∧ k.targetClass.tls = true

/-- An instruction that encodes to a `TlsWord`. -/
def TlsWordAt (x : Kraken.AArch64.Directive) : Prop :=
  ∃ d frag, x = .instr d ∧ Encode.encode d = .ok frag ∧ TlsWord frag

theorem tlsWordAt_adrp (dst : XReg) {md : SymModifier} {kd : Encode.RelocKind} (h : Encode.RelocKind.modPage md = some kd)
    (hc : kd.targetClass.tls = true) (sym : Kraken.Label) : TlsWordAt (Emit.adrp dst (.pg_hi21 (.sym md sym))) :=
  ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.adrp, h, pure, Except.pure]; rfl, .inr ⟨_, _, _, _, rfl, hc⟩⟩

theorem tlsWordAt_ldr (dst base : XReg) {md : SymModifier} {kd : Encode.RelocKind} (h : Encode.RelocKind.modLd64 md = some kd)
    (hc : kd.targetClass.tls = true) (sym : Kraken.Label) : TlsWordAt (Emit.ldr dst base (.lo12 (.sym md sym))) :=
  ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.single, h, Encode.sgl, Encode.regSize, Encode.require, pure, Except.pure]; rfl,
    .inr ⟨_, _, _, _, rfl, hc⟩⟩

theorem tlsWordAt_mrsTp (dst : XReg) : TlsWordAt (Emit.mrsTp dst) :=
  ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp]; rfl, .inl ⟨_, rfl⟩⟩

theorem tlsWordAt_addReg (dst n m : XReg) : TlsWordAt (Emit.addReg dst n m) :=
  ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.addSubShift, Encode.require, Encode.shiftAmount, pure, Except.pure]; rfl, .inl ⟨_, rfl⟩⟩

theorem tlsWordAt_blr (sym : Kraken.Label) (r : XReg) : TlsWordAt (Emit.blrTlsdesc sym r) :=
  ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp]; rfl, .inr ⟨_, _, _, _, rfl, rfl⟩⟩

theorem tlsWordAt_addDesc (sym : Kraken.Label) (dst src : XReg) : TlsWordAt (Emit.addImm dst src (.lo12 (.sym .tlsdesc sym))) :=
  ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.addSubImm, Encode.addLo12, pure, Except.pure]; rfl,
    .inr ⟨_, _, _, _, rfl, rfl⟩⟩

theorem tlsWordAt_addHi (sym : Kraken.Label) (dst : XReg) (a : Int64) : TlsWordAt (Emit.addImmHi dst dst (.hi12 (Emit.tprelOf sym a))) := by
  unfold Emit.tprelOf; split
  · exact ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.addSubImm, Encode.tprelOf, Encode.linTprel, pure, Except.pure]; rfl,
      .inr ⟨_, _, _, _, rfl, rfl⟩⟩
  · exact ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.addSubImm, Encode.tprelOf, Encode.linTprel, pure, Except.pure]; rfl,
      .inr ⟨_, _, _, _, rfl, rfl⟩⟩

theorem tlsWordAt_addLo (sym : Kraken.Label) (dst : XReg) (a : Int64) : TlsWordAt (Emit.addImm dst dst (.lo12 (Emit.tprelOf sym a))) := by
  unfold Emit.tprelOf; split
  · exact ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.addSubImm, Encode.addLo12, Encode.tprelOf, Encode.linTprel, pure, Except.pure]; rfl,
      .inr ⟨_, _, _, _, rfl, rfl⟩⟩
  · exact ⟨_, _, rfl, by simp [Encode.encode, Encode.encodeOp, Encode.addSubImm, Encode.addLo12, Encode.tprelOf, Encode.linTprel, pure, Except.pure]; rfl,
      .inr ⟨_, _, _, _, rfl, rfl⟩⟩

theorem resolveWith_wordFix_ok {S : Encode.RelocKind → Kraken.Label → Option Int} {pc : Int} {w : Nat}
    {k : Encode.RelocKind} {s : Kraken.Label} {a x : Int} {bs : List UInt8} (hS : S k s = some x)
    (hz : k.addendZero = true → a = 0) (hb : k.bytes = 4)
    (hap : k.apply (k.value (x + a) pc) (VerifiedAsm.Elf.le 4 w) = .ok bs) (hl : bs.length = 4) :
    (Encode.wordFix w k s a).resolveWith S pc = .ok bs := by
  have e1 : ∀ k : Encode.RelocKind, VerifiedAsm.Encode.RelocInfo.bytes k = k.bytes := fun _ => rfl
  have e2 : ∀ k : Encode.RelocKind, VerifiedAsm.Encode.RelocInfo.addendZero k = k.addendZero := fun _ => rfl
  have e3 : ∀ (k : Encode.RelocKind) t p, VerifiedAsm.Encode.RelocInfo.value k t p = k.value t p := fun _ _ _ => rfl
  have e4 : ∀ (k : Encode.RelocKind) v w, VerifiedAsm.Encode.RelocInfo.apply k v w = k.apply v w :=
    fun _ _ _ => rfl
  have hle := AArch64Asm.le_length 4 (w : Int)
  have hc : VerifiedAsm.Encode.RelocInfo.addendZero k = false ∨ a = 0 := by
    cases h : k.addendZero
    · exact .inl (by rw [e2]; exact h)
    · exact .inr (hz h)
  simp [VerifiedAsm.Encode.Fragment.resolveWith, Encode.wordFix, VerifiedAsm.Encode.Fragment.check, VerifiedAsm.Encode.Fixup.checkIn, VerifiedAsm.Encode.Fixup.valueWith, hS, e1,
    e3, e4, hb, hle, hc, hap, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure, List.take_of_length_le]

theorem LinkModel.relocSym_eq_symMap (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (A P : Int)
    {k : Encode.RelocKind} (hk : k.targetClass.tls = true) (l : Kraken.Label) :
    M.relocSym null T A P k l = M.symMap L G k l := by
  simp only [LinkModel.relocSym, LinkModel.symMap, VerifiedAsm.Encode.withLink]
  rw [show Encode.RelocInfo.targetClass k = k.targetClass from rfl]
  cases h : k.targetClass <;> simp_all [VerifiedAsm.Encode.TargetClass.tls]

theorem bytes_of_class {k : Encode.RelocKind} (hk : k.targetClass.tls = true) : k.bytes = 4 := by
  cases k <;> simp_all [Encode.RelocKind.targetClass, Encode.RelocKind.bytes,
    VerifiedAsm.Encode.TargetClass.tls]

/-- **The linked image from the relocation facts.** For code `c` each of whose instructions
encodes to a `TlsWord` (`hshape`: `localExecSeq_tlsWord` and its siblings), the image holds `c`
at `i` resolved under `M`'s symbol map (`Resolved`) if every fixup meets, at its place in `W`, the
premises the range theorem takes (`hsite`: the model's target, the kind's range and its
`:lo12:` alignment, as `Program.relocs_ok` and `CheckedProgram.relocs_ok` state them), and the
image's words there decode to what `W` holds (`himage`, the image premise: the linked words at
the sequence are the model-resolved words). -/
theorem resolved_of_relocs (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (W : Code) [Layout W] (i : Nat) (c : Code)
    (hshape : ∀ j (hj : j < c.length), TlsWordAt c[j])
    (hsite : ∀ j (hj : j < c.length) d frag, c[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend (pcOf W (i + j) + f.offset) f.kind f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (pcOf W (i + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (himage : ∀ j (hj : j < c.length) d frag bs, c[j] = .instr d →
      Encode.encode d = .ok frag → frag.resolveWith (M.symMap L G) (pcOf W (i + j)) = .ok bs →
      ∃ d', Decode.decodeBytes bs = some d' ∧ W[i + j]? = some (.instr d')) :
    Resolved (M.symMap L G) W i c := by
  intro j hj
  obtain ⟨d, frag, hc, he, hw⟩ := hshape j hj
  have hres : ∃ bs, frag.resolveWith (M.symMap L G) (pcOf W (i + j)) = .ok bs := by
    rcases hw with ⟨w, rfl⟩ | ⟨w, k, l, a, rfl, hk⟩
    · exact ⟨_, AArch64Asm.Decode.resolveWith_word _ _ w⟩
    · have hf : ({ offset := 0, kind := k, symbol := l, addend := a } :
          VerifiedAsm.Encode.Fixup Encode.RelocKind) ∈ (Encode.wordFix w k l a).fixups := by
        simp [Encode.wordFix]
      obtain ⟨x, hS, hR, hAl⟩ := hsite j hj d _ hc he _ hf
      rw [M.relocSym_eq_symMap L G null T _ _ hk] at hS
      have hb := bytes_of_class hk
      obtain ⟨w', hap, hl, -⟩ := (Fixup.valueWith_ok (M.symMap L G) _ (pcOf W (i + j)) hS
        (by simpa using hR) hAl).2 (VerifiedAsm.Elf.le 4 w)
        (by rw [AArch64Asm.le_length]; exact hb.symm)
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero] at hap
      exact ⟨w', resolveWith_wordFix_ok hS
        (fun hz => Encode.encode_addendZero he _ hf hz) hb hap
        (by rw [hl, AArch64Asm.le_length])⟩
  obtain ⟨bs, hbs⟩ := hres
  obtain ⟨d', hd, hW⟩ := himage j hj d frag bs hc he hbs
  exact ⟨d, frag, bs, hc, he, hbs, d', hd, hW⟩

theorem localExecSeq_tlsWord (sym : Kraken.Label) (dst : XReg) (a : Int64) :
    ∀ j (hj : j < (Emit.localExecSeq sym dst a).length), TlsWordAt (Emit.localExecSeq sym dst a)[j] := by
  intro j hj
  simp only [Emit.localExecSeq, List.length_cons, List.length_nil] at hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact tlsWordAt_mrsTp dst
  · exact tlsWordAt_addHi sym dst a
  · exact tlsWordAt_addLo sym dst a

theorem initialExecSeq_tlsWord (sym : Kraken.Label) (dst tmp : XReg) :
    ∀ j (hj : j < (Emit.initialExecSeq sym dst tmp).length),
      TlsWordAt (Emit.initialExecSeq sym dst tmp)[j] := by
  intro j hj
  simp only [Emit.initialExecSeq, List.length_cons, List.length_nil] at hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact tlsWordAt_adrp dst rfl rfl sym
  · exact tlsWordAt_ldr dst dst rfl rfl sym
  · exact tlsWordAt_mrsTp tmp
  · exact tlsWordAt_addReg dst dst tmp

theorem descriptorSeq_tlsWord (sym : Kraken.Label) (dst : XReg) :
    ∀ j (hj : j < (Emit.descriptorSeq sym dst).length), TlsWordAt (Emit.descriptorSeq sym dst)[j] := by
  intro j hj
  simp only [Emit.descriptorSeq, List.length_cons, List.length_nil] at hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact tlsWordAt_adrp .X0 rfl rfl sym
  · exact tlsWordAt_ldr .X1 .X0 rfl rfl sym
  · exact tlsWordAt_addDesc sym .X0 .X0
  · exact tlsWordAt_blr sym .X1
  · exact tlsWordAt_mrsTp .X1
  · exact tlsWordAt_addReg dst .X0 .X1

theorem tlsAddrSeq_tlsWord (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg) :
    ∀ j (hj : j < (Emit.tlsAddrSeq m sym dst tmp).length),
      TlsWordAt (Emit.tlsAddrSeq m sym dst tmp)[j] := by
  cases m
  · exact localExecSeq_tlsWord sym dst 0
  · exact initialExecSeq_tlsWord sym dst tmp
  · exact descriptorSeq_tlsWord sym dst
  · exact descriptorSeq_tlsWord sym dst

/-- **`Tls.address`, static models, from the relocation facts**: `address_linked_correct` with
its image premise `Resolved` derived (`resolved_of_relocs`) from the range theorem's premises at
each fixup of the access's code and the image premise that the image's words there are the
model-resolved words. -/
theorem address_linked_correct_of_relocs (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (W : Code) [WellFormedLayout W] (h4 : A64Layout W)
    (i : Nat)
    (hsite : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length) d frag,
      (Tls.access cm syms sym dst tmp iePic).code[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend (pcOf W (i + j) + f.offset) f.kind f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (pcOf W (i + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (himage : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length) d frag bs,
      (Tls.access cm syms sym dst tmp iePic).code[j] = .instr d →
      Encode.encode d = .ok frag → frag.resolveWith (M.symMap L G) (pcOf W (i + j)) = .ok bs →
      ∃ d', Decode.decodeBytes bs = some d' ∧ W[i + j]? = some (.instr d'))
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    Step.Run R W (fun st =>
        StaticPost M th sym a.result 0
          (W.toExecutable.addrOf i + Int64.ofNat (4 * a.code.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  address_linked_correct M cm syms sym dst tmp iePic hm L G W h4 i
    (resolved_of_relocs M L G null T W i _ (tlsAddrSeq_tlsWord _ sym dst tmp) hsite himage)
    R lv A th s hs hg

/-- **The descriptor call, from the relocation facts**: `generalDynamic_linked_runs` with
`Resolved` derived as in `address_linked_correct_of_relocs`. -/
theorem generalDynamic_linked_runs_of_relocs (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (sym : Kraken.Label) (dst : XReg) (W : Code) [WellFormedLayout W] (h4 : A64Layout W) (i : Nat)
    (hsite : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length) d frag,
      (Emit.descriptorSeq sym dst)[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend (pcOf W (i + j) + f.offset) f.kind f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (pcOf W (i + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (himage : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length) d frag bs,
      (Emit.descriptorSeq sym dst)[j] = .instr d →
      Encode.encode d = .ok frag → frag.resolveWith (M.symMap L G) (pcOf W (i + j)) = .ok bs →
      ∃ d', Decode.decodeBytes bs = some d' ∧ W[i + j]? = some (.instr d'))
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf i + 16
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf i + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, W.toExecutable.addrOf i⟩ :=
  generalDynamic_linked_runs M L G sym dst W h4 i
    (resolved_of_relocs M L G null T W i _ (descriptorSeq_tlsWord sym dst) hsite himage)
    R th fn arg n R' Lp s hd hs

/-! ### The image's bytes

The plan's image premise: the linked image's words at the sequence are the model-resolved words.
`ImageMatch` states it on the image's bytes, `img`, read at each instruction's place: the
encoder's fragment resolves there under the link's symbol map, to exactly the 4 bytes the image
holds, and `W` holds their decode. It is the model-resolved byte match on its own: it fails
wherever a lookup the fragment needs fails, whatever the image holds there. It gives `Resolved`
(`ImageMatch.resolved`), so the linked theorems on the image's bytes
(`address_linked_correct_of_image`, `generalDynamic_linked_runs_of_image`) need no other premise
about the image or the relocations: a `W` built from the model's words alone does not meet it
unless the image's bytes are those words, which a relaxed sequence's are not. -/

/-- The 4 bytes of the image `img` (a byte at each address) at `a`. -/
def imageWord (img : Int → UInt8) (a : Int) : List UInt8 :=
  [img a, img (a + 1), img (a + 2), img (a + 3)]

/-- **The image-byte match** for the code `c` at index `i` of `W`, against the image's bytes `img`
and the symbol map `S`: each entry of `c` is an instruction whose fragment resolves under `S`, at
its place `pcOf W (i + j)`, to the image's word there, and `W` holds that word's decode. -/
def ImageMatch (S : SymMap) (img : Int → UInt8) (W : Kraken.AArch64.Program) [Layout W] (i : Nat)
    (c : Code) : Prop :=
  ∀ j (hj : j < c.length), ∃ d frag, c[j] = .instr d ∧ Encode.encode d = .ok frag ∧
    frag.resolveWith S (pcOf W (i + j)) = .ok (imageWord img (pcOf W (i + j))) ∧
    ∃ d', Decode.decodeBytes (imageWord img (pcOf W (i + j))) = some d' ∧
      W[i + j]? = some (.instr d')

/-- The image-byte match is `Resolved`, with the image's words as the resolved bytes. -/
theorem ImageMatch.resolved {S : SymMap} {img : Int → UInt8} {W : Kraken.AArch64.Program}
    [Layout W] {i : Nat} {c : Code} (h : ImageMatch S img W i c) : Resolved S W i c := by
  intro j hj
  obtain ⟨d, frag, hc, he, hr, hd⟩ := h j hj
  exact ⟨d, frag, _, hc, he, hr, hd⟩

/-- The image-byte match also gives `resolved_of_relocs`'s image premise: the only resolution
of each fragment is the image's word, so its decode is what `W` holds. -/
theorem ImageMatch.decoded {S : SymMap} {img : Int → UInt8} {W : Kraken.AArch64.Program}
    [Layout W] {i : Nat} {c : Code} (h : ImageMatch S img W i c) :
    ∀ j (hj : j < c.length) d frag bs, c[j] = .instr d → Encode.encode d = .ok frag →
      frag.resolveWith S (pcOf W (i + j)) = .ok bs →
      ∃ d', Decode.decodeBytes bs = some d' ∧ W[i + j]? = some (.instr d') := by
  intro j hj d frag bs hc he hr
  obtain ⟨d₁, frag₁, hc₁, he₁, hr₁, hd⟩ := h j hj
  rw [hc] at hc₁; cases hc₁
  rw [he] at he₁; cases he₁
  rw [hr] at hr₁; cases hr₁
  exact hd

/-- **`Tls.address`, static models, on the image's bytes**: `address_linked_correct` with its
image premise the image-byte match (`ImageMatch`) against the image's bytes `img`. -/
theorem address_linked_correct_of_image (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (W : Code) [WellFormedLayout W] (h4 : A64Layout W)
    (i : Nat) (img : Int → UInt8)
    (himg : ImageMatch (M.symMap L G) img W i (Tls.access cm syms sym dst tmp iePic).code)
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    Step.Run R W (fun st =>
        StaticPost M th sym a.result 0
          (W.toExecutable.addrOf i + Int64.ofNat (4 * a.code.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  address_linked_correct M cm syms sym dst tmp iePic hm L G W h4 i himg.resolved R lv A th s hs hg

/-- **The descriptor call, on the image's bytes**: `generalDynamic_linked_runs` with its image
premise the image-byte match (`ImageMatch`) against the image's bytes `img`. -/
theorem generalDynamic_linked_runs_of_image (M : LinkModel) (L G : Kraken.Label → Option Int)
    (sym : Kraken.Label) (dst : XReg) (W : Code) [WellFormedLayout W] (h4 : A64Layout W) (i : Nat)
    (img : Int → UInt8) (himg : ImageMatch (M.symMap L G) img W i (Emit.descriptorSeq sym dst))
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := W.toExecutable.addrOf i + 16
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf i + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, W.toExecutable.addrOf i⟩ :=
  generalDynamic_linked_runs M L G sym dst W h4 i himg.resolved R th fn arg n R' Lp s hd hs

end AArch64Asm.Link
