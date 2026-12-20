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

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Link

namespace AArch64Asm.Link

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

/-- **The descriptor call, at the call boundary.** From a state `s` at the start of the sequence
`Emit.descriptorSeq sym dst` (at index `i` of the unit `W`, linked against a resolver `R` that
agrees with the model on its references), ready for the call (`TlsDescReady`), the run reaches
the resolver function `fn` in a state where the call's entry premise holds (`TlsDescEntry`: `x0`
the descriptor `desc`, `x30` the return address `ret`, the end of the `blr`), having changed only
`x0`, `x1` (`fn`) and `x30`. Then from **every** return state `t'` the resolver's contract allows
(`TlsDescRet`), the rest of the sequence reaches its end with `dst` holding the symbol's address
in the thread `th'` the resolver returns in, having changed only the descriptor access's clobbers
(`descClobbers`) since `s`, and memory as the resolver left it. -/
theorem generalDynamic_runs (M : LinkModel) (sym : Kraken.Label) (dst : XReg) (R : SymbolResolver)
    (hreq : AgreesOn (M := machine) R M.resolver
      (progRefs (M := machine) (Emit.descriptorSeq sym dst)))
    (W : Code) [WellFormedLayout W] (i : Nat) (hk : Frame.CodeAt W i (Emit.descriptorSeq sym dst))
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
  obtain ⟨desc, hv, hRv⟩ := symbol?_of_agrees hreq (md := .tlsdesc) (l := sym)
    (by rw [refs_descriptorSeq]; simp)
  rw [LinkModel.resolver_tlsdesc] at hv
  have hm := hs.2.2.2.2.1
  rw [M.tlsDescFilled_eq hv] at hm
  simp only [Std.ExtHashMap.sep_assoc] at hm
  have hsp3 : ∀ (v v' v'' : BitVec 64),
      (((s.regs.setXReg .X1 v'').setXReg .X0 v').setXReg .X30 v).SP = s.regs.SP := fun _ _ _ => by
    rw [SP_setXReg, SP_setXReg, SP_setXReg]
  refine descriptorOut_at hk hRv hm (.done _ ⟨⟨rfl, ⟨desc, hv, ?_⟩, ?_, tlsDescReady_setRegs hs _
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
    refine descriptorBack_at hk (.done _ ⟨rfl, ⟨a, ha, ?_⟩, ?_, rfl⟩)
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
  have h := generalDynamic_runs M sym dst R hreq (W.map spFree) i
    (codeAt_spFree hk (keepsSp_descriptorSeq sym dst)) th fn arg n R' Lp s hs
  simp only [Step.Run, toExecutable_spFreeWF, addrOf_spFreeExec, withResolver_spFreeExec] at h
  refine eventually_weaken _ _ _ _ ?_
    (eventually_aligned (fun st _ => step1_spFree st) h hs.2.2.1)
  rintro st ⟨⟨he, hx1, hag, hmem, hback⟩, hsp⟩
  refine ⟨⟨he, hx1, hag, hmem, fun th' t' hret => ?_⟩, hsp⟩
  have hsp' : t'.data.regs.SP = s.regs.SP := (hret.2.2.2.2.1.2.1 rfl).trans hsp
  exact eventually_aligned (fun st _ => step1_spFree st) (hback th' t' hret)
    (by simp only [SpAligned, hsp']; exact hs.2.2.1)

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

end AArch64Asm.Link
