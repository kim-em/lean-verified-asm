/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynBody
public import AArch64Asm.Frame.Proof.DynCall

/-!
# A call in the body of a dynamic frame

Milestone 21, step 21.5b: the call part of a dynamic body, for a recursive caller.

* `EntersValidCalleePD.of_bl`: a direct `bl` enters a valid callee (`BodyInvPD`'s call clause),
  from the callee's guarantee at the `bl`'s target;
* `body_callP`: `callRuleP_dyn_correct` at a non-PIC `bl` with no stack arguments, its states
  in the body's invariant (the callee's because they are out of the caller's own code by `x29`,
  `StaysOutD`), then the continuation from the return. The invariant is any that holds off the
  activation's own states (`BodyInvPD.of_not_own`, `GuardInv.of_not_own`);
* `CallStep.of_bl` (step 21.6): the `bl`'s call shape for the caller's guard, from its valid
  callee.

`tests/A64DynRecursionTests.lean` proves a recursive function with a live block across its
call by them, by induction on the call depth, and its caller's guard at the call by
`body_callerGuard` (`AArch64Asm.Frame.Proof.DynGuard`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open VerifiedAsm
open AArch64Asm.Link
open AArch64Asm.Frame.CallExample (args_nil)

@[expose] public section

namespace AArch64Asm.Frame

/-- **A direct `bl` enters a valid callee, at trace level, from a dynamic frame**
(`EntersValidCalleePD`): the `bl` at index `k` steps to its target `P + off`, with `x30` the
return address `P + 4`; given the target valid, not the return address, and the callee's
guarantee from there (to its return to `P + 4` at the call site's `sp`, keeping `Cells`, out of
the caller's own states by `x29` and aligned, with `ReturnsFrom`'s post). -/
theorem EntersValidCalleePD.of_bl (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    {off : Int64} (hk : W[k]? = some (.instr ⟨.W64, .BL (.int64 off)⟩)) {s : MachineData}
    (ha : SpAligned s) {F : BitVec 64} {ValidEntry : Int64 → Prop} {Cells : MachineData → Prop}
    {Own : Int64 → MachineState → Prop}
    (hVE : ValidEntry (W.toExecutable.addrOf k + off))
    (hne : W.toExecutable.addrOf k + off ≠ W.toExecutable.addrOf (k + 1))
    (hG : Guarantee machine (Executable.withResolver W.toExecutable R)
      (Returned (W.toExecutable.addrOf (k + 1)) s.regs.SP.toBitVec)
      (fun u => Cells u.data ∧ StaysOutD F (Own (W.toExecutable.addrOf (k + 1)))
        (W.toExecutable.addrOf (k + 1)) s.regs.SP.toBitVec u ∧ SpAligned u.data)
      (fun u => Returned (W.toExecutable.addrOf (k + 1)) s.regs.SP.toBitVec u ∧ SpAligned u.data ∧
        AAPCS64.SavedRegs
          { s with regs := s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toBitVec } u.data)
      ⟨{ s with regs := s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toBitVec },
        W.toExecutable.addrOf k + off⟩) :
    EntersValidCalleePD (Executable.withResolver W.toExecutable R) F ValidEntry Cells Own
      ⟨s, W.toExecutable.addrOf k⟩ := by
  refine ⟨ha, ?_⟩
  rw [Step.step1_at R hk]
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
    RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget, Step.range,
    ofInt_int64_toInt]
  simp only [BitVec.setWidth_eq]
  have h30 : (s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toBitVec).X30.toInt64 =
      W.toExecutable.addrOf (k + 1) := by
    show ((s.regs.setXReg .X30 _).getXReg .X30).toInt64 = _
    rw [getXReg_setXReg_self]
    exact Int64.toBitVec_inj.mp (by simp)
  simp only [h30]
  exact ⟨hVE, hne, hG⟩

/-- **A `bl` steps to its target**, with `x30` the return address. -/
theorem bl_step (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat} {off : Int64}
    (hk : W[k]? = some (.instr ⟨.W64, .BL (.int64 off)⟩)) (s : MachineData) :
    step1 (Executable.withResolver W.toExecutable R) ⟨s, W.toExecutable.addrOf k⟩
      (· = ⟨{ s with regs := s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toBitVec },
        W.toExecutable.addrOf k + off⟩) := by
  rw [Step.step1_at R hk]
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
    RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget, Step.range,
    ofInt_int64_toInt]
  simp only [BitVec.setWidth_eq]

/-- **A direct `bl` has the guard's call shape** (`CallStep`), from the valid callee it enters
(`EntersValidCalleePD`, with the caller's own code `InBody`): the callee's states are out of
the caller's own states before the return (`StaysOutD`), and the return, at the `bl`'s next
address (own code: `hret`), has the callee's `x29` as at its entry (`SavedRegs`), the
caller's. -/
theorem CallStep.of_bl (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    {off : Int64} (hk : W[k]? = some (.instr ⟨.W64, .BL (.int64 off)⟩)) {s : MachineData}
    {F : BitVec 64} {ValidEntry : Int64 → Prop} {Cells : MachineData → Prop}
    {InBody : Int64 → Prop}
    (hEV : EntersValidCalleePD (Executable.withResolver W.toExecutable R) F ValidEntry Cells
      (fun _ st => InBody st.pc) ⟨s, W.toExecutable.addrOf k⟩)
    (hret : InBody (W.toExecutable.addrOf (k + 1))) (hfp : s.regs.X29.toBitVec = F) :
    CallStep (Executable.withResolver W.toExecutable R) InBody F ⟨s, W.toExecutable.addrOf k⟩ := by
  obtain ⟨ha, hs⟩ := hEV
  refine ⟨ha, all_imp (step1_and (bl_step R hk s) hs) fun t' ⟨he, _, hne, hG⟩ => ?_⟩
  subst he
  have h30 : (s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toBitVec).X30.toInt64 =
      W.toExecutable.addrOf (k + 1) := by
    show ((s.regs.setXReg .X30 _).getXReg .X30).toInt64 = _
    rw [getXReg_setXReg_self]
    exact Int64.toBitVec_inj.mp (by simp)
  refine ⟨hne, _, _, hG, fun u hK hown => hK.2.1 hown.2 hown.1, fun u hr _ hQ => ⟨?_, ?_⟩⟩
  · rw [hr.1]
    dsimp only
    rw [h30]
    exact hret
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h29⟩ := hQ.2.2
    rw [h29]
    show ((s.regs.setXReg .X30 _).getXReg .X29).toBitVec = _
    rw [getXReg_setXReg_ne _ _ (by decide)]
    exact hfp

/-- `BodyInvPD` off the activation's own states. -/
theorem BodyInvPD.of_not_own {cfg : FrameConfig} {e : Nat} {ra : Int64} {t : MachineData}
    {X : Executable} {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    {u : MachineState}
    (h : InBody u.pc → u.data.regs.X29.toBitVec = dynFp cfg t.regs.SP.toBitVec → False) :
    BodyInvPD cfg e ra t X InBody OwnF ValidEntry Targets u :=
  fun hin hfp => (h hin hfp).elim

/-- **A direct call in the body of a dynamic frame, at trace level**: `callRuleP_dyn_correct` at
a non-PIC `bl sym` linked to the target `a` (`P + off = a`, no veneer), with no stack arguments.
From the call site `s` in `FrameInvD` with the outgoing area at `C` owned, the body's invariant
`I` (any that holds off the activation's own states, as `BodyInvPD` and `GuardInv` do:
`hvac`) and the caller's obligation `K` at the `bl`, the callee's run from every entry the `bl`
reaches (`hcallee`: `CalleeAtD`, keeping the unwind cells and `K`), and the continuation from
its return (`hk`, in `FrameInvD` with the frame the callee hands back): every state up to the
return is aligned with `I` (the `bl` itself, and the callee's states, where `x29` is not the
caller's frame pointer at the caller's own code) and `K`, then the continuation's. -/
theorem body_callP {cfg : FrameConfig} {sym skip : Kraken.Label} {off : Int64}
    {before rest : Code} [WellFormedLayout (callUnit before .nonPic false sym skip off rest)]
    {M : LinkModel} {null : Kraken.Label → Bool} {a : Int64}
    {T : Kraken.Label → Int → Int → Option Int} {e : Nat} {L L' R R' : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {bs' : List DynBlock} {t s : MachineData}
    {Stop Own K I : MachineState → Prop} {Mres : MachineData → MachineData → Prop}
    {InBody : Int64 → Prop} {Jk Qk : MachineState → MachineState → Prop} :
    let U := callUnit before .nonPic false sym skip off rest
    let X := Executable.withResolver U.toExecutable M.resolver
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes .nonPic false
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let C := dynSp B gh.blocks
    let F := dynFp cfg E
    (∀ u : MachineState, (InBody u.pc → u.data.regs.X29.toBitVec = F → False) → I u) →
    FrameInvD cfg e L (Owned g.out C) R ra gh t s →
    bs'.map (·.sp) = gh.blocks.map (·.sp) →
    A64Layout U → null sym = false → M.addrValue null sym = some a →
    a.toBitVec.toNat % 4 = 0 → a ≠ ret → M.Call26At null T P sym off → P + off = a →
    (∀ u, InBody u.pc → Own u) → I ⟨s, P⟩ → K ⟨s, P⟩ → ¬Stop ⟨s, P⟩ →
    (∀ en, Called a ret s en →
      CalleeAtD X ret C F (e - (B.toNat - C.toNat)) []
        (FrameParts cfg ra t ⋆ g.LocalArea E (g.MarkCells E gh.marks ⋆ L) ⋆
          Blocks g.out B gh.blocks ⋆ Owned g.out C ⋆ R)
        (FrameParts cfg ra t ⋆ g.LocalArea E (g.MarkCells E gh.marks ⋆ L') ⋆
          Blocks g.out B bs' ⋆ Owned g.out C ⋆ R')
        Stop (fun u => UnwindCells cfg ra t u.data ∧ K u) Own Mres en) →
    (∀ en m, Called a ret s en → Returned ret C m → SpAligned m.data →
      FrameInvD cfg e L' (Owned g.out C) R' ra { gh with blocks := bs' } t m.data → K m →
      Mres en.data m.data → Guarantee machine X Stop (Jk m) (Qk m) m) →
    Guarantee machine X Stop
      (fun u => (SpAligned u.data ∧ I u ∧ K u) ∨ ∃ m, Returned ret C m ∧ Jk m u)
      (fun st => ∃ m, Returned ret C m ∧ Qk m st) ⟨s, P⟩ := by
  intro U X P ret g E B C F hvac hF hbs h4 hnull hval halign hne hsite hoff hIn hI hK hS hcallee
    hk
  have hnsk : ¬(false = true ∧ a = 0) := fun h => absurd h.1 (by decide)
  have hout : (Args [] C ⋆ Owned (g.out - ([] : List UInt8).length)
      (C + .ofNat 64 ([] : List UInt8).length) : Mem 64 → Prop) = Owned g.out C := by
    rw [args_nil, Std.ExtHashMap.emp_sep]
    simp
  have hseq : ∀ u, CallSeqState .nonPic false P a 0 s u → u = ⟨s, P⟩ := fun _ h => h
  have hcalled : ∀ en, CallRouted X Stop (CallSeqState .nonPic false P a 0 s)
      (callSeqLen false a) (callChain false P a 0 ret off s (callSeqLen false a))
      (CallEntry (false = true ∧ a = 0) a ret (fun s t' =>
        CodeModel.callAccess .nonPic false = .gotCall → t'.regs.X16 = a.toUInt64 ∧
          t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status) s) ⟨s, P⟩ en →
      Called a ret s en := fun _ ⟨_, _, _, _, _, _, _, hE⟩ => (hE.2 hnsk).1
  have h := callRuleP_dyn_correct cfg .nonPic false sym skip off before rest M null a 0 T e []
    L L' R R' ra gh bs' t Stop Own K (· = s) Mres (fun _ _ m u => Jk m u)
    (fun _ _ m st => Qk m st) (Nat.zero_le _) hbs (fun _ h => h ▸ hout ▸ hF)
    (fun _ h u hu => by subst h; rw [hseq u hu]; exact hK) (fun h => absurd h hnsk) h4 hnull
    hval (fun _ => halign) (fun _ => hne) (fun _ h u hu => by subst h; rw [hseq u hu]; exact hS)
    (fun _ => ⟨hsite, by rw [hoff]; exact AlignedVeneerAvoiding.refl _ _ _ _⟩)
    (fun h => by simp [CodeModel.callAccess] at h)
    (fun _ _ h en hro => by
      subst h
      have hc := hcallee en (hcalled en hro)
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
      exact hc)
    (fun _ h en hro m hb => by
      subst h
      obtain ⟨hKm, -, hb⟩ := hb
      obtain ⟨hr, hsa, hFm, hM⟩ := hb hnsk
      exact hk en m (hcalled en hro) hr hsa hFm hKm hM) s rfl
  refine h.1.weaken ?_ ?_
  · rintro u (⟨hseg, hnh⟩ | ⟨-, hcs, hnh⟩ | ⟨en, m, -, hb, hJ⟩)
    · refine .inl ⟨hseg.1, ?_, hseg.2.2.1⟩
      by_cases hown : InBody u.pc ∧ u.data.regs.X29.toBitVec = F
      · rcases hseg.2.2.2 hown.2 (hIn u hown.1) with hr | hc
        · exact absurd (.inl hr) hnh
        · rw [hseq u hc]
          exact hI
      · exact hvac u fun hin hfp => hown ⟨hin, hfp⟩
    · exact .inl ⟨hcs.1, hvac u fun hin hfp => absurd (.inl (hcs.2.2.2 hfp (hIn u hin))) hnh,
        hcs.2.2.1⟩
    · exact .inr ⟨m, (hb.2.2 hnsk).1, hJ⟩
  · rintro u - ⟨en, m, -, hb, hQ⟩
    exact ⟨m, (hb.2.2 hnsk).1, hQ⟩

end AArch64Asm.Frame
