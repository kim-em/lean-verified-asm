/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Aligned
public import AArch64Asm.Frame.Proof.Mem
import Kraken.SeparationTactics
import all Kraken.Separation
import all Kraken.Mem

/-!
# The call rule

Milestone 19, step 19.15: `callRule_correct : ∀ cfg, cfg.record → CallRule cfg`, the call rule
of `AArch64Asm.Frame.Spec` for the call `CodeModel.call` emits, as linked, from the body of a
frame with a record, as decision 29 strengthened it: the callee is in none of the caller's own
states `Own` at the caller's `sp` (`StaysOut`), and the rule concludes that every own state of
the call there is the return or one of the call sequence's own (`CallStaysOut`). `CallRule.cells` is the
rule as 17.5 stated it, `Own := fun _ => False`. `bodyInv_of_staysOut` is the generic route from
the rule's conclusion to `FunctionContract`'s `BodyInv`, for any body, with
`ownState_of_bodyCode` (a function's body-row code is all its own) as its premise `hIn`.

The proof has two phases, each an `Always` run keeping the unwind cells under
`gstepUntil (alignedMachine M.resolver) SpAligned X Halt`, `Halt` being the return to the
continuation or the enclosing run's `Stop`:
* **the call sequence**, from the call-site state to the continuation (skipped) or the callee's
  entry, is `callSeq_always` (`AArch64Asm.Link.Aligned`), with the caller's unwind cells and
  `CallStaysOut` as the invariant. The cells are a property of memory (`unwindCells_of_dmem`)
  and hold at the call site (`FrameInvS.unwindCells`); `CallStaysOut` holds at the call
  sequence's own states by definition, at the skipped call's continuation (a return), and at the
  callee's entry from the callee's contract (`Always.init`); the veneer keeps both by
  `CallRule`'s `AlignedVeneerAvoiding` premise (`AlignedVeneerAvoiding.mono`), and `Frame.halt_not_mem_callAddrs` keeps `Halt` off the call's own instructions. The
  call site's memory is `CallReady` with the frame as part of its rest (`callReady_frame`). A
  skipped call changes only `x16`, so `sp` is still `B` and the continuation is a `Returned`
  state; a taken call reaches `Called` with `CallRule`'s `Reach`.
* **the callee**, from that entry, is `CallRule`'s `CalleeContract`, applied to the entry the call
  actually reached, with the caller's unwind cells as its `Keep` and its `StaysOut` as the
  second phase's: its result facts `Mres t'` are
  those of the callee's entry `t'`, the state the first phase ends in.

Between the two are the frame's memory and registers:
* `FrameInvS.callArgs`: the call-site `FrameInvS` gives the callee's `AAPCS64.Call`, with the
  arguments at its entry `sp`. The body area splits into the arguments, the rest of the outgoing
  area and `LocalArea L` (`Geometry.bodyArea_split`), and the arguments at the body area's start
  are at `B`, the callee's entry `sp` (`args_at_bodySp`: a frame with outgoing arguments is not
  `onePush`, so its body area is at `B`, `bodyBase_of_out_ne`);
* `FrameInvS.of_retArgs`: the callee's `AAPCS64.Ret`, with the arguments' bytes owned at its
  entry `sp`, gives `FrameInvS` back, with those bytes merged with the rest of the outgoing area
  (`Owned.split`) and the locals into the body area (`Geometry.bodyArea_of_parts`). `sp` and
  `x19`–`x29` come from the call site through the entry (`Keeps` and `AAPCS64.SavedRegs`); with
  a record nothing is live in `x30`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-- A memory predicate rewritten by an equation of predicates (closed by `ac_rfl` below). -/
theorem sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (e : P = Q) : Q m := e ▸ h

/-! ## Where the outgoing arguments are -/

/-- With an outgoing area the frame is not `onePush`, so the body area starts at `B`. -/
theorem bodyBase_of_out_ne {cfg : FrameConfig} (h : cfg.out ≠ 0) : cfg.bodyBase = 0 := by
  have : cfg.shape ≠ .onePush := fun hs => h (cfg.shape_onePush hs).2.2.2.1
  simp [FrameConfig.bodyBase, this]

/-- With an outgoing area, the body area's start is the body's `sp`. -/
theorem bodyAddr_of_out_ne {cfg : FrameConfig} {E : BitVec 64} (h : cfg.out ≠ 0) :
    (geometry cfg).bodyAddr E = (geometry cfg).bodySp E := by
  simp [Geometry.bodyAddr, bodyBase_of_out_ne h]

/-- The outgoing arguments, at the body area's start, are at the body's `sp`, where the callee
finds them (`AAPCS64.Call`'s memory): an empty list is nowhere, and a nonempty one needs an outgoing
area, so the body area is at `B`. -/
theorem args_at_bodySp {cfg : FrameConfig} {E : BitVec 64} {args : List UInt8}
    (h : args.length ≤ (geometry cfg).out) :
    args.At ((geometry cfg).bodyAddr E) = args.At ((geometry cfg).bodySp E) := by
  cases args with
  | nil => simp [List.At]
  | cons b bs =>
    rw [bodyAddr_of_out_ne (by simp only [geometry_out, List.length_cons] at h; omega)]

/-- The callee returns the arguments' bytes owned at its entry `sp`, the body's `B`: the body
area's first `|args|` bytes. -/
theorem owned_args_bodySp {cfg : FrameConfig} {E : BitVec 64} {n : Nat}
    (h : n ≤ (geometry cfg).out) :
    Owned n ((geometry cfg).bodySp E) = Owned n ((geometry cfg).bodyAddr E) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [bodyAddr_of_out_ne (by simp only [geometry_out] at h; omega)]

/-! ## The call site's memory -/

/-- Memory `Q ⋆ CallReady acc slot a R₀` is `CallReady` with the rest `Q ⋆ R₀`: on the GOT path
the slot comes first. -/
theorem callReady_frame {acc : CallAccess} {slot a : Int64} {Q R₀ : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Q ⋆ LinkModel.CallReady acc slot a R₀) :
    m =⋆ LinkModel.CallReady acc slot a (Q ⋆ R₀) := by
  cases acc <;> simp only [LinkModel.CallReady] at h ⊢ <;> ecancel

/-- The unwind cells are a property of memory alone. -/
theorem unwindCells_of_dmem {cfg : FrameConfig} {ra : Int64} {t s u : MachineData}
    (h : UnwindCells cfg ra t s) (hu : u.dmem = s.dmem) : UnwindCells cfg ra t u := by
  unfold UnwindCells at h ⊢
  rw [hu]
  exact h

/-! ## Into the callee and back -/

/-- **From the frame to the callee's entry**: from a call-site state `s` in `FrameInvS`, with the
outgoing arguments `args` at the body area's start, the rest of the outgoing area owned and the
locals `L` above it, the callee's entry `t'` the call reaches (only `x16`, `x17`, `x30 = ret` and the flags
changed: `Called`; NZCV is not kept on the direct path, where a veneer may change it, and only
`Reach` keeps it on the GOT path) is in `AAPCS64.Call` with the frame's reservation `e` below `B`,
the arguments at `B`, and the frame's own parts, the locals' part of the body area
(`LocalArea`), the rest of the outgoing area and the rest of memory as its untouched rest
(`bodyArea_split`). -/
theorem FrameInvS.callArgs {cfg : FrameConfig} {e : Nat} {args : List UInt8}
    {L R : Mem 64 → Prop} {ra ret : Int64} {t s t' : MachineData}
    (hlen : args.length ≤ (geometry cfg).out)
    (hF : FrameInvS cfg e (Args args ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Owned ((geometry cfg).out - args.length)
          ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆ L) R ra t s)
    (hk : Keeps [.X16, .X17, .X30] s t') (hx30 : t'.regs.getXReg .X30 = ret.toUInt64) :
    AAPCS64.Call e
      (Eq (args.At t'.regs.SP.toBitVec) ⋆
        (FrameParts cfg ra t ⋆ (geometry cfg).LocalArea t.regs.SP.toBitVec L ⋆
          Owned ((geometry cfg).out - args.length)
            ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆ R))
      ret t' := by
  have hsa := hF.sp_aligned
  obtain ⟨-, hroom, hsp, -, -, -, hm⟩ := hF
  have hA : (geometry cfg).A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    simp only [geometry_N, geometry_A_b, FrameConfig.N] at hroom ⊢
    omega
  have hout : (geometry cfg).out ≤ (geometry cfg).A_b := by
    simp only [geometry_out, geometry_A_b]; exact cfg.out_le_A_b
  have hspk := hk.sp
  have hdm := hk.dmem
  refine ⟨?_, ?_, ?_⟩
  · show t'.regs.SP.toBitVec.toNat % 16 = 0
    rw [hspk]; exact hsa
  · show t'.regs.X30.toBitVec = ret.toBitVec
    rw [show t'.regs.X30 = ret.toUInt64 from hx30]; rfl
  · rw [hdm, hspk, hsp]
    have hm' : s.dmem =⋆ FrameParts cfg ra t ⋆
        (Eq (args.At ((geometry cfg).bodySp t.regs.SP.toBitVec)) ⋆
          Owned ((geometry cfg).out - args.length)
            ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆
          (geometry cfg).LocalArea t.regs.SP.toBitVec L) ⋆
        Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R := by
      rw [← args_at_bodySp hlen]
      exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => (geometry cfg).bodyArea_split hlen hout hA h) h) (fun _ h => h) h)
        (fun _ h => h) hm
    exact sep_of_eq hm' (by ac_rfl)

/-- **From the callee's return to the frame**: a return `u` from the callee entered at `t'` (only
`x16`, `x17`, `x30` and the flags changed from the call-site state `s`: `Keeps` does not keep
NZCV, which a direct call's veneer may change), with `AAPCS64.Ret` over the arguments' bytes
owned at `t'`'s `sp` and the callee's rest `Fr ⋆ LocalArea L' ⋆ outRest ⋆ R'`, is back in
`FrameInvS` with the body area's contents `Owned out base ⋆ L'` (the outgoing area owned, its
contents forgotten: `bodyArea_of_parts`) and the rest `R'`. The registers come from `s`,
through `t'` (`AAPCS64.SavedRegs`): `sp` is `B`, `x29` is kept (so, when `fpToCfa = some f`, it
is the frame pointer `E − f`; a record without a frame pointer says nothing of `x29`), and every
callee-saved register the frame does not save is as on entry. The frame has a record, so it
keeps nothing live in `x30`. -/
theorem FrameInvS.of_retArgs {cfg : FrameConfig} {e : Nat} {args : List UInt8}
    {S L' R R' : Mem 64 → Prop} {ra ret : Int64} {t s t' u : MachineData}
    (hrec : cfg.record = true) (hlen : args.length ≤ (geometry cfg).out)
    (hF : FrameInvS cfg e S R ra t s) (hk : Keeps [.X16, .X17, .X30] s t')
    (hret : AAPCS64.Ret e
      (Owned args.length t'.regs.SP.toBitVec ⋆
        (FrameParts cfg ra t ⋆ (geometry cfg).LocalArea t.regs.SP.toBitVec L' ⋆
          Owned ((geometry cfg).out - args.length)
            ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆ R'))
      ret t' u) :
    FrameInvS cfg e
      (Owned (geometry cfg).out ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆ L') R' ra t u := by
  obtain ⟨hal, hroom, hsp, hfp, -, hcs, -⟩ := hF
  obtain ⟨husp, hsaved, hm⟩ := hret
  have hkr : ∀ r, r ∉ [XReg.X16, .X17, .X30] → t'.regs.getXReg r = s.regs.getXReg r :=
    fun _ hr => hk.xreg hr
  have hspk := hk.sp
  have hA : (geometry cfg).A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    simp only [geometry_N, geometry_A_b, FrameConfig.N] at hroom ⊢
    omega
  have hout : (geometry cfg).out ≤ (geometry cfg).A_b := by
    simp only [geometry_out, geometry_A_b]; exact cfg.out_le_A_b
  have hB : t'.regs.SP.toBitVec = (geometry cfg).bodySp t.regs.SP.toBitVec := by
    rw [hspk]; exact hsp
  refine ⟨hal, hroom, husp.trans hB, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have h29 : t'.regs.getXReg .X29 = s.regs.getXReg .X29 := hkr .X29 (by simp)
    rw [← hfp f hf, hsaved.2.2.2.2.2.2.2.2.2.2]
    exact congrArg UInt64.toBitVec h29
  · intro h; simp only [geometry_record, hrec] at h; exact absurd h (by decide)
  · intro r hr
    rw [← hcs r hr, ← hkr r.xreg (by cases r <;> simp [CalleeSaved.xreg])]
    obtain ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, -⟩ := hsaved
    cases r
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact h27
    · exact h28
  · rw [hB, owned_args_bodySp hlen] at hm
    have hm' : u.dmem =⋆
        (Owned args.length ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
          Owned ((geometry cfg).out - args.length)
            ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆
          (geometry cfg).LocalArea t.regs.SP.toBitVec L') ⋆
        (FrameParts cfg ra t ⋆ Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R') := by
      ecancel
    rw [← Owned.split _ _ _ (by omega), show args.length + ((geometry cfg).out - args.length) =
      (geometry cfg).out by omega] at hm'
    have hm'' : u.dmem =⋆ (geometry cfg).BodyArea t.regs.SP.toBitVec
          (Owned (geometry cfg).out ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆ L') ⋆
        (FrameParts cfg ra t ⋆ Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R') :=
      sep_mono (fun _ h => (geometry cfg).bodyArea_of_parts hout hA h) (fun _ h => h) hm'
    exact sep_of_eq hm'' (by ac_rfl)

/-! ## The call rule -/

/-- **The call rule's run**, for any frame: `callSeq_always` and the callee's run from the entry
the call reaches, with the routing's invariant `Seg` and the callee's `Keep`, stopping at
`Halt`, the return to the continuation with `sp` at the call site's `C` or the enclosing run's
`Stop`. The frame enters through the call site's state `s` (aligned, at `C`, its memory
`CallReady` over some rest), `Seg` at the call sequence's own states and the skipped call's
continuation, the callee's runs (`Post`, from each entry the call reaches) and `Seg` at a
callee's entry from `Keep`. `callRule_correct` (the static frame's `CallRule`) and
`callRule_dyn_correct` (`CallRuleD`) are this with their frames' invariants. -/
theorem callRule_run [PACFunction] (M : LinkModel) (cm : CodeModel) (nullable : Bool)
    (sym skip : Kraken.Label) (off : Int64) (before rest : Code)
    [WellFormedLayout (callUnit before cm nullable sym skip off rest)] (a slot : Int64)
    (C : BitVec 64) (Stop Seg Keep : MachineState → Prop) (Pv : MachineData → Prop)
    (Post : MachineData → MachineState → Prop) (s : MachineData) :
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret C st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    A64Layout U → (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (acc = .gotCall → M.got sym = some slot) →
    (∀ st, Stop st → st.pc ∉ callAddrs cm nullable P) →
    (acc = .branch →
      AlignedVeneerAvoiding M.resolver X (P + off) a (fun st => Halt st ∨ ¬Seg st) Pv) →
    (acc = .branch → Pv { s with regs := s.regs.setXReg .X30 ret.toUInt64 }) →
    SpAligned s → s.regs.SP.toBitVec = C →
    (∃ Rest, s.dmem =⋆ LinkModel.CallReady acc slot a Rest) →
    (∀ u, CallSeqState cm nullable P a slot s u → Seg u) →
    (skipped → Seg ⟨{ s with regs := s.regs.setXReg .X16 0 }, ret⟩) →
    (¬skipped → ∀ st, Called a ret s st → Reach s st.data →
      Always Keep (gstepUntil (alignedMachine M.resolver) SpAligned X Halt) (Post st.data) st) →
    (¬skipped → ∀ st, Called a ret s st → Reach s st.data → Keep st → Seg st) →
    Always Seg (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
      (fun st => if skipped then
          Returned ret C st ∧ SpAligned st.data ∧
            st.data = { s with regs := s.regs.setXReg .X16 0 }
        else Called a ret s st ∧ Reach s st.data ∧ SpAligned st.data ∧
          Always Keep (gstepUntil (alignedMachine M.resolver) SpAligned X Halt) (Post st.data) st)
      ⟨s, P⟩ := by
  intro U X P ret acc skipped Halt Reach h4 halign hgot hStop hbr hPv hsa hC hmem hseq hskip
    hcallee hentry
  obtain ⟨Rest, hmem⟩ := hmem
  have hrun := callSeq_always M cm nullable sym skip off before rest a slot Rest Seg Halt Pv s h4
    halign hgot (Frame.halt_not_mem_callAddrs hStop C) hbr hPv hmem hseq hskip
    (fun hsk st hc hr => hentry hsk st hc hr (hcallee hsk st hc hr).init) hsa
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro ⟨std, pc⟩ ⟨hIst, hsa', hst⟩
  refine ⟨hIst, ?_⟩
  by_cases hsk : nullable = true ∧ a = 0
  · -- The call skipped: only `x16` changed, so `sp` is still `C`.
    rw [ite_eq_left hsk] at hst
    show if nullable = true ∧ a = 0 then _ else _
    rw [ite_eq_left hsk]
    obtain ⟨hpc, hd⟩ := hst
    refine ⟨⟨hpc, ?_⟩, hsa', hd⟩
    rw [hd]
    show (s.regs.setXReg .X16 0).SP.toBitVec = C
    rw [SP_setXReg]
    exact hC
  · rw [ite_eq_right hsk] at hst
    show if nullable = true ∧ a = 0 then _ else _
    rw [ite_eq_right hsk]
    obtain ⟨hcall, hreach⟩ := hst
    exact ⟨hcall, hreach, hsa', hcallee hsk _ hcall hreach⟩

/-- **The call rule** (`CallRule`, stated in `AArch64Asm.Frame.Spec`), for every frame with a
record: `callRule_run` at the body's `B`, with the unwind cells and `CallStaysOut` as the
routing's invariant and the unwind cells and `StaysOut` as the callee's.

Some of `CallRule`'s premises are requirements of the contract, not dependencies of this proof:
* its own `cfg.record = true` is the outer `hrec`, which supplies it;
* `null sym = nullable`, `M.addrValue null sym = some a` and the `M.Call26At` half of the
  direct-path premise tie `a` and `off` to the symbol's binding in the link model; running the
  sequence, already linked with `off` and with `a` given, does not need them (as in
  `call_correct_aligned`);
* `a ≠ ret` (a taken call's callee is not its continuation) makes the callee's entry not a
  zero-step return (`Called.not_returned`), so a `CalleeContract` cannot be met by the empty run
  at the entry; the proof passes the callee's contract through, so it does not use it. -/
theorem callRule_correct [PACFunction] (cfg : FrameConfig) (hrec : cfg.record = true) :
    CallRule cfg := by
  intro cm nullable sym skip off before rest _ M null a slot T e args L L' R₀ R₀' ra t Stop Own
    Pre Mres U X P ret acc g E B base outRest R R' Fr S skipped Halt Reach _ hlen hPre h4 _hnull
    _hval halign hne hStop hbr hgot hcallee s hs
  have hF := hPre s hs
  have hcells : ∀ u : MachineData, u.dmem = s.dmem → UnwindCells cfg ra t u :=
    fun u hu => unwindCells_of_dmem hF.unwindCells hu
  refine callRule_run M cm nullable sym skip off before rest a slot B Stop
    (fun u => UnwindCells cfg ra t u.data ∧ CallStaysOut Own cm nullable P a slot ret B s u)
    (fun u => UnwindCells cfg ra t u.data ∧ StaysOut Own ret B u)
    (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })
    (fun en st' => Returned ret B st' ∧ SpAligned st'.data ∧
      FrameInvS cfg e (Owned g.out base ⋆ L') R' ra t st'.data ∧ Mres en st'.data) s
    h4 halign hgot hStop
    (fun hb => (hbr hb).2.mono fun st h => by
      rcases h with h | h
      · exact .inl h
      · by_cases hc : UnwindCells cfg ra t st.data
        · refine .inr (.inr (Classical.byContradiction fun hn => h ⟨hc, fun hsp hown => ?_⟩))
          exact absurd ⟨hsp, hown⟩ hn
        · exact .inr (.inl hc))
    (fun _ => ⟨s, hs, rfl⟩) hF.sp_aligned hF.2.2.1 ⟨_, callReady_frame hF.2.2.2.2.2.2⟩
    (fun u hu => ⟨hcells _ hu.keeps.1.dmem, fun _ _ => .inr hu⟩)
    (fun _ => ⟨hcells _ rfl, fun _ _ => .inl ⟨rfl, by
      show (s.regs.setXReg .X16 0).SP.toBitVec = B
      rw [SP_setXReg]
      exact hF.2.2.1⟩⟩)
    (fun hsk ⟨std, pc⟩ hcall hreach => by
      have hpc : pc = a := hcall.1
      subst hpc
      have hk := hcall.2.2.2
      refine eventually_weaken _ _ _ _ ?_
        (hcallee hsk s hs std hcall hreach (FrameInvS.callArgs hlen hF hk hcall.2.2.1))
      rintro u ⟨hIu, hret, hsau, hra, hmres⟩
      exact ⟨hIu, hret, hsau, FrameInvS.of_retArgs hrec hlen hF hk hra, hmres⟩)
    (fun _ st hcall _ h0 => ⟨hcells _ hcall.2.2.2.dmem, fun hsp hown => .inl (h0.2 hsp hown)⟩)

/-! ## The body's invariant over a call -/

/-- **`BodyInv` at every state of a call**, for any body: a run that keeps the caller's unwind cells
and is in none of the caller's own states `Own` at the body's `sp` `B`, except at the return to
`ret` and at states `Q` where the body's prover knows `BodyInv` (`hQ`), is a run that keeps
`BodyInv`, given `BodyInv` from its end on (`hk`, the rest of the body's run), when every state at
the body-row code is own (`hIn`). For a function, `InBody` is `bodyCode` and `Own` is
`OwnState (fnCode …) (cieCode …) (signedCode …) s ret` for the call from `s` to `ret`, which exempts
only CIE-row addresses, never body-row ones (`cieCode` excludes `bodyCode`). The run stops at
`Halt`, which includes the return and the body's own stop `Stop`, so it is a run of the body's
`gstepUntil … Stop`. Each phase of `CallRule`'s conclusion is such a run: the first, the call
sequence and the veneer, with `Q` the call sequence's own states (`CallSeqState`); the second, the
callee's, with no `Q` (`StaysOut`). At each own state the body's prover owes `BodyInv` there (`hQ`).
`CallSeqState.keeps` gives that state's registers, flags and memory from the call site's, which
settles `UnwindOk`, but not the clauses that depend on the instruction at the state's `pc`. On the
direct path the only own state is the call site's, at the `bl`, whose `CallAt` clause asks for
`EntersValidCallee`. On the GOT path, `CallAt` is vacuous at the `adrp`, `ldr` and `cbz`, and at the
`blr` (`P + 12`, reached only when `a ≠ 0`, with `x16 = a`) the prover owes two things. First,
`ValidEntry a`: `FunctionContract`'s own premise, of which `CalleeContract` says nothing. The slot's
`a` may be a veneer or a PLT entry rather than the procedure itself, and `ValidEntry` must admit it
as such. Second, the run `EntersValidCallee` asks for from `a`, with `x30 = ret`: the callee's
contract gives it, since `CalleeContract` is about the run from `a`, whatever code is there, a
veneer's included. The run's end, the return, is `hk`'s: there the prover owes `BodyInv` at the
continuation (in `CallExample`, `bodyInv_exit`), as at every state of the rest of the body. -/
theorem bodyInv_of_staysOut [PACFunction] {cfg : FrameConfig} {ra : Int64} {t : MachineData}
    {R : SymbolResolver} {X : Executable}
    {InBody ValidEntry : Int64 → Prop} {OwnF : MachineData → Int64 → MachineState → Prop}
    {Targets : Int64 → Int64 → Prop} {Own J Q Halt Stop : MachineState → Prop} {ret : Int64}
    {post post' : MachineState → Prop} {init : MachineState}
    (h : Always J (gstepUntil (alignedMachine R) SpAligned X Halt) post init)
    (hIn : ∀ u, InBody u.pc → Own u)
    (hJ : ∀ u, J u → UnwindCells cfg ra t u.data ∧
      (u.data.regs.SP.toBitVec = (geometry cfg).bodySp t.regs.SP.toBitVec → Own u →
        Returned ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u ∨ Q u))
    (hRet : ∀ u, Returned ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u → Halt u)
    (hStop : ∀ u, Stop u → Halt u)
    (hQ : ∀ u, UnwindCells cfg ra t u.data → Q u →
      BodyInv cfg ra t R X InBody OwnF ValidEntry Targets u)
    (hk : ∀ u, J u → post u →
      Always (BodyInv cfg ra t R X InBody OwnF ValidEntry Targets)
        (gstepUntil (alignedMachine R) SpAligned X Stop) post' u) :
    Always (BodyInv cfg ra t R X InBody OwnF ValidEntry Targets)
      (gstepUntil (alignedMachine R) SpAligned X Stop) post' init := by
  induction h with
  | done u hp => exact hk u hp.1 hp.2
  | step u mid hs _ ih =>
    obtain ⟨hj, hnH, hg⟩ := hs
    refine .step u mid ⟨?_, fun hs => hnH (hStop u hs), hg⟩ ih
    intro hin hsp
    rcases (hJ u hj).2 hsp (hIn u hin) with hr | hq
    · exact absurd (hRet u hr) hnH
    · exact hQ u (hJ u hj).1 hq hin hsp

/-- **At a body-row address, every state is the function's own** for every call: `cieCode`
excludes `bodyCode`, so `OwnState`'s exemption never applies there. `bodyInv_of_staysOut`'s
`hIn`, for a function. -/
theorem ownState_of_bodyCode [PACFunction] {c : CheckedFrameConfig} {parts : List FnPart}
    {W : Code} [Kraken.Layout W] {start : Nat} {s : MachineData} {ret : Int64} {u : MachineState}
    (h : bodyCode c parts W start u.pc) :
    OwnState (fnCode c parts W start) (cieCode c parts W start) (signedCode c parts W start) s
      ret u := by
  obtain ⟨j, hj, hpc⟩ := h
  refine ⟨⟨j, ?_, hpc⟩, fun hc => hc.1.2 ⟨j, hj, hpc⟩⟩
  unfold bodyIdx idxWhere at hj
  simpa [fnFrag_prog] using (List.mem_filter.1 hj).1

/-- **`StaysOut` gives `bodyInv_of_staysOut`'s premise**, with no `Q`: the callee's phase. -/
theorem staysOut_cells {cfg : FrameConfig} {ra : Int64} {t : MachineData}
    {Own : MachineState → Prop} {ret : Int64} {u : MachineState}
    (h : UnwindCells cfg ra t u.data ∧
      StaysOut Own ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u) :
    UnwindCells cfg ra t u.data ∧
      (u.data.regs.SP.toBitVec = (geometry cfg).bodySp t.regs.SP.toBitVec → Own u →
        Returned ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u ∨ False) :=
  ⟨h.1, fun hsp hin => .inl (h.2 hsp hin)⟩

/-! ## Without the caller's own code -/

/-- **`CallRule` without `Own`** (`Own := fun _ => False`): the rule as 17.5 stated it, before the
callee had to stay out of the caller's code. Every callee and veneer stays out of no code, so the
callee's contract is the one with the unwind cells alone, the veneer avoids `Halt` and the states
without the cells, and the conclusion keeps the unwind cells at every state. -/
theorem CallRule.cells [PACFunction] {cfg : FrameConfig} (h : CallRule cfg) :
  ∀ (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (M : LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (args : List UInt8) (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (Stop : MachineState → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop),
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let base := g.bodyAddr E
    let outRest := Owned (g.out - args.length) (base + .ofNat 64 args.length)
    let R := LinkModel.CallReady acc slot a R₀
    let R' := LinkModel.CallReady acc slot a R₀'
    let Fr := FrameParts cfg ra t
    let S := Args args base ⋆ outRest ⋆ L
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret B st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    cfg.record = true → args.length ≤ g.out →
    (∀ s, Pre s → FrameInvS cfg e S R ra t s) →
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (¬skipped → a ≠ ret) →
    (∀ st, Stop st → st.pc ∉ callAddrs cm nullable P) →
    (acc = .branch → M.Call26At null T P sym off ∧
      AlignedVeneerAvoiding M.resolver X (P + off) a
        (fun st => Halt st ∨ ¬UnwindCells cfg ra t st.data)
        (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })) →
    (acc = .gotCall → M.got sym = some slot) →
    (¬skipped →
      ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
        AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ (Fr ⋆ g.LocalArea E L ⋆ outRest ⋆ R))
          ret t' →
        Always (fun u => UnwindCells cfg ra t u.data)
          (gstepUntil (alignedMachine M.resolver) SpAligned X
            (fun st => Returned ret B st ∨ Stop st))
          (fun st => Returned ret B st ∧ SpAligned st.data ∧
            AAPCS64.Ret e (Owned args.length t'.regs.SP.toBitVec ⋆
              (Fr ⋆ g.LocalArea E L' ⋆ outRest ⋆ R')) ret t' st.data ∧
            Mres t' st.data)
          ⟨t', a⟩) →
    ∀ s, Pre s →
      Always (fun u => UnwindCells cfg ra t u.data)
        (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
        (fun st => if skipped then
            Returned ret B st ∧ SpAligned st.data ∧
              st.data = { s with regs := s.regs.setXReg .X16 0 }
          else Called a ret s st ∧ Reach s st.data ∧ SpAligned st.data ∧
            Always (fun u => UnwindCells cfg ra t u.data)
              (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
              (fun st' => Returned ret B st' ∧ SpAligned st'.data ∧
                FrameInvS cfg e (Owned g.out base ⋆ L') R' ra t st'.data ∧ Mres st.data st'.data)
              st)
        ⟨s, P⟩
 := by
  intro cm nullable sym skip off before rest _ M null a slot T e args L L' R₀ R₀' ra t Stop Pre
    Mres U X P ret acc g E B base outRest R R' Fr S skipped Halt Reach hrec hlen hPre h4 hnull
    hval halign hne hStop hbr hgot hcallee s hs
  have hrule := h cm nullable sym skip off before rest M null a slot T e args L L' R₀ R₀' ra t
    Stop (fun _ => False) Pre Mres hrec hlen hPre h4 hnull hval halign hne hStop
    (fun hb => ⟨(hbr hb).1, (hbr hb).2.mono fun _ h =>
      h.elim Or.inl fun h => h.elim Or.inr fun h => h.2.elim⟩) hgot
    (fun hsk s hs t' hc hr ha => Always.mono (fun u h => ⟨h, StaysOut.of_false _ _ u⟩)
      (fun _ _ _ h => h) (fun _ _ h => h) (hcallee hsk s hs t' hc hr ha)) s hs
  refine Always.mono (fun _ h => h.1) (fun _ _ _ h => h) ?_ hrule
  intro st _ hst
  by_cases hsk : nullable = true ∧ a = 0
  · rw [ite_eq_left hsk] at hst ⊢; exact hst
  · rw [ite_eq_right hsk] at hst ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hst
    exact ⟨h1, h2, h3, Always.mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ h => h) h4⟩

end AArch64Asm.Frame
