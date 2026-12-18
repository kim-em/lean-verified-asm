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
frame with a record. `CallRule`'s statement is proved as 17.5 stated it.

The proof has two phases, each an `Always (UnwindCells cfg ra t)` run under
`gstepUntil alignedMachine SpAligned X Halt`, `Halt` being the return to the continuation or the
enclosing run's `Stop`:
* **the call sequence**, from the call-site state to the continuation (skipped) or the callee's
  entry, is `callSeq_always` (`AArch64Asm.Link.Aligned`), with the caller's unwind cells as the
  invariant. They are a property of memory (`unwindCells_of_dmem`) and hold at the call site
  (`FrameInvS.unwindCells`); the veneer keeps them by `CallRule`'s `AlignedVeneerAvoiding`
  premise, and `Frame.halt_not_mem_callAddrs` keeps `Halt` off the call's own instructions. The
  call site's memory is `CallReady` with the frame as part of its rest (`callReady_frame`). A
  skipped call changes only `x16`, so `sp` is still `B` and the continuation is a `Returned`
  state; a taken call reaches `Called` with `CallRule`'s `Reach`.
* **the callee**, from that entry, is `CallRule`'s `CalleeContract`, applied to the entry the call
  actually reached, with the caller's unwind cells as its `Keep`: its result facts `Mres t'` are
  those of the callee's entry `t'`, the state the first phase ends in.

Between the two are the frame's memory and registers:
* `FrameInvS.callArgs`: the call-site `FrameInvS` gives the callee's `AAPCS64.CallArgs`. The body
  area splits into the arguments, the rest of the outgoing area and `LocalArea L`
  (`Geometry.bodyArea_split`), and the arguments at the body area's start are at `B`, the
  callee's entry `sp` (`args_at_bodySp`: a frame with outgoing arguments is not `onePush`, so its
  body area is at `B`, `bodyBase_of_out_ne`);
* `FrameInvS.of_retArgs`: the callee's `AAPCS64.RetArgs` gives `FrameInvS` back, with the
  arguments' bytes owned, merged with the rest of the outgoing area (`Owned.split`) and the
  locals into the body area (`Geometry.bodyArea_of_parts`). `sp` and `x19`–`x29` come from the
  call site through the entry (`Keeps` and `AAPCS64.SavedRegs`); with a record nothing is live
  in `x30`.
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
  have : cfg.shape ≠ .onePush := by
    unfold FrameConfig.shape shapeOf
    split
    · split <;> simp
    · split
      · simp
      · split
        · rename_i h'; exact absurd h'.1 h
        · simp
  simp [FrameConfig.bodyBase, this]

/-- With an outgoing area, the body area's start is the body's `sp`. -/
theorem bodyAddr_of_out_ne {cfg : FrameConfig} {E : BitVec 64} (h : cfg.out ≠ 0) :
    (geometry cfg).bodyAddr E = (geometry cfg).bodySp E := by
  simp [Geometry.bodyAddr, bodyBase_of_out_ne h]

/-- The outgoing arguments, at the body area's start, are at the body's `sp`, where the callee
finds them (`AAPCS64.CallArgs`): an empty list is nowhere, and a nonempty one needs an outgoing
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
`Reach` keeps it on the GOT path) is in `AAPCS64.CallArgs` with the frame's reservation `e` below `B`, the
arguments at `B`, and the frame's own parts, the locals' part of the body area (`LocalArea`), the
rest of the outgoing area and the rest of memory as its untouched rest (`bodyArea_split`). -/
theorem FrameInvS.callArgs {cfg : FrameConfig} {e : Nat} {args : List UInt8}
    {L R : Mem 64 → Prop} {ra ret : Int64} {t s t' : MachineData}
    (hlen : args.length ≤ (geometry cfg).out)
    (hF : FrameInvS cfg e (Args args ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Owned ((geometry cfg).out - args.length)
          ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆ L) R ra t s)
    (hk : Keeps [.X16, .X17, .X30] s t') (hx30 : t'.regs.getXReg .X30 = ret.toUInt64) :
    AAPCS64.CallArgs e args
      (FrameParts cfg ra t ⋆ (geometry cfg).LocalArea t.regs.SP.toBitVec L ⋆
        Owned ((geometry cfg).out - args.length)
          ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆ R)
      ret t' := by
  have hsa := hF.sp_aligned
  obtain ⟨-, hroom, hsp, -, -, -, hm⟩ := hF
  have hA : (geometry cfg).A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    simp only [geometry_N, geometry_A_b, FrameConfig.N] at hroom ⊢
    omega
  have hout : (geometry cfg).out ≤ (geometry cfg).A_b := by
    simp only [geometry_out, geometry_A_b]; exact cfg.out_le_A_b
  obtain ⟨-, hspk, -, -, hdm⟩ := hk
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
NZCV, which a direct call's veneer may change), with `AAPCS64.RetArgs` over the
callee's rest `Fr ⋆ LocalArea L' ⋆ outRest ⋆ R'`, is back in `FrameInvS` with the body area's
contents `Owned out base ⋆ L'` (the outgoing area owned, its contents forgotten:
`bodyArea_of_parts`) and the rest `R'`. The registers come from `s`, through `t'`
(`AAPCS64.SavedRegs`): `sp` is `B`, `x29` is kept (so, when `fpToCfa = some f`, it is the
frame pointer `E − f`; a record without a frame pointer says nothing of `x29`), and every callee-saved register the
frame does not save is as on entry. The frame has a record, so it keeps nothing live in `x30`. -/
theorem FrameInvS.of_retArgs {cfg : FrameConfig} {e : Nat} {args : List UInt8}
    {S L' R R' : Mem 64 → Prop} {ra ret : Int64} {t s t' u : MachineData}
    (hrec : cfg.record = true) (hlen : args.length ≤ (geometry cfg).out)
    (hF : FrameInvS cfg e S R ra t s) (hk : Keeps [.X16, .X17, .X30] s t')
    (hret : AAPCS64.RetArgs e args
      (FrameParts cfg ra t ⋆ (geometry cfg).LocalArea t.regs.SP.toBitVec L' ⋆
        Owned ((geometry cfg).out - args.length)
          ((geometry cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 args.length) ⋆ R')
      ret t' u) :
    FrameInvS cfg e
      (Owned (geometry cfg).out ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆ L') R' ra t u := by
  obtain ⟨hal, hroom, hsp, hfp, -, hcs, -⟩ := hF
  obtain ⟨husp, hsaved, hm⟩ := hret
  obtain ⟨hkr, hspk, -, -, -⟩ := hk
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

/-- **The call rule** (`CallRule`, stated in `AArch64Asm.Frame.Spec`), for every frame with a
record.

Some of `CallRule`'s premises are requirements of the contract, not dependencies of this proof:
* its own `cfg.record = true` is the outer `hrec`, which supplies it;
* `null sym = nullable`, `M.addrValue null sym = some a` and the `M.Call26At` half of the
  direct-path premise tie `a` and `off` to the symbol's binding in the link model; running the
  sequence, already linked with `off` and with `a` given, does not need them (as in
  `call_correct_aligned`);
* `a ≠ ret` (a taken call's callee is not its continuation) makes the callee's entry not a
  zero-step return (`Called.not_returned`), so a `CalleeContract` cannot be met by the empty run
  at the entry; the proof passes the callee's contract through, so it does not use it. -/
theorem callRule_correct (cfg : FrameConfig) (hrec : cfg.record = true) : CallRule cfg := by
  intro cm nullable sym skip off before rest _ M null a slot T e args L L' R₀ R₀' ra t Stop Pre
    Mres U X P ret acc g E B base outRest R R' Fr S skipped Halt Reach _ hlen hPre h4 _hnull
    _hval halign hne hStop hbr hgot hcallee s hs
  have hF := hPre s hs
  have hsa := hF.sp_aligned
  have hmem : s.dmem =⋆ LinkModel.CallReady acc slot a
      (Fr ⋆ g.BodyArea E S ⋆ Reserve e B ⋆ R₀) :=
    callReady_frame hF.2.2.2.2.2.2
  have hseq := callSeq_always M cm nullable sym skip off before rest a slot
    (Fr ⋆ g.BodyArea E S ⋆ Reserve e B ⋆ R₀) (UnwindCells cfg ra t) Halt
    (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 }) s h4
    halign hgot (Frame.halt_not_mem_callAddrs hStop B) (fun hb => (hbr hb).2)
    (fun _ => ⟨s, hs, rfl⟩) hmem (fun u hu => unwindCells_of_dmem hF.unwindCells hu) hsa
  refine eventually_weaken _ _ _ _ ?_ hseq
  rintro ⟨std, pc⟩ ⟨hIst, hsa', hst⟩
  refine ⟨hIst, ?_⟩
  by_cases hsk : nullable = true ∧ a = 0
  · -- The call skipped: only `x16` changed, so `sp` is still `B`.
    rw [ite_eq_left hsk] at hst
    show if nullable = true ∧ a = 0 then _ else _
    rw [ite_eq_left hsk]
    obtain ⟨hpc, hd⟩ := hst
    refine ⟨⟨hpc, ?_⟩, hsa', hd⟩
    rw [hd]
    show (s.regs.setXReg .X16 0).SP.toBitVec = B
    rw [SP_setXReg]
    exact hF.2.2.1
  · -- The call taken: from the callee's entry, the callee's contract, back in `FrameInvS`.
    rw [ite_eq_right hsk] at hst
    show if nullable = true ∧ a = 0 then _ else _
    rw [ite_eq_right hsk]
    obtain ⟨hcall, hreach⟩ := hst
    refine ⟨hcall, hreach, hsa', ?_⟩
    have hst : (⟨std, pc⟩ : MachineState) = ⟨std, a⟩ := by rw [show pc = a from hcall.1]
    rw [hst] at hcall ⊢
    have hk := hcall.2.2.2
    have hargs := FrameInvS.callArgs hlen hF hk hcall.2.2.1
    refine eventually_weaken _ _ _ _ ?_ (hcallee hsk s hs std hcall hreach hargs)
    rintro u ⟨hIu, hret, hsau, hra, hmres⟩
    exact ⟨hIu, hret, hsau, FrameInvS.of_retArgs hrec hlen hF hk hra, hmres⟩

end AArch64Asm.Frame
