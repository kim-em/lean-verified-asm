/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynFrame
public import AArch64Asm.Frame.Proof.CallP
import Kraken.SeparationTactics
import all Kraken.Separation
import all Kraken.Mem

/-!
# A dynamic frame's call rules

Milestone 21, step 21.5a: `callRule_dyn_correct : ∀ cfg, CallRuleD cfg` and
`callRuleP_dyn_correct : ∀ cfg, CallRulePD cfg`, the call rules of
`AArch64Asm.Frame.DynSpec` for a call from a dynamic frame's body, at whatever `sp` `C` the
dynamic area left. Each is the generic run of its static rule (`callRule_run`,
`callRuleP_run`) at `C`, with the activation told by `x29` rather than `sp`
(`CallStaysOutD`, `StaysOutD`), and the frame's side the dynamic one:
* into the callee, `FrameInvD.callArgs`: the callee gets the remaining budget below `C`, the
  arguments at `C`, and the static frame, the live blocks and the rest of the outgoing area as
  its untouched rest;
* back, `FrameInvD.of_retArgs`: `FrameInvD` at `C` again, the outgoing area owned and the blocks
  the callee returns (the same extents).

Neither needs a premise of its own: `FrameInvD` says the frame is dynamic, so it has a record and
a frame pointer, and `sp` is aligned at every call (`FrameInvD.sp_aligned`). As in
`callRule_correct`, `null sym = nullable`, `M.addrValue null sym = some a` and the
`M.Call26At` half of the direct-path premise are requirements of the contract that running the
linked sequence does not need.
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

/-- **The call rule of a dynamic frame** (`CallRuleD`): `callRule_run` at the call site's `C`,
with the unwind cells and `CallStaysOutD` as the routing's invariant and the unwind cells and
`StaysOutD` as the callee's. -/
theorem callRule_dyn_correct [PACFunction] (cfg : FrameConfig) : CallRuleD cfg := by
  intro cm nullable sym skip off before rest _ M null a slot T e args L L' R₀ R₀' ra gh bs' t
    Stop Own Pre Mres U X P ret acc g E B C F used outRest R R' Fr Lm Lm' skipped Halt Reach hlen
    hbs _ hPre h4 _hnull _hval halign _hne hStop hbr hgot hcallee s hs
  have hF := hPre s hs
  have hcells : ∀ u : MachineData, u.dmem = s.dmem → UnwindCells cfg ra t u :=
    fun u hu => unwindCells_of_dmem hF.unwindCells hu
  refine callRule_run M cm nullable sym skip off before rest a slot C Stop
    (fun u => UnwindCells cfg ra t u.data ∧ CallStaysOutD F Own cm nullable P a slot ret C s u)
    (fun u => UnwindCells cfg ra t u.data ∧ StaysOutD F Own ret C u)
    (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })
    (fun en st' => Returned ret C st' ∧ SpAligned st'.data ∧
      FrameInvD cfg e L' (Owned g.out C) R' ra { gh with blocks := bs' } t st'.data ∧
      Mres en st'.data) s
    h4 halign hgot hStop
    (fun hb => (hbr hb).2.mono fun st h => by
      rcases h with h | h
      · exact .inl h
      · by_cases hc : UnwindCells cfg ra t st.data
        · refine .inr (.inr (Classical.byContradiction fun hn => h ⟨hc, fun h29 hown => ?_⟩))
          exact absurd ⟨h29, hown⟩ hn
        · exact .inr (.inl hc))
    (fun _ => ⟨s, hs, rfl⟩) hF.sp_aligned hF.2.2.2.1
    ⟨_, callReady_frame hF.2.2.2.2.2.2.2.2.2⟩
    (fun u hu => ⟨hcells _ hu.keeps.1.dmem, fun _ _ => .inr hu⟩)
    (fun _ => ⟨hcells _ rfl, fun _ _ => .inl ⟨rfl, by
      show (s.regs.setXReg .X16 0).SP.toBitVec = C
      rw [SP_setXReg]
      exact hF.2.2.2.1⟩⟩)
    (fun hsk ⟨std, pc⟩ hcall hreach => by
      have hpc : pc = a := hcall.1
      subst hpc
      have hk := hcall.2.2.2
      refine eventually_weaken _ _ _ _ ?_
        (hcallee hsk s hs std hcall hreach (FrameInvD.callArgs hF hk hcall.2.2.1))
      rintro u ⟨hIu, hret, hsau, hra, hmres⟩
      exact ⟨hIu, hret, hsau, FrameInvD.of_retArgs hlen hbs hF hk hra, hmres⟩)
    (fun _ st hcall _ h0 => ⟨hcells _ hcall.2.2.2.dmem, fun h29 hown => .inl (h0.2 h29 hown)⟩)

/-- **The call rule of a dynamic frame, at trace level** (`CallRulePD`): `callRuleP_run` at the
call site's `C`, with the unwind cells, `K` and `CallStaysOutD` as the routing's invariant
(`CallSegInvD`), and the callee's `CalleeAtD` from the frame (`FrameInvD.callArgs`) and back
(`FrameInvD.of_retArgs`). -/
theorem callRuleP_dyn_correct [PACFunction] (cfg : FrameConfig) : CallRulePD cfg := by
  intro cm nullable sym skip off before rest _ M null a slot T e args L L' R₀ R₀' ra gh bs' t
    Stop Own K Pre Mres Jk Qk U X P ret acc g E B C F used outRest R R' Fr Lm Lm' skipped Halt
    Reach Keep Back Seq n seqEnd Routed hlen hbs _ hPre hK hKskip h4 _hnull _hval halign hne hStop
    hbr hgot hcallee hcont s hs
  have hF := hPre s hs
  have hcells : ∀ u : MachineData, u.dmem = s.dmem → UnwindCells cfg ra t u :=
    fun u hu => unwindCells_of_dmem hF.unwindCells hu
  have hcalled_of : ¬skipped → ∀ m, Routed s m → Called a ret s m ∧ Reach s m.data :=
    fun hsk _ ⟨_, _, _, _, _, _, _, hE⟩ => hE.2 hsk
  refine callRuleP_run M cm nullable sym skip off before rest a slot C Stop K
    (fun u => UnwindCells cfg ra t u.data ∧ K u ∧
      CallStaysOutD F Own cm nullable P a slot ret C s u)
    (fun u => UnwindCells cfg ra t u.data ∧ K u ∧ StaysOutD F Own ret C u)
    (fun u => Keep u ∧ StaysOutD F Own ret C u)
    (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })
    (FrameInvD cfg e L' (Owned g.out C) R' ra { gh with blocks := bs' } t) Mres
    (fun en st => AAPCS64.Ret (e - used) (Owned args.length en.data.regs.SP.toBitVec ⋆
      (Fr ⋆ g.LocalArea E Lm' ⋆ Blocks g.out B bs' ⋆ outRest ⋆ R')) ret en.data st.data ∧
      Mres en.data st.data) Jk Qk s h4
    halign hne hgot (hStop s hs)
    (fun hb => (hbr hb).2.mono fun st h => by
      rcases h with h | h
      · exact .inl h
      · by_cases hc : UnwindCells cfg ra t st.data
        · by_cases hk : K st
          · refine .inr (.inr (Classical.byContradiction fun hn =>
              h ⟨hc, hk, fun h29 hown => ?_⟩))
            exact absurd ⟨h29, hown⟩ hn
          · exact .inr (.inl fun h => hk h.2)
        · exact .inr (.inl fun h => hc h.1))
    (fun _ => ⟨s, hs, rfl⟩) hF.sp_aligned ⟨_, callReady_frame hF.2.2.2.2.2.2.2.2.2⟩
    (fun u hu => ⟨hcells _ hu.keeps.1.dmem, hK s hs u hu, fun _ _ => .inr hu⟩)
    (fun hsk => ⟨hcells _ rfl, hKskip hsk s hs, fun _ _ => .inl ⟨rfl, by
      show (s.regs.setXReg .X16 0).SP.toBitVec = C
      rw [SP_setXReg]
      exact hF.2.2.2.1⟩⟩)
    (fun hsk => hKskip hsk s hs)
    (fun hsk m hro => by
      have hcall := (hcalled_of hsk m hro).1
      refine (hcallee hsk s hs m hro (FrameInvD.callArgs hF hcall.2.2.2 hcall.2.2.1)).weaken
        (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) fun _ _ h => h)
    (fun _ h => ⟨h.1.1, h.1.2, fun h29 hown => .inl (h.2 h29 hown)⟩)
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    (fun hsk en st hro hk _ _ hq => ⟨hk.1.2, FrameInvD.of_retArgs hlen hbs hF
      (hcalled_of hsk en hro).1.2.2.2 hq.1, hq.2⟩)
    (fun en hro m hb => hcont s hs en hro m hb)

end AArch64Asm.Frame
