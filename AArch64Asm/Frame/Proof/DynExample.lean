/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynFunction
public import AArch64Asm.Frame.Proof.CallExample
import all Kraken.Separation
import all Kraken.Mem

/-!
# Example: a function with a dynamic frame, through `FunctionContractD`

Milestone 21, step 21.5b: a whole function with a dynamic frame, proved by `function_correct_dyn`
with its body premise discharged, in every unit it is placed in, linked against every resolver.

The function `exd_fn` has the frame `{ dynamic := true }` (`twoStep` with a record and a frame
pointer: `stp x29, x30, [sp, #-16]!; add x29, sp, #0`, then the body area, probed) and the empty
body; its epilogue is a dynamic frame's, which leaves from `x29` (`add sp, x29, #0`) whatever
`sp` the body left. `exd_correct`: from `AAPCS64.Call`, with room for the frame, the function
returns to `ra` with `AAPCS64.Ret` and `x0` as on entry.

**The body premise**: the body's start is its only exit, with `x29` the frame pointer
(`FrameInv`), so the run stops at once: in `FrameInvD` with no live block (`FrameInv.toD`), and
with `BodyInvD` there (`bodyInvD_at_instr`: the epilogue's first instruction is neither a call
nor a `br`, and the unwind state is the frame's).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm
open AArch64Asm.Link
open AArch64Asm.Frame.CallExample (instr_of_mem_dirs)

@[expose] public section

namespace AArch64Asm.Frame.DynExample

/-- **The body invariant at an instruction that is neither a call nor a `br`**: `BodyInvD` at
its address from the unwind state (`UnwindOk`) and the reservation (`InReserve`). -/
theorem bodyInvD_at_instr [PACFunction] {cfg : FrameConfig} {e : Nat} {ra : Int64}
    {t : MachineData} {W : Code} [WellFormedLayout W] {R : SymbolResolver} {InBody : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {ValidEntry : Int64 → Prop}
    {Targets : Int64 → Int64 → Prop} {k : Nat} {i : Instr} (hk : W[k]? = some (.instr i))
    (hcall : isCall (.instr i) = false) (hbr : isBrDir (.instr i) = false) {d : MachineData}
    (hu : UnwindOk cfg ra t d) (hr : InReserve cfg e t d) :
    BodyInvD cfg e ra t R W.toExecutable InBody OwnF ValidEntry Targets
      ⟨d, W.toExecutable.addrOf k⟩ := by
  intro _ _
  have hnot : ∀ (f : Kraken.Directive Instr ConstExpr → Bool), f (.instr i) = false →
      (∀ c : Kraken.Directive Instr ConstExpr, (∀ i', c ≠ .instr i') → f c = false) →
      ¬∃ c ∈ W.toExecutable.directivesAtAddress
        (W.toExecutable.addrOf k), f c.directive = true := by
    rintro f hfi hfo ⟨c, hc', hf⟩
    cases hd : c.directive with
    | instr i' =>
      have := instr_of_mem_dirs hk hc' hd
      subst this
      rw [hd, hfi] at hf
      cases hf
    | _ => rw [hd, hfo _ (fun _ h => by cases h)] at hf; cases hf
  refine ⟨hu, hr, fun h => ?_, fun h => ?_⟩
  · exact absurd h (hnot isCall hcall (fun c hc => by
      cases c with
      | instr i' => exact absurd rfl (hc i')
      | _ => rfl))
  · exact absurd h (hnot isBrDir hbr (fun c hc => by
      cases c with
      | instr i' => exact absurd rfl (hc i')
      | _ => rfl))

/-! ## The function -/

/-- The frame: dynamic, nothing else. -/
def exdCfg : CheckedFrameConfig := ⟨{ dynamic := true }, by decide⟩

theorem exd_dynamic : exdCfg.cfg.dynamic = true := rfl

theorem exd_guard : guardCheck exdCfg "exd_fn" [] = true := by decide +kernel

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem exd_rows : boundaryRows exdCfg [] = true := by decide +kernel

theorem exd_function : ∃ items, Frame.function exdCfg.cfg "exd_fn" [] = .ok items := by
  simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind,
    exd_guard, exd_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The epilogue's first instruction, `add sp, x29, #0`. -/
theorem exd_epilogue_head :
    ∃ i, (epilogue exdCfg).prog[0]? = some (.instr i) ∧ isCall (.instr i) = false ∧
      isBrDir (.instr i) = false :=
  ⟨_, rfl, rfl, rfl⟩

/-- **The function with a dynamic frame returns, with its argument kept**: for every unit
`before ++ (fnProg exdCfg "exd_fn" [] ++ after)`, every layout of it and every resolver, from
`AAPCS64.Call` with room for the frame, the function returns to `ra` with `sp` aligned,
`AAPCS64.Ret` and `x0` as on entry. It is `function_correct_dyn`, with the body premise met at
the body's start, its only exit. -/
theorem exd_correct [PACFunction] (before after : Code)
    [WellFormedLayout (before ++ (fnProg exdCfg "exd_fn" [] ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hroom : (geometry exdCfg.cfg).N + exdCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exdCfg.cfg e t) R ra t) :
    let W := before ++ (fnProg exdCfg "exd_fn" [] ++ after)
    Eventually (alignedStep Rs W.toExecutable)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed exdCfg.cfg e t) R ra t st.data ∧ st.data.regs.X0 = t.regs.X0)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W
  have hlr : exdCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  have hfn := function_correct_dyn exdCfg [] before (fnProg exdCfg "exd_fn" []) after Rs e R R ra
    (fun t s => s.regs.X0 = t.regs.X0) (fun _ _ _ => False) { xregs := [.X0] } t "exd_fn"
    (fun _ => False)
  simp only [hlr] at hfn
  have h := hfn exd_dynamic rfl exd_function (LinkedAs.refl _) (fun _ h => h.elim)
    (by decide) (fun s s' hag _ hq => (show s'.regs.getXReg .X0 = s.regs.getXReg .X0 from
      hag.1 .X0 (by simp)).trans hq) hroom (fun h => absurd h (by decide)) ?_ hcall
  · refine eventually_weaken _ _ _ _ (fun st h => ?_) h
    rcases h with ⟨h1, h2, h3, h4, -⟩ | ⟨_, _, _, h⟩
    · exact ⟨h1, h2, h3, h4⟩
    · exact h.elim
  · intro s hinv hargs _
    have hD := FrameInv.toD exd_dynamic hinv
    have hfp : s.regs.X29.toBitVec = dynFp exdCfg.cfg t.regs.SP.toBitVec :=
      hinv.2.2.2.1 _ rfl
    obtain ⟨i, hi, hcl, hbr⟩ := exd_epilogue_head
    have hlen : (enter exdCfg (probeLabel "exd_fn")).prog.length = (enter exdCfg).prog.length :=
      (geometry exdCfg.cfg).enterProg_length (probeLabel "exd_fn") defaultProbeLabel
    have hhl : headLen exdCfg = (enter exdCfg).prog.length := rfl
    have hk : W[before.length + headLen exdCfg]? = some (.instr i) := by
      rw [hhl]
      show (before ++ ((enter exdCfg (probeLabel "exd_fn")).prog ++
        (bodyProg exdCfg [] ++ (epilogue exdCfg).prog) ++ after))[_]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.append_assoc, List.getElem?_append_right
          (by omega),
        show bodyProg exdCfg [] = [] from rfl, List.nil_append,
        show (enter exdCfg).prog.length - (enter exdCfg (probeLabel "exd_fn")).prog.length = 0
          by omega,
        List.getElem?_append_left (by
          have := (List.getElem?_eq_some_iff.mp hi).1; exact this)]
      exact hi
    refine .done _ ⟨bodyInvD_at_instr hk hcl hbr ⟨hD.unwindCells,
      fun h => absurd h (by decide), fun f hf => hinv.2.2.2.1 f hf⟩ (FrameInvD.inReserve hD),
      .inl ⟨⟨⟨0, by
        simp [exits, exitsFrom], by simp⟩, hfp⟩, ⟨_, _, _, hD⟩, hargs.1, hD.sp_aligned,
        fun h => absurd h (by decide)⟩⟩

end AArch64Asm.Frame.DynExample
