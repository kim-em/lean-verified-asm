/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.LeaveStates
public import AArch64Asm.Frame.Proof.Function
public import VerifiedAsm.Segments

/-!
# The activation's trace decomposition with its frame states

Milestone 20, step 20.14d: `FnSegments.states`, from `FunctionContractP`'s trace decomposition
(`FnSegments`) to the same decomposition with each prologue state's description (`ProAt` at its
index) and each epilogue state's (`EpiAt` at its index, or the return), `FnStates`.

Each prologue state is the end of a raw prefix to the prologue's end from the entry
(`Reach.mem_src`), so `enter_states` applies; its executed-instruction count is below the
prologue's run's (`enterSteps`) since the state is not at the prologue's end (`proPc_end`).
Each epilogue state is the end of a raw prefix to the return from the exit state `m'`, which is
in `FrameInv … R'` at an exit `j`, so `leave_states` applies at the epilogue's index
(`exit_split`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-- **A prologue state**, the end of a raw prefix to the prologue's end that is not there: at the
prologue's index of its executed-instruction count (`proPc`), aligned, in `ProAt` of it. -/
theorem pro_stateAt (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hne : ¬u.pc = W.toExecutable.addrOf (i + (enter c).prog.length)) :
    ProStateAt c W i e R ra t u := by
  obtain ⟨hle, hpc, -, hat⟩ := enter_states c Rs hW hroom hcall
    (fun _ h => by rw [enter_length] at h; exact h) hr
  refine ⟨tr.length, ?_, hpc, hat⟩
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · refine absurd ?_ hne
    rw [hpc, heq]
    exact congrArg (fun n => W.toExecutable.addrOf (i + n))
      ((geometry c.cfg).proPc_end defaultProbeLabel)

/-- **The activation's trace decomposition with its frame states**: for a function linked as
`fl` at `before`, entered in `t` with `FunctionContractP`'s premises, `FnSegments` gives
`FnStates`: each prologue state in `ProAt` at its index, and each epilogue state in `EpiAt` at
its index or the return after the `ret`. -/
theorem FnSegments.states (c : CheckedFrameConfig) (parts : List FnPart) {before fl after : Code}
    [WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {e : Nat}
    {R R' : Mem 64 → Prop} {ra : Int64} {Q : MachineData → MachineData → Prop}
    {t : MachineData} {I : MachineState → Prop} {Jb : MachineData → MachineState → Prop}
    {name : String} (hlink : LinkedAs (fnProg c name parts) fl)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (h : FnSegments c parts (before ++ (fl ++ after)) before.length
      (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) e R R' ra Q t I Jb) :
    FnStates c parts (before ++ (fl ++ after)) before.length
      (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) e R R' ra Q t I Jb := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  -- The unit, `W`, with the prologue `P`.
  generalize hP : (enter c (probeLabel name)).prog = P at *
  generalize hWd : before ++ ((P ++ (bfl ++ (epilogue c).prog)) ++ after) = W at *
  have hW : CodeAt W before.length (enter c (probeLabel name)).prog := by
    have := CodeAt.mid before P ((bfl ++ (epilogue c).prog) ++ after)
    rw [← hWd, hP]
    simpa using this
  have pro := fun {tr u} => pro_stateAt c Rs hW hroom hcall (tr := tr) (u := u)
  -- An epilogue state, from the exit state `m'` at exit `j`.
  have epi : ∀ j ∈ exits c parts, ∀ m' : MachineState, FrameInv c.cfg e R' ra t m'.data →
      m'.pc = W.toExecutable.addrOf (before.length + (enter c).prog.length + j) →
      ∀ tr u, Reach machine (Executable.withResolver W.toExecutable Rs)
        (Returned ra t.regs.SP.toBitVec) m' tr u →
      EpiStateAt c W before.length j ra t m'.data u := by
    intro j hj m' hs hpc tr u hr
    obtain ⟨A, C, hWe, hA⟩ := exit_split (before := before) (after := after)
      (lbl := probeLabel name) hb hj
    rw [hP, hWd] at hWe
    have hk : W[A.length + (leave c).prog.length]? = some retInstr := by
      rw [hWe, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp
    have hWl : CodeAt W A.length (leave c).prog := by
      rw [hWe]; exact CodeAt.mid A (leave c).prog ([retInstr] ++ C)
    rw [hA] at hk hWl
    obtain ⟨d, pc⟩ := m'
    simp only at hpc hs ⊢
    subst hpc
    rcases leave_states c Rs hWl hk hs hr with ⟨hle, hupc, -, hat⟩ | ⟨-, hret, -, hat⟩
    · exact .inl ⟨tr.length, hle, by rw [hupc], hat⟩
    · exact .inr ⟨hret, hat⟩
  unfold FnSegments FnSegmentsBy at h
  unfold FnStates FnSegmentsBy
  intro _ _ _ _ _ _ tr u hr
  rcases h tr u hr with ⟨hr1, hall, hu, hne⟩ | ⟨tr₁, m, tr₂, htr, hr1, hlen, hall1, hend, hfi, hsa, hrest⟩
  · refine .inl ⟨hr1, fun p hp => ⟨hall p hp, ?_⟩, ⟨hu, pro hr1 hne⟩, hne⟩
    obtain ⟨tr', hr', hne'⟩ := hr1.mem_src p hp
    exact pro hr' hne'
  · refine .inr ⟨tr₁, m, tr₂, htr, hr1, hlen, fun p hp => ⟨hall1 p hp, ?_⟩, hend, hfi, hsa, ?_⟩
    · obtain ⟨tr', hr', hne'⟩ := hr1.mem_src p hp
      exact pro hr' hne'
    rcases hrest with hbody | ⟨tr₂', m', tr₃, h2, hr2, hb2, hbm, hfi', hq, j, hj, hpc, hsp, hr3,
      hall3, hu3⟩
    · exact .inl hbody
    · refine .inr ⟨tr₂', m', tr₃, h2, hr2, hb2, hbm, hfi', hq, j, hj, hpc, hsp, hr3,
        fun p hp => ⟨hall3 p hp, ?_⟩, ⟨hu3, epi j hj m' hfi' hpc tr₃ u hr3⟩⟩
      obtain ⟨tr', hr', -⟩ := hr3.mem_src p hp
      exact epi j hj m' hfi' hpc tr' p.1 hr'

end AArch64Asm.Frame
