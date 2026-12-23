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
index) and each epilogue state's (`EpiAt` at its index, or the return), `FnStates`. Milestone 21,
step 21.8a: for signed frames, with the entry before the signing, the prologue's states from the
signed entry (`x30 = lr`), and the epilogue's return's states (`x30 = ra` after `autiasp`).

Each prologue state is the end of a raw prefix to the prologue's end from the entry
(`Reach.mem_src`): the entry before the signing, or, past the signing (`sign_split`), a prefix of
the prologue from the signed entry (`Pac.signState`), so `enter_states` applies; its
executed-instruction count is below the prologue's run's (`enterSteps`) since the state is not
at the prologue's end (`proPc_end`). Each epilogue state is the end of a raw prefix to the return
from the exit state `m'`, which is in `FrameInv … R'` with `lr` and the entry's PAuth state at an
exit `j`, so `epi_states` applies at the epilogue's index (`exit_split`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-- **A prologue state**, the end of a raw prefix to the prologue's end that is not there: at the
prologue's index of its executed-instruction count (`proPc`), in `ProAt` of it. -/
theorem pro_stateAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hne : ¬u.pc = W.toExecutable.addrOf (i + (enter c).prog.length)) :
    ∃ n < enterSteps c, u.pc = W.toExecutable.addrOf (i + proPc c n) ∧
      ProAt c e R ra t n u.data := by
  obtain ⟨hle, hpc, -, hat⟩ := enter_states c Rs hW hroom hcall
    (fun _ h => by rw [enter_length] at h; exact h) hr
  refine ⟨tr.length, ?_, hpc, hat⟩
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · refine absurd ?_ hne
    rw [hpc, heq]
    exact congrArg (fun n => W.toExecutable.addrOf (i + n))
      ((geometry c.cfg).proPc_end defaultProbeLabel)

/-- **A raw prefix from the entry, through the signing**: with the signing (`signProg`) at index
`i` of `W`, from an entry `t` with `x30 = ra`, a raw prefix up to any stop is the entry itself,
before the signing (with `pacRet`), or the signing's steps, each from the entry, then a prefix
from the signed entry (`Pac.signState`) past the signing. -/
theorem sign_split [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W] {i : Nat}
    {cfg : FrameConfig} (hc : CodeAt W i (signProg cfg.pacRet)) {ra : Int64} {t : MachineData}
    (h30 : t.regs.X30.toBitVec = ra.toBitVec) {S : MachineState → Prop}
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : Reach machine Rs W.toExecutable S ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    (0 < (signProg cfg.pacRet).length ∧ tr = [] ∧ u = ⟨t, W.toExecutable.addrOf i⟩) ∨
      ∃ trS trV, tr = trS ++ trV ∧ trS.length = (signProg cfg.pacRet).length ∧
        (∀ p ∈ trS, p.1 = ⟨t, W.toExecutable.addrOf i⟩) ∧
        Reach machine Rs W.toExecutable S
          ⟨Pac.signState cfg ra t, W.toExecutable.addrOf (i + (signProg cfg.pacRet).length)⟩
          trV u := by
  cases hp : cfg.pacRet with
  | none =>
    refine .inr ⟨[], tr, rfl, by simp [signProg], by simp, ?_⟩
    rw [signState_none hp h30]
    simpa [signProg] using hr
  | some x =>
    have hsl : (signProg cfg.pacRet).length = 1 := by simp [hp, signProg]
    rw [hp] at hsl hc
    by_cases hS : S ⟨t, W.toExecutable.addrOf i⟩
    · obtain ⟨rfl, rfl⟩ := hr.of_stop hS
      exact .inl ⟨by omega, rfl, rfl⟩
    · let ch : Nat → MachineState := fun n =>
        if n = 0 then ⟨t, W.toExecutable.addrOf i⟩
        else ⟨Pac.signState cfg ra t, W.toExecutable.addrOf (i + 1)⟩
      have hch : ∀ n < 1, ¬S (ch n) ∧
          @step1 _ Rs W.toExecutable (ch n) (· = ch (n + 1)) := by
        intro n hn
        obtain rfl : n = 0 := by omega
        refine ⟨hS, ?_⟩
        have := sign_step1 Rs (cfg := cfg) (by rw [hp]; exact hc) (by simp [hp]) h30
        simpa [ch] using this
      have hr' : Reach machine Rs W.toExecutable S (ch 0) tr u := hr
      rcases hr'.chain hch with ⟨hlt, rfl, -⟩ | ⟨trS, trV, rfl, hlen, -, hsrc, hV⟩
      · obtain rfl : tr = [] := List.length_eq_zero_iff.mp (by omega)
        exact .inl ⟨by omega, rfl, rfl⟩
      · refine .inr ⟨trS, trV, rfl, by rw [hlen, hsl], fun p hp => ?_, by simpa [hsl, ch] using hV⟩
        obtain ⟨n, hn, he⟩ := hsrc p hp
        obtain rfl : n = 0 := by omega
        simpa [ch] using he

/-- **A prologue state** (the signing's or the prologue's), the end of a raw prefix from the entry
to the prologue's end that is not there: the entry before the signing, or a prologue state of
the signed entry (`pro_stateAt`, with the link-register value), in `ProStateAt`. -/
theorem head_stateAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hsc : CodeAt W i (sign c).prog)
    (hW : CodeAt W (i + (sign c).prog.length) (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + headLen c))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hne : ¬u.pc = W.toExecutable.addrOf (i + headLen c)) :
    ProStateAt c W i e R ra t u := by
  rcases sign_split Rs hsc hcall.2.1 hr with ⟨hpos, -, rfl⟩ | ⟨trS, trV, -, -, -, hV⟩
  · exact .inl ⟨hpos, rfl, rfl⟩
  · have hi : i + headLen c = i + (sign c).prog.length + (enter c).prog.length := by
      simp [headLen, Nat.add_assoc]
    rw [hi] at hV hne
    obtain ⟨n, hn, hpc, hat⟩ := pro_stateAt c Rs hW (t := Pac.signState c.cfg ra t)
      (by rw [Pac.signState_sp]; exact hroom)
      (by rw [Pac.stackNeed_signState]; exact Pac.call_signState hcall) hV hne
    refine .inr ⟨n, hn, hpc, ?_⟩
    cases hp : c.cfg.pacRet with
    | none =>
      rw [signState_none hp hcall.2.1] at hat
      simpa only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hat
    | some x =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact hat

/-- **The activation's trace decomposition with its frame states**: for a function linked as
`fl` at `before`, entered in `t` with `FunctionContractP`'s premises, `FnSegments` gives
`FnStates`: each prologue state in `ProStateAt` (the entry before the signing, or `ProAt` at its
index), and each epilogue state in `EpiStateAt` (`EpiAt` at its index, the state after
`autiasp`, or the return). -/
theorem FnSegments.states [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver}
    {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64} {Q : MachineData → MachineData → Prop}
    {t : MachineData} {I : MachineState → Prop} {Jb : MachineData → MachineState → Prop}
    {name : String} (hlink : LinkedAs (fnProg c name parts) fl)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) (hready : PacReady c.cfg t ra)
    (h : FnSegments c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb) :
    FnStates c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  -- The unit, `W`, with the signing and the prologue.
  let W := before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
    (bfl ++ (epilogue c).prog))) ++ after)
  have hhead : CodeAt W before.length ((sign c).prog ++ (enter c (probeLabel name)).prog) := by
    have := CodeAt.mid before ((sign c).prog ++ (enter c (probeLabel name)).prog)
      ((bfl ++ (epilogue c).prog) ++ after)
    simpa [W] using this
  have pro := fun {tr u} => head_stateAt c Rs hhead.left hhead.right hroom hcall (tr := tr) (u := u)
  -- An epilogue state, from the exit state `m'` at exit `j`.
  have epi : ∀ j ∈ exits c parts, ∀ m' : MachineState,
      FrameInv c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t m'.data →
      KeysKept c.cfg t m'.data →
      m'.pc = W.toExecutable.addrOf (before.length + headLen c + j) →
      ∀ tr u, Reach machine Rs W.toExecutable
        (Returned ra t.regs.SP.toBitVec) m' tr u →
      EpiStateAt c W before.length j ra t m'.data u := by
    intro j hj m' hs hkk hpc tr u hr
    obtain ⟨A, C, hWe, hA⟩ := exit_split (before := before) (after := after)
      (lbl := probeLabel name) hb hj
    have hWl : CodeAt W A.length ((leave c).prog ++ retProg c.cfg.pacRet) := by
      show CodeAt (before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)) _ _
      rw [hWe, ← List.append_assoc (leave c).prog]
      exact CodeAt.mid A _ C
    rw [hA] at hWl
    obtain ⟨d, pc⟩ := m'
    simp only at hpc hs hkk ⊢
    subst hpc
    rcases epi_states c Rs hWl.left hWl.right hs hkk hready hr with
      ⟨hle, hupc, -, hat⟩ | ⟨v, hv, -, hdata, ⟨hadj, hupc⟩ | hret⟩
    · exact .inl ⟨tr.length, hle, hupc, hat⟩
    · refine .inr (.inl ⟨hadj, hupc, v, hv, ?_⟩)
      rw [hdata]
      simp [Pac.retState, hadj]
    · exact .inr (.inr ⟨hret, v, hv, hdata⟩)
  unfold FnSegments FnSegmentsBy at h
  unfold FnStates FnSegmentsBy
  intro _ _ _ _ _ _ _ tr u hr
  rcases h tr u hr with ⟨hr1, hall, hu, hne⟩ |
    ⟨tr₁, m, tr₂, htr, hr1, hlen, hall1, hend, hfi, hsa, hkk, hrest⟩
  · refine .inl ⟨hr1, fun p hp => ⟨hall p hp, ?_⟩, ⟨hu, pro hr1 hne⟩, hne⟩
    obtain ⟨tr', hr', hne'⟩ := hr1.mem_src p hp
    exact pro hr' hne'
  · refine .inr ⟨tr₁, m, tr₂, htr, hr1, hlen, fun p hp => ⟨hall1 p hp, ?_⟩, hend, hfi, hsa, hkk,
      ?_⟩
    · obtain ⟨tr', hr', hne'⟩ := hr1.mem_src p hp
      exact pro hr' hne'
    rcases hrest with hbody | ⟨tr₂', m', tr₃, h2, hr2, hb2, hbm, hfi', hq, hkk', j, hj, hpc, hsp,
      hr3, hall3, hu3⟩
    · exact .inl hbody
    · refine .inr ⟨tr₂', m', tr₃, h2, hr2, hb2, hbm, hfi', hq, hkk', j, hj, hpc, hsp, hr3,
        fun p hp => ⟨hall3 p hp, ?_⟩, ⟨hu3, epi j hj m' hfi' hkk' hpc tr₃ u hr3⟩⟩
      obtain ⟨tr', hr', -⟩ := hr3.mem_src p hp
      exact epi j hj m' hfi' hkk' hpc tr' p.1 hr'

end AArch64Asm.Frame
