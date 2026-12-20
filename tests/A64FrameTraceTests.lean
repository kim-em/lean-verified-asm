/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.FunctionP
import AArch64Asm.Frame.Proof.CallExample

/-!
# The trace-level frame contracts on AArch64 (milestone 20, step 20.14b)

`CallExample`'s function (a frame with a record and a frame pointer, whose body is one `bl` to a
leaf helper) at trace level, with every premise discharged, so that the contracts fit together
and a premise no function can meet does not build:

* **`ex_correctP`**: `functionP_correct`, with `ReturnsOnce` from `ReturnsOnce.of_frame` and the
  body premise from `callRuleP_correct`, whose callee premise is the helper's total contract
  through `CalleeContract.toP`, whose continuation is the final epilogue's entry (a stop of the
  body at once), and whose conclusion gives `BodyInvP` at every state of the body
  (`bodyInvP_of_callSeg`, `bodyInvP_of_calleeSeg`, and `BodyInv.toP` of `CallExample`'s
  `bodyInv_site` and `bodyInv_exit`);
* **`ex_total`**: the total case, `Guarantee.total`: a run of the function that passes no `false`
  label before its first return reaches it, with no rely;
* **`ex_segments`**: the trace decomposition, `FnSegments`, of the same function.

The return address `ra` is outside the unit's code (`hra`): `ReturnsOnce.of_frame` needs it off
the prologue and off the epilogue past its first instruction, and the callee's boundary needs
it off the helper.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm AArch64Asm.Link AArch64Asm.Frame AArch64Asm.Frame.CallExample

namespace A64FrameTraceTests

variable {off : Int64}

/-- The function at trace level: `functionP_correct` and `functionP_correct`'s trace
decomposition, from `AAPCS64.Call`, to the first return to `ra` with `sp` back at `E`. -/
theorem ex_contractP (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    let hU := exUnit_eq off
    let X := Executable.withResolver (exUnit off).toExecutable M.resolver
    let E := t.regs.SP.toBitVec
    Guarantee machine X (Returned ra E)
        (@FnSegInv exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0 e R R
          ra (fun _ _ => True) t
          (BodyInvP exCfg.cfg ra t X
            (@bodyCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
            (OwnState
              (@fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
              (@cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0))
            (· = addr (off := off) 5)
            (fun brPc pc => ∃ b ∈ dispatchBrs exCfg exParts,
              brPc = (exUnit off).toExecutable.addrOf (0 + (enter exCfg).prog.length + b.1) ∧
                ∃ l ∈ b.2, (exUnit off).toExecutable.labels.label? l = some pc))
          (fun _ _ => True))
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed exCfg.cfg e t) R ra t st.data ∧ True)
        ⟨t, addr (off := off) 0⟩ ∧
      @FnSegments exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0 X e R R
        ra (fun _ _ => True) t := by
  intro hU X E
  -- The site's target is the helper.
  have hoff : addr (off := off) 2 + off = addr (off := off) 5 := by
    obtain ⟨S, hS, he⟩ := hsite.target
    rw [hT] at hS
    cases hS
    rw [he]
    exact Int64.ofInt_toInt _
  have h3 : addr (off := off) 3 = addr (off := off) 2 + 4 := addrOf_instr_succ h4.1 get2
  have hexits : exits exCfg exParts = [1] := rfl
  have hfn := @functionP_correct exCfg exParts [] (exFl off) helper (castLayout hU l) M.resolver
    e R R ra (fun _ _ => True) {} t "ex_fn" (· = addr (off := off) 5) (fun _ _ => True)
  simp only [toExecutable_cast hU l] at hfn
  -- `ReturnsOnce`, from the addresses: `ra` is none of the function's.
  have hro := @ReturnsOnce.of_frame exCfg exParts [] (exFl off) helper (castLayout hU l)
    M.resolver e R ra t (exParts_linked off) (by decide)
    (fun n hn => by
      rw [toExecutable_cast hU l, List.length_nil, Nat.zero_add]
      exact hra n (by have : (enter exCfg).prog.length = 2 := rfl; omega))
    (fun j hj n hn hn' => by
      rw [toExecutable_cast hU l]
      rw [hexits, List.mem_singleton] at hj
      subst hj
      have : (leave exCfg).prog.length = 1 := rfl
      have : n = 1 := by omega
      subst this
      exact hra 4 (by omega))
  simp only [toExecutable_cast hU l] at hro
  refine hfn exParts_function (exParts_linked off) ?_ rfl (fun _ _ _ _ _ => trivial) ?_ hro ?_
    hcall
  · -- The helper is not inside the function.
    rintro pc rfl j hj0 hj
    have : (exFl off).length = 5 := rfl
    rw [List.length_nil, Nat.zero_add]
    exact addr_ne h4 (Nat.le_refl 5) (by omega) (by omega)
  · have : (geometry exCfg.cfg).N + exCfg.cfg.realignMax = 16 := rfl
    omega
  -- The body premise, by the call rule at trace level.
  intro s hinv _
  have hsB := hinv.2.2.1
  have hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0 := by
    rw [← hsB]; exact hinv.sp_aligned
  let B := (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec
  let inFn : Int64 → Prop :=
    @fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout ([] : Code).length
  let inCie : Int64 → Prop :=
    @cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout ([] : Code).length
  have hin : ∀ pc, inFn pc → ∃ k, k ≤ 4 ∧ pc = addr (off := off) k := by
    rintro pc ⟨j, hj, hpc⟩
    rw [toExecutable_cast hU l] at hpc
    have hlen : (fnFrag exCfg exParts).prog.length = 5 := by rw [fnFrag_prog]; rfl
    rw [hlen, List.mem_range] at hj
    rw [hpc, List.length_nil, Nat.zero_add]
    exact ⟨j, by omega, rfl⟩
  have hout : ∀ d' ret u, ¬OwnState inFn inCie d' ret ⟨u, addr (off := off) 5⟩ := by
    intro _ _ _ hown
    obtain ⟨k, hk, h⟩ := hin _ hown.1
    exact addr_ne h4 (by omega) (by omega) (by omega) h
  let own : MachineState → Prop := OwnState inFn inCie s (addr (off := off) 2 + 4)
  -- The body's stop: the final epilogue's entry at `B`, or the activation's return.
  let Stop : MachineState → Prop := fun st =>
    ((∃ j ∈ exits exCfg exParts, st.pc = (exUnit off).toExecutable.addrOf (0 + 2 + j)) ∧
      st.data.regs.SP.toBitVec = B) ∨ Returned ra E st
  have hStop3 : ∀ st : MachineState, st.pc = addr (off := off) 3 →
      st.data.regs.SP.toBitVec = B → Stop st :=
    fun st hpc hsp => .inl ⟨⟨1, by rw [hexits]; simp, hpc⟩, hsp⟩
  have hnStop : ∀ st : MachineState, st.pc ≠ addr (off := off) 3 → st.pc ≠ ra → ¬Stop st := by
    rintro st h3' hra' (⟨⟨j, hj, hpc⟩, -⟩ | ⟨hpc, -⟩)
    · rw [hexits, List.mem_singleton] at hj
      subst hj
      exact h3' hpc
    · exact hra' hpc
  have hrule := callRuleP_correct exCfg.cfg rfl .nonPic false "ex_helper" ".Lex_skip" off
    (enter exCfg).prog ((epilogue exCfg).prog ++ helper) M null (addr (off := off) 5) 0 T e []
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    R R ra t Stop own (fun _ => True) (· = s) (fun _ _ => True)
    (fun _ m u => u = m) (fun _ m u => u = m)
    rfl (Nat.zero_le _) ?_ (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) h4 hnull hval ?_ ?_
    ?_ ?_ ?_ ?_ ?_ s rfl
  rotate_left
  · -- The call site's state is in the frame, with no arguments.
    rintro _ rfl
    have hS : (Args [] ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Owned ((geometry exCfg.cfg).out - ([] : List UInt8).length)
          ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 ([] : List UInt8).length) ⋆
        Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec)) =
        Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec) := by
      rw [args_nil, show (geometry exCfg.cfg).out - ([] : List UInt8).length = 0 from rfl,
        Owned.zero, emp_sep, emp_sep]
    rw [hS]
    exact hinv
  · intro _
    rw [← addr6]
    exact h4.2 6 _ get6
  · intro _
    show addr 5 ≠ addr 2 + 4
    rw [← h3]
    exact addr_ne h4 (by omega) (by omega) (by omega)
  · -- The routing (the `bl`'s state) is not at the body's stop.
    rintro s' - u hu
    have hu' : u = ⟨s', addr (off := off) 2⟩ := hu
    subst hu'
    exact hnStop _ (addr_ne h4 (by omega) (by omega) (by omega)) (hra 2 (by omega)).symm
  · intro _
    refine ⟨hsite, ?_⟩
    show AlignedVeneerAvoiding _ (addr 2 + off) (addr 5) _ _
    rw [hoff]
    exact AlignedVeneerAvoiding.refl _ _ _ _
  · intro h
    simp [CodeModel.callAccess] at h
  · -- The callee: the helper's total contract, lifted.
    intro _
    refine CalleeContract.toP (Keep := fun d => UnwindCells exCfg.cfg ra t d ∧ True) ?_
    rintro s' hs' t' ⟨hpc, -, h30, hk⟩ - hargs
    rw [hs'] at hk
    have hsp' : t'.regs.SP = s.regs.SP := hk.sp
    have hcells : UnwindCells exCfg.cfg ra t t' :=
      unwindCells_of_dmem hinv.unwindCells hk.dmem
    have ha' : SpAligned t' := by
      show t'.regs.SP.toBitVec.toNat % 16 = 0
      rw [hsp', hsB]; exact hB
    have hret : Int64.ofBitVec t'.regs.X30.toBitVec = addr (off := off) 2 + 4 := by
      have : t'.regs.X30 = (addr (off := off) 2 + 4).toUInt64 := h30
      rw [this]
      rfl
    have hspB : t'.regs.SP.toBitVec = (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec := by
      rw [hsp', hsB]
    refine Always.mono (fun _ h => h) (fun _ _ _ h => h) ?_
      (helper_run M.resolver ⟨⟨hcells, trivial⟩, ?_⟩ ⟨⟨hcells, trivial⟩, ?_⟩ ?_ ha')
    · rintro _ - rfl
      refine ⟨⟨hret, hspB⟩, ha',
        ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, trivial⟩
      have hm := hargs.2.2
      rw [show (Eq (([] : List UInt8).At t'.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
        args_nil _] at hm
      rw [List.length_nil, Owned.zero]
      exact hm
    · intro _ hown
      exact absurd hown (hout _ _ _)
    · intro _ _
      exact ⟨hret, hspB⟩
    · rintro (⟨h, -⟩ | h)
      · exact addr_ne h4 (by omega) (by omega) (by omega : 5 ≠ 3) (h.trans h3.symm)
      · exact hnStop _ (addr_ne h4 (by omega) (by omega) (by omega : 5 ≠ 3))
          (hra 5 (by omega)).symm h
  · -- The continuation: the call's return is the final epilogue's entry, a stop.
    rintro _ - m ⟨-, -, hb⟩
    obtain ⟨⟨hpc, hsp⟩, -, -, -⟩ := hb fun h => absurd h.1 (by decide)
    exact Guarantee.at_stop (hStop3 m (hpc.trans h3.symm) hsp) rfl rfl
  -- The call rule's guarantee is the body's: `BodyInvP` at every state.
  have hIn : ∀ u : MachineState,
      @bodyCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout
        ([] : Code).length u.pc → own u :=
    fun _ h => @ownState_of_bodyCode exCfg exParts _ (castLayout hU l).toLayout _ _ _ _ h
  have hnsk : ¬(false = true ∧ addr (off := off) 5 = 0) := fun h => absurd h.1 (by decide)
  refine hrule.1.weaken ?_ ?_
  · intro u h
    rcases h with h | ⟨-, h⟩ | ⟨m, ⟨-, -, hb⟩, hum⟩
    · refine ⟨h.1.1, bodyInvP_of_callSeg (h := h) hIn (fun _ h => Or.inl h) fun u hu => ?_,
        trivial⟩
      have hu' : u = ⟨s, addr (off := off) 2⟩ := hu
      subst hu'
      exact (bodyInv_site h4 hoff hB hout hinv.unwindCells hinv.2.2.2.1).toP
    · exact ⟨h.1.1, bodyInvP_of_calleeSeg (h := h) hIn (fun _ h => Or.inl h), trivial⟩
    · rw [hum]
      obtain ⟨⟨hpc, -⟩, hsa, hinv', -⟩ := hb hnsk
      obtain ⟨md, pc⟩ := m
      have hpc3 : pc = addr (off := off) 3 := hpc.trans h3.symm
      subst hpc3
      exact ⟨hsa, (bodyInv_exit hinv'.unwindCells hinv'.2.2.2.1).toP, trivial⟩
  · intro u _ h
    obtain ⟨m, ⟨-, -, hb⟩, hum⟩ := h
    rw [hum]
    obtain ⟨⟨hpc, hsp⟩, -, hinv', -⟩ := hb hnsk
    exact ⟨⟨⟨1, by rw [hexits]; simp, hpc.trans h3.symm⟩, hsp⟩, hinv'.toFrameInv, trivial⟩

/-- **The total case**: under `ex_contractP`'s premises, every run of the function that passes no
`false` label before its first return reaches it (`Guarantee.total`), with no rely. -/
theorem ex_total (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k)
    (r : Run machine (Executable.withResolver (exUnit off).toExecutable M.resolver)
      (Returned ra t.regs.SP.toBitVec) ⟨t, addr (off := off) 0⟩)
    (hr : ∀ n, (∀ m ≤ n, ¬Returned ra t.regs.SP.toBitVec (r.st m)) → false ∉ r.lab n) :
    ∃ n, Returned ra t.regs.SP.toBitVec (r.st n) :=
  (ex_contractP off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra).1.total r hr

/-- **Every state is aligned and the return is `AAPCS64.Ret`**, from the guarantee. -/
theorem ex_safe (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    Guarantee machine (Executable.withResolver (exUnit off).toExecutable M.resolver)
      (Returned ra t.regs.SP.toBitVec) (fun st => SpAligned st.data)
      (fun st => AAPCS64.Ret (stackNeed exCfg.cfg e t) R ra t st.data) ⟨t, addr (off := off) 0⟩ :=
  (ex_contractP off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra).1.weaken
    (fun _ h => h.1) fun _ _ h => h.2.2.1

/-! ## The glue on its own -/

/-- `Guarantee.narrowStop` keeps the stop's other half out of the invariant. -/
example {M : Machine} [ResolverMachine M] [EffectMachine M]
    {e : Kraken.Executable M.A.Instr M.A.Const} {S S' I Q : Kraken.MachineState M.Data → Prop}
    {x : Kraken.MachineState M.Data} (h : Guarantee M e (fun st => S st ∨ S' st) I Q x)
    (hQ : ∀ st, I st → Q st → S st) :
    Guarantee M e S (fun st => I st ∧ ¬(S' st ∧ ¬S st)) Q x :=
  h.narrowStop hQ

/-- `Run.failsOn` counts only transitions before the first stop: a run stopped at once passes no
failure, whatever its labels after. -/
example {M : Machine} [ResolverMachine M] [EffectMachine M]
    {e : Kraken.Executable M.A.Instr M.A.Const} {stop : Kraken.MachineState M.Data → Prop}
    {x : Kraken.MachineState M.Data} (r : Run M e stop x) (h0 : stop x) (n : Nat) :
    r.failsOn (fun _ => True) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Run.failsOn, ih]
    rw [ite_eq_right fun h => h.2 0 (Nat.zero_le _) (by rw [r.zero]; exact h0)]

end A64FrameTraceTests
