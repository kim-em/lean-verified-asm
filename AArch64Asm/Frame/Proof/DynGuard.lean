/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.EnterTouches
public import AArch64Asm.Frame.Proof.DynBodyCall

/-!
# The caller's guard at every call of a body

Milestone 21, step 21.6: the 1 KiB caller's guard (`CallerGuard`) at every call state a
dynamic body reaches, for every body whose run has the guard's invariant (`GuardInv`,
`AArch64Asm.Frame.Proof.GuardStep`) at every state.

* `guard_body`: along every raw prefix of a run with a guarantee whose invariant implies
  `GuardInv`, from an own state within the guard, every own call state is within the guard of
  the lowest touch. The trace invariant (`guard_trace`) is the guard, or a probe pending (after
  a descent's `sub`, the probe touches the new `sp`), at the own states, and the callee's
  guarantee across each call (`InCallee`).
* `body_callerGuard`: for every checked body (`Frame.function`'s parts, in any order: dynamic
  allocations, releases, calls, a release followed by a call) whose own positions are its
  body-row code (`BodyRows`, a static fact decided per body), from the body's start. The
  guarantee is the part lemmas' (`AArch64Asm.Frame.Proof.DynBody`) with `BodyFrame.PDG`'s
  invariant (`BodyInvPD` and `GuardInv`), and `body_callP` at each call.
* `fn_callerGuard`: from the function's entry, the prologue's touches first
  (`callerGuard_static`).

A release raises `sp` (its `mov sp, x16` moves `sp` up to the mark, `RelJ`), so a call after a
release is within the guard by `CallerGuard.up`; a descent lowers `sp` only onto a probe.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes

@[expose] public section

namespace AArch64Asm.Frame

/-- The guard's trace invariant at an own state: within the guard, or at a probe. -/
def GuardOwn (X : Executable) (InBody : Int64 → Prop) (F : BitVec 64) (lo : Nat)
    (log : List Nat) (st : MachineState) : Prop :=
  OwnAt InBody F st ∧ (CallerGuard (lowest lo log) (spN st.data) ∨ ProbeAt X st)

/-- **The caller's guard at every call of a body** (milestone 21, step 21.6): along every raw
prefix of a run with a guarantee whose invariant has the guard's shapes (`GuardInv`: each own
step keeps `sp`, raises it, or lowers it onto a probe; each own call enters a callee that
returns at the call site's `sp`), from an own state `x` with the guard of the lowest touch from
`lo`, every own call state has `sp` less than 1 KiB below the lowest address touched. -/
theorem guard_body {X : Executable} {stop inv post : MachineState → Prop} {x : MachineState}
    {InBody : Int64 → Prop} {F : BitVec 64} (hG : Guarantee machine X stop inv post x)
    (hinv : ∀ st, inv st → GuardInv X InBody F stop st) (hx : OwnAt InBody F x) {lo : Nat}
    (hlo : CallerGuard lo (spN x.data)) {log : List Nat} {st : MachineState}
    (hr : ReachT machine X stop x log st) (hown : OwnAt InBody F st) (hc : CallAt X st) :
    CallerGuard (lowest lo log) (spN st.data) := by
  have h := guard_trace hG (lo := lo) (GuardOwn X InBody F lo)
    (fun ret C u => OwnAt InBody F u → Returned ret C u) ⟨hx, .inl hlo⟩
    (fun tr log st ns st' _ hinvs hO hns hp => by
      obtain ⟨hO, hg⟩ := hO
      obtain ⟨hcall, hstep⟩ := hinv st hinvs hO
      by_cases hcs : CallAt X st
      · -- a call: the callee's run, from the guard at the call site
        have hgd : CallerGuard (lowest lo log) (spN st.data) :=
          hg.resolve_right fun h => h.1 hcs
        obtain ⟨-, hs⟩ := hcall hcs
        obtain ⟨hne, K, Q, hK, hout, hback⟩ := VerifiedAsm.step_next (M := machine) hs
          hp.resolvesTo
        refine .inr ⟨_, _, K, Q, st', [], hK, .refl, fun h => hne h.1, ?_, hout, ?_⟩
        · rw [lowest_append]; exact hgd.touch _
        · intro log' u hret hKu hQu hgu
          refine ⟨hback u hret hKu hQu, .inl ?_⟩
          unfold spN; rw [hret.2]; exact hgu
      · -- an own step: `sp` no lower, or onto a probe
        obtain ⟨hO', hsp⟩ := hstep hcs hns ns st' hp
        refine .inl ⟨hO', ?_⟩
        rcases hsp with hle | hpr
        · refine .inl ?_
          rcases hg with hgd | hpr
          · rw [lowest_append]; exact (hgd.touch _).up hle
          · rw [lowest_append, hpr.2 ns st' hp]
            unfold CallerGuard
            have := lowest_le_of_mem (lo := lowest lo log)
              (List.mem_singleton_self (spN st.data))
            omega
        · exact .inr hpr) hr
  rcases h with ⟨-, hg⟩ | hcal
  · exact hg.resolve_right fun h => h.1 hc
  · obtain ⟨ret, C, hout, hnr⟩ := hcal.out
    exact absurd (hout hown) hnr

/-- **The caller's guard at every call of a dynamic function's body** (milestone 21, step
21.6): `guard_body` from the body's start, own by `BodyRows`. Every own call state the body's
run reaches has `sp` less than 1 KiB below the lowest address touched since the body's start
(from any `lo` within the guard there). The guarantee is the one the part lemmas of
`AArch64Asm.Frame.Proof.DynBody` build with `BodyFrame.PDG` (its invariant `GuardInv` at every
state, each part's from its code's step shapes, each call's from `CallStep.of_bl`), for any
body: its dynamic allocations, releases and calls in any order. -/
theorem body_callerGuard {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hrows : BodyRows c name parts) (hlink : LinkedAs (fnProg c name parts) fl)
    {Rs : SymbolResolver} {F : BitVec 64} {stop inv post : MachineState → Prop}
    {s : MachineData}
    (hG : Guarantee machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hinv : ∀ u, inv u → GuardInv (Executable.withResolver (before ++ (fl ++ after)).toExecutable
      Rs) (bodyCode c parts (before ++ (fl ++ after)) before.length) F stop u)
    (hx29 : s.regs.X29.toBitVec = F) {lo : Nat} (hlo : CallerGuard lo (spN s))
    {log : List Nat} {st : MachineState}
    (hr : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩ log st)
    (hown : OwnAt (bodyCode c parts (before ++ (fl ++ after)) before.length) F st)
    (hc : CallAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) st) :
    CallerGuard (lowest lo log) (spN st.data) :=
  guard_body hG hinv ⟨hrows.bodyCode hlink ⟨0, self_mem_ownPosFrom c 0 parts, rfl⟩, hx29⟩ hlo hr
    hown hc

/-- **The caller's guard at every call of a dynamic function, from its entry**: the prologue's
touches bound `sp` at the body's start (`callerGuard_static`, in a frame with a record), then
`body_callerGuard`. Over the prologue's touches and the body's, at every own call state the
body's run reaches, `sp` is less than 1 KiB below the lowest address touched since the entry's
`sp`. -/
theorem fn_callerGuard {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hrows : BodyRows c name parts) (hlink : LinkedAs (fnProg c name parts) fl)
    (hrec : c.cfg.record = true) {Rs : SymbolResolver} {t : MachineData}
    (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {F : BitVec 64} {stop inv post : MachineState → Prop} {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hG : Guarantee machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hinv : ∀ u, inv u → GuardInv (Executable.withResolver (before ++ (fl ++ after)).toExecutable
      Rs) (bodyCode c parts (before ++ (fl ++ after)) before.length) F stop u)
    (hx29 : s.regs.X29.toBitVec = F) {log : List Nat} {st : MachineState}
    (hr : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩ log st)
    (hown : OwnAt (bodyCode c parts (before ++ (fl ++ after)) before.length) F st)
    (hc : CallAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) st) :
    CallerGuard (lowest (spN t) (logP ++ log)) (spN st.data) := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hW : CodeAt (before ++ (fl ++ after)) before.length (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid before (enter c (probeLabel name)).prog ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  rw [← hlen] at hpro
  have hlo := callerGuard_static c Rs hW hal hroom hpro (by rw [hlen]) hrec []
  rw [lowest_append]
  exact body_callerGuard hrows hlink hG hinv hx29 hlo hr hown hc

end AArch64Asm.Frame
