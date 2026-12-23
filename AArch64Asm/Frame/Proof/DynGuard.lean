/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.EnterTouches
public import AArch64Asm.Frame.Proof.DynBodyCall
public import AArch64Asm.Frame.Proof.GuardCode
public import AArch64Asm.Frame.Proof.Protector

/-!
# The caller's guard at every call of a body

Milestone 21, step 21.6 (plan F5): at every call of every function `Frame.function` emits, `sp`
is less than 1 KiB below an address this activation itself touched (in its prologue, or at one
of its own states, never a callee's). The code shape the proofs read the steps from
(`GuardCode`, `AArch64Asm.Frame.Proof.GuardCode`) and the own positions' body rows
(`BodyRows`) are checked at emission for every function (`function_guard`); no step of a body
is proved for the guard. The activation's states are told apart from its callees' by the
contracts' own identity: `x29 = F` in a dynamic frame (`StaysOutD`), `sp = B` in a static one
(`StaysOut`), and the runs carry the activation's own touches only (`ReachO`).

* `guard_body`: along every raw prefix of a dynamic body's run, from an own state (`OwnSt`: an
  own position, `x29` the activation's frame pointer) within the guard, every state is own or a
  callee's (`CalleeRun`), and every own call state is within the guard of the lowest own touch.
  The trace invariant (`GuardOwn`, through `guard_trace`) is the guard, or a probe pending
  (after a descent's `sub`, the probe touches the new `sp`), with the releases' checks (`RelJ`),
  at the own states, and the callee's guarantee across each call (`InCallee`). At each own
  state the code gives the step (`own_row`): at an exit, the stop; a call (`bl`, `blr`),
  `BodyInvPD`'s callee, which returns to the next own position with `sp` and `x29` as at the
  call; a `br`, `BodyInvPD`'s targets, own labels (`TargetOk`); any other instruction,
  `path_frame` (`Nexts.op_frame`, for every operation): `x29` kept, at the next own position or
  an own label (`BrOk`), and `sp` kept, lowered onto a probe, or raised by a release's
  `mov sp, x16` after its check (`RelJ`: `cmp sp, x16; b.ls`, taken only when `sp ≤ x16`).
* `body_callerGuard`: from the body's start, linked in a unit. `fn_callerGuard`: from the
  function's entry, through the signing (which touches nothing: `head_reachT`) and the
  prologue, for every function `Frame.function` emits with a dynamic area: a touch of the
  prologue or of an own state at most 1 KiB above `sp`.
* `guard_body_s`: along every raw prefix of a static body's run (`FunctionContractP`'s
  `BodyInvP`), every state is own (`OwnStS`: an own position at `sp = B`) or a callee's, so
  every own call is at `B`, derived from the run. `fn_callerGuard_static`: from the entry, for
  every function `Frame.function` emits with a static frame, with a frame pointer or without, a
  touch of the prologue at most 1 KiB above `sp` at every own call (`own_callAt_record`: a body
  that calls has a record; `enter_end_sp`: the prologue ends at `B`).
* `fnSP_failGuard`: with a stack protector, in a static frame, at the canary check's failure call
  `bl __stack_chk_fail` (`function_correct_sp`'s overwritten outcome, `CanaryExit` at `B`), a
  touch of the prologue at most 1 KiB above `sp`. In a dynamic frame the failure call is at the
  body's current `sp`, below its live blocks, whose touches the exit state does not record.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open AArch64Asm.Emit (ins)
open AArch64Asm.Link
open AArch64Asm.Frame.FnPart (branchTarget? isReturn)

@[expose] public section

namespace AArch64Asm.Frame

/-- `x16`, as a number. -/
abbrev x16N (u : MachineData) : Nat := (u.regs.getXReg .X16).toBitVec.toNat

/-- **A state of the body's own code**: at an own position (`BodyPos`), with `x29` the
activation's frame pointer `F`. -/
def OwnSt (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (b : Nat)
    (F : BitVec 64) (st : MachineState) : Prop :=
  BodyPos c parts W b st.pc ∧ st.data.regs.X29.toBitVec = F

/-- **The releases' checks so far**: at each release's `mov sp, x16` (at an own index `j`,
`relLabel`), `sp` is at most `x16`; at its `b.ls`, `ls` holds exactly when it is. -/
def RelJ (c : CheckedFrameConfig) (name : String) (parts : List FnPart) (W : Code) [Layout W]
    (b : Nat) (st : MachineState) : Prop :=
  ∀ j l, OwnIdx c parts j → headLen c + 4 ≤ j →
    relLabel (fnProg c name parts) j = some l →
    (st.pc = W.toExecutable.addrOf (b + j) → spN st.data ≤ x16N st.data) ∧
    (st.pc = W.toExecutable.addrOf (b + (j - 3)) →
      (CondCode.LS.interp st.data.status = true ↔ spN st.data ≤ x16N st.data))

/-- **The `br` targets of a dynamic body** (`FunctionContractPD`'s `targets`): a `dispatch`
part's `br` goes to one of its declared labels. -/
def dynTargets (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (b : Nat)
    (brPc pc : Int64) : Prop :=
  ∃ bb ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (b + headLen c + bb.1) ∧
    ∃ l ∈ bb.2, W.toExecutable.labels.label? l = some pc

/-- **The guard's trace invariant at an own state**: own (`OwnSt`), the releases' checks
(`RelJ`), and within the guard of the lowest touch from `lo`, or at a probe. -/
def GuardOwn [PACFunction] (R : SymbolResolver) (X : Executable) (c : CheckedFrameConfig)
    (name : String) (parts : List FnPart) (W : Code) [Layout W] (b : Nat) (F : BitVec 64)
    (lo : Nat) (log : List Nat) (st : MachineState) : Prop :=
  OwnSt c parts W b F st ∧ RelJ c name parts W b st ∧
    (CallerGuard (lowest lo log) (spN st.data) ∨ ProbeAt R X st)

section Lemmas

variable {c : CheckedFrameConfig} {name : String} {parts : List FnPart} {W : Code}
  [WellFormedLayout W] {b : Nat}

/-- An own index's address is an own position's. -/
theorem bodyPos_of {i : Nat} (hi : OwnIdx c parts i) {pc : Int64}
    (hpc : pc = W.toExecutable.addrOf (b + i)) : BodyPos c parts W b pc :=
  ⟨i - headLen c, hi.2, by rw [hpc, Nat.add_assoc, Nat.add_sub_cancel' hi.1]⟩

/-- **The checks after a fall-through**: from an instruction other than a trap, the next
address is no release's `mov`, and a release's `b.ls` only after its `cmp` (`hcmp`). -/
theorem relJ_succ (hq : LinkedAt W b (fnProg c name parts)) {m : Nat} {ins : Instr}
    (hm : (fnProg c name parts)[m]? = some (.instr ins))
    (hnt : (fnProg c name parts)[m]? ≠ some trapInstr) {st : MachineState}
    (hpc : st.pc = W.toExecutable.addrOf (b + (m + 1)))
    (hcmp : (fnProg c name parts)[m]? = some cmpSpX16 →
      (CondCode.LS.interp st.data.status = true ↔ spN st.data ≤ x16N st.data)) :
    RelJ c name parts W b st := by
  intro j l _ _ hl
  have h4 := (relLabel_spec hl).2.2.2.2.2
  refine ⟨fun h => absurd (hpc.symm.trans h) (succ_ne_mov hq hm hnt hl), fun h => ?_⟩
  by_cases hmj : m + 4 = j
  · apply hcmp
    rw [show m = j - 4 by omega]
    exact h4
  · exact absurd (hpc.symm.trans h) (succ_ne_bls hq hm hmj hl)

/-- **The checks at a label**: no release's `b.ls`; a release's `mov` only for its own label
(`hrel`). -/
theorem relJ_label (hq : LinkedAt W b (fnProg c name parts)) {z : Nat} {l : Kraken.Label}
    (hz : (fnProg c name parts)[z]? = some (.label l)) {st : MachineState}
    (hpc : st.pc = W.toExecutable.addrOf (b + z))
    (hrel : ∀ j, OwnIdx c parts j → headLen c + 4 ≤ j →
      relLabel (fnProg c name parts) j = some l → spN st.data ≤ x16N st.data) :
    RelJ c name parts W b st := by
  intro j l' hj ho hl
  refine ⟨fun h => ?_, fun h => absurd (hpc.symm.trans h) (label_ne_bls hq hz hl)⟩
  by_cases he : l = l'
  · subst he
    exact hrel j hj ho hl
  · exact absurd (hpc.symm.trans h) (label_ne_mov hq hz hl he)

/-- **The checks at the body's start**: no release's `b.ls` or `mov` is there. -/
theorem relJ_start (hq : LinkedAt W b (fnProg c name parts)) {st : MachineState}
    (hpc : st.pc = W.toExecutable.addrOf (b + headLen c)) :
    RelJ c name parts W b st := fun _ _ _ ho hl =>
  ⟨fun h => absurd (hpc.symm.trans h) (start_ne_rel hq ho hl).1,
    fun h => absurd (hpc.symm.trans h) (start_ne_rel hq ho hl).2⟩

end Lemmas

/-- **The guard after a step that keeps `sp` or raises it**, from the guard or a probe (whose
step touches `sp`). -/
theorem guard_next [PACFunction] {R : SymbolResolver} {X : Executable} {lo : Nat}
    {log : List Nat} {st st' : MachineState} {ns : List Node}
    (hg : CallerGuard (lowest lo log) (spN st.data) ∨ ProbeAt R X st)
    (hp : Path (effA R X st) ns (.next st')) (hle : spN st.data ≤ spN st'.data) :
    CallerGuard (lowest lo (log ++ touched ns)) (spN st'.data) := by
  rw [lowest_append]
  rcases hg with hgd | hpr
  · exact (hgd.touch _).up hle
  · rw [hpr.2 ns st' hp]
    unfold CallerGuard
    have := lowest_le_of_mem (lo := lowest lo log) (List.mem_singleton_self (spN st.data))
    omega

theorem ne_of_isCall {q : Code} {m : Nat} {i : Instr} {d : Directive}
    (hk : q[m]? = some (.instr i)) (hc : isCall (.instr i) = true) (hd : isCall d = false) :
    q[m]? ≠ some d := fun h => by
  rw [hk, Option.some.injEq] at h
  rw [← h, hc] at hd
  cases hd

/-- **The caller's guard at every call of a body** (milestone 21, step 21.6): along every raw
prefix of a run of a body with the guard's code shape (`GuardCode`) and own positions of body
rows (`BodyRows`), linked in `W` from `b`, with a guarantee whose invariant has
`FunctionContractPD`'s `BodyInvPD` and whose stop holds at the body's exits, from an own state
`x` with the guard of the lowest touch from `lo` and the releases' checks (`RelJ`), every own
call state has `sp` less than 1 KiB below the lowest address touched. Every step is read from
the code (`Nexts.op_frame`, `path_frame`), a call from `BodyInvPD`'s callee and a `br` from its
targets: no step proof of the body's. -/
theorem guard_body [PACFunction] {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {W : Code} [WellFormedLayout W] {b : Nat} {R : SymbolResolver} (hd : c.cfg.dynamic = true)
    (hrows : BodyRows c name parts) (hcode : GuardCode c name parts)
    (hq : LinkedAt W b (fnProg c name parts)) {e : Nat} {ra : Int64} {t : MachineData}
    {VE : Int64 → Prop} {stop inv post : MachineState → Prop} {x : MachineState}
    (hG : Guarantee machine R W.toExecutable stop inv post x)
    (hinv : ∀ u, inv u → BodyInvPD c.cfg e ra t R W.toExecutable
      (bodyCode c parts W b) (fun _ _ st => bodyCode c parts W b st.pc) VE
      (dynTargets c parts W b) u)
    (hexit : ∀ u, u.data.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec →
      (∃ j ∈ exits c parts, u.pc = W.toExecutable.addrOf (b + headLen c + j)) →
      stop u)
    (hx : OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) x)
    (hxr : RelJ c name parts W b x) {lo : Nat} (hlo : CallerGuard lo (spN x.data))
    {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine R W.toExecutable stop
      (OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec)) x log olog st) :
    (OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) st ∨
        CalleeRun R W.toExecutable st) ∧
      (OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) st →
        CallAt W.toExecutable st →
        CallerGuard (lowest lo olog) (spN st.data)) := by
  have h := guard_trace hG (lo := lo) (OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec))
    (GuardOwn R W.toExecutable c name parts W b
      (dynFp c.cfg t.regs.SP.toBitVec) lo)
    (fun ret C u => OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) u → Returned ret C u)
    (fun _ _ h => h.1) (fun _ _ _ h ho => h ho)
    ⟨hx, hxr, .inl hlo⟩
    (fun tr log st ns st' _ hinvs hO hns hp => by
      obtain ⟨⟨⟨x0, hx0, hpc⟩, h29⟩, hrel, hg⟩ := hO
      have hbc := hrows.bodyCode hq ⟨x0, hx0, hpc⟩
      rcases own_row hcode hq _ (headLen c + x0) rfl
          ⟨Nat.le_add_right _ _, by simpa using hx0⟩ with
        ⟨x1, hx1, he⟩ | ⟨m, i, hmown, hk, hok, he⟩
      · exact absurd (hexit st h29 ⟨x1, hx1, by rw [hpc, Nat.add_assoc, he]⟩) hns
      have hpcm : st.pc = W.toExecutable.addrOf (b + m) := by rw [hpc, Nat.add_assoc, he]
      obtain ⟨u, pc⟩ := st
      simp only at hpcm h29 hbc
      subst hpcm
      obtain ⟨-, -, hcall, hbr⟩ := hinv _ hinvs hbc h29
      obtain ⟨i', hW, hii⟩ := hq.instr hk
      obtain ⟨hx29, hok⟩ := hok
      replace hx29 := hx29 hd
      have hx29' : XReg.X29 ∉ (Writes.ofInstr i).xregs := fun h => hx29 _ h rfl
      by_cases hic : isCall (.instr i) = true
      · -- a call: the callee's run, from the guard at the call site
        have hic' : isCall (.instr i') = true := by
          rcases hii with rfl | h
          · exact hic
          · exact h.2.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hic)] at hok
        have hca := callAt_of_instr hW hic' u
        have hgd : CallerGuard (lowest lo log) (spN u) := hg.resolve_right fun h => h.1 hca
        obtain ⟨-, hne, hgu⟩ := VerifiedAsm.step_next (M := machine) (hcall hca).2
          hp.resolvesTo
        obtain ⟨h30, h29'⟩ := path_call hW hic' hp
        refine .inr ⟨_, _, _, _, st', [], hgu, .refl, fun h => hne h.1, ?_, ?_, ?_⟩
        · rw [lowest_append]; exact hgd.touch _
        · intro u' hK hO
          exact hK.2.1 hO.2 (hrows.bodyCode hq hO.1)
        · intro log' u' hret hK hQ hgu'
          have hpc' : u'.pc = W.toExecutable.addrOf (b + (m + 1)) := by rw [hret.1, h30]; rfl
          obtain ⟨-, -, -, -, -, -, -, -, -, -, h29Q⟩ := hQ.2.2.1
          refine ⟨⟨bodyPos_of hok.2 hpc', ?_⟩, relJ_succ hq hk (ne_of_isCall hk hic rfl) hpc'
            fun h => absurd h (ne_of_isCall hk hic rfl), .inl ?_⟩
          · rw [h29Q, h29']; exact h29
          · show CallerGuard _ u'.data.regs.SP.toBitVec.toNat
            rw [hret.2]; exact hgu'
      have hii : i' = i := hii.resolve_right fun h => hic h.1
      rw [hii] at hW
      rw [ite_eq_right_of_eq_false _ _ (eq_false hic)] at hok
      by_cases hb : isBrDir (.instr i) = true
      · -- a `br`: to a `dispatch` part's declared target, an own label
        have hT := VerifiedAsm.step_next (M := machine) (hbr (brAt_of_instr hW hb u)).2
          hp.resolvesTo
        obtain ⟨bb, hbb, -, l, hl, hlab⟩ := hT
        obtain ⟨⟨z, -, hzown, hz⟩, hnr⟩ := hcode.2.1 bb hbb l hl
        have hpz : st'.pc = W.toExecutable.addrOf (b + z) := by
          rw [← Kraken.Labels.label!_of_label? hlab, label!_eq_addrOf (hq.label hz)]
        obtain ⟨⟨h29f, hspf⟩, -⟩ := path_frame hW hp
        have hsp := hspf (sp_of_isBr hb)
        refine .inl ⟨⟨bodyPos_of hzown hpz, by rw [h29f hx29']; exact h29⟩,
          relJ_label hq hz hpz fun j hj _ hrl => absurd hrl (hnr j ?_ hj),
          .inl (guard_next hg hp (by simp [spN, hsp]))⟩
        exact (List.getElem?_eq_some_iff.mp (relLabel_spec hrl).2.1).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hok
      obtain ⟨hret, hown1, hbt, hspc⟩ := hok
      by_cases htr : (fnProg c name parts)[m]? = some trapInstr
      · exact (path_trap (hq.eq htr (by simp [Seq.bl, trapInstr, Emit.ins])) hp).elim
      obtain ⟨⟨h29f, hspf⟩, hpc' | hj⟩ := path_frame hW hp
      · -- the fall-through
        have hpc'' : st'.pc = W.toExecutable.addrOf (b + (m + 1)) := hpc'
        refine .inl ⟨⟨bodyPos_of hown1 hpc'', by rw [h29f hx29']; exact h29⟩,
          relJ_succ hq hk htr hpc'' fun hcm => ?_, ?_⟩
        · rw [path_cmp (hq.eq hcm (by simp [Seq.bl, Emit.ins])) hp]
          simp only [spN, x16N, ls_subs, decide_eq_true_eq]
        rcases hspc with hs0 | ⟨-, hpr | ⟨ho4, hrl⟩⟩
        · exact .inl (guard_next hg hp (by simp [spN, hspf hs0]))
        · have hpW : W[b + m + 1]? = some probeInstr :=
            hq.eq hpr (by simp [Seq.bl, probeInstr, Emit.ins])
          have hst : st' = ⟨st'.data, W.toExecutable.addrOf (b + m + 1)⟩ := by
            rw [← hpc']
          rw [hst]
          exact .inr (probeAt_of hpW _)
        · obtain ⟨l, hrl⟩ := Option.isSome_iff_exists.mp hrl
          have hmovW := hq.eq (relLabel_spec hrl).2.1 (by simp [Seq.bl, Emit.ins, addImm])
          have hspm := (path_mov hmovW hp).2
          have hle := (hrel m l hmown ho4 hrl).1 rfl
          exact .inl (guard_next hg hp (by simp only [spN, hspm]; exact hle))
      · -- a jump: a direct branch to an own label
        have hs : (Writes.ofInstr i).sp = false := by
          cases h : (Writes.ofInstr i).sp
          · rfl
          · exact absurd hj (not_jmp_of_sp h)
        have hsp := hspf hs
        obtain ⟨tg, hbt', hst'⟩ := jmp_target (by simpa using hic) hret hj
        rw [hbt'] at hbt
        obtain ⟨l, rfl, ⟨z, -, hzown, hz⟩, hu⟩ := hbt.label
        have hpz : st'.pc = W.toExecutable.addrOf (b + z) := by
          rw [hst', evalBranchTarget_label, label!_eq_addrOf (hq.label hz)]
        refine .inl ⟨⟨bodyPos_of hzown hpz, by rw [h29f hx29']; exact h29⟩,
          relJ_label hq hz hpz fun j hj ho hrl => ?_, .inl (guard_next hg hp (by simp [spN, hsp]))⟩
        obtain ⟨hj4, hmov, hlab, htrap, hbls, -⟩ := relLabel_spec hrl
        have hjm := hu j (List.getElem?_eq_some_iff.mp hmov).1 hj hrl
        have hblsW := hq.eq (show (fnProg c name parts)[m]? = some (blsTo l) by
          rw [show m = j - 3 by omega]; exact hbls) (by simp [Seq.bl, Emit.ins])
        have hlabW := hq.label hlab
        obtain ⟨hd, ⟨-, hls⟩ | hpf⟩ := path_bls hlabW hblsW hp
        · rw [hd]
          exact ((hrel j l hj ho hrl).2 (by rw [show j - 3 = m by omega])).mp hls
        · have htW := hq.eq htrap (by simp [Seq.bl, trapInstr, Emit.ins])
          refine absurd ?_ (addrOf_ne_of_lt htW (size_pos_of_instr htW)
            (show b + (j - 2) < b + (j - 1) by omega))
          rw [← label!_eq_addrOf hlabW, label!_eq_addrOf (hq.label hz), ← hpz, hpf]
          congr 1
          omega) hr
  rcases h with ⟨ho, -, hg⟩ | hcal
  · exact ⟨.inl ho, fun _ hc => hg.resolve_right fun h => h.1 hc⟩
  · refine ⟨.inr hcal.calleeRun, fun hown _ => ?_⟩
    obtain ⟨ret, C, hout, hnr⟩ := hcal.out
    exact absurd (hout hown) hnr

/-- **The caller's guard at every call of a dynamic function's body** (milestone 21, step
21.6): `guard_body` from the body's start, for a body with the guard's code shape (`GuardCode`)
and own positions of body rows (`BodyRows`). The guarantee is any whose invariant has
`FunctionContractPD`'s `BodyInvPD` and whose stop holds at the body's exits (`atExitD`):
`FunctionContractPD`'s body premise is one. Every state the body's run reaches is the
activation's own (`OwnSt`) or a callee's before its return, and at every own call state `sp` is
less than 1 KiB below the lowest of the activation's own touches since the body's start
(`ReachO`, from any `lo` within the guard there). -/
theorem body_callerGuard [PACFunction] {c : CheckedFrameConfig} {name : String}
    {parts : List FnPart} {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hd : c.cfg.dynamic = true) (hrows : BodyRows c name parts) (hcode : GuardCode c name parts)
    (hlink : LinkedAs (fnProg c name parts) fl) {Rs : SymbolResolver} {e : Nat} {ra : Int64}
    {t : MachineData} {VE : Int64 → Prop} {stop inv post : MachineState → Prop}
    {s : MachineData}
    (hG : Guarantee machine Rs (before ++ (fl ++ after)).toExecutable
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩)
    (hinv : ∀ u, inv u → BodyInvPD c.cfg e ra t
      Rs (before ++ (fl ++ after)).toExecutable
      (bodyCode c parts (before ++ (fl ++ after)) before.length)
      (fun _ _ st => bodyCode c parts (before ++ (fl ++ after)) before.length st.pc) VE
      (dynTargets c parts (before ++ (fl ++ after)) before.length) u)
    (hexit : ∀ u, atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
      pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c + j)) u → stop u)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) {lo : Nat}
    (hlo : CallerGuard lo (spN s)) {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine Rs (before ++ (fl ++ after)).toExecutable stop
      (OwnSt c parts (before ++ (fl ++ after)) before.length (dynFp c.cfg t.regs.SP.toBitVec))
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩ log olog st) :
    (OwnSt c parts (before ++ (fl ++ after)) before.length (dynFp c.cfg t.regs.SP.toBitVec) st ∨
        CalleeRun Rs (before ++ (fl ++ after)).toExecutable st) ∧
      (OwnSt c parts (before ++ (fl ++ after)) before.length
          (dynFp c.cfg t.regs.SP.toBitVec) st →
        CallAt (before ++ (fl ++ after)).toExecutable st →
        CallerGuard (lowest lo olog) (spN st.data)) :=
  guard_body hd hrows hcode (linkedAt_of hlink before after) hG hinv
    (fun u h29 hex => hexit u ⟨hex, h29⟩)
    ⟨⟨0, self_mem_ownPosFrom c 0 parts, rfl⟩, hx29⟩
    (relJ_start (linkedAt_of hlink before after) rfl) hlo hr

/-- **A guard of the lowest touch is a touch's**: when the prologue's lowest touch from `E` is
one of its touches, below `E`, the lowest touch from `E` of it and any later touches is one of
them, within 1 KiB above `sp` when the guard holds. -/
theorem touched_of_guard {E sp : Nat} {logP olog : List Nat} (hm : lowest E logP ∈ logP)
    (hb : ∀ a ∈ logP, a < E) (hg : CallerGuard (lowest E (logP ++ olog)) sp) :
    ∃ a ∈ logP ++ olog, a ≤ sp + probeMin := by
  have hlt : lowest E (logP ++ olog) < E := by
    rw [lowest_append]
    exact Nat.lt_of_le_of_lt (lowest_le _ _) (hb _ hm)
  exact ⟨_, lowest_mem_of_lt hlt, hg⟩

/-! ## The signing -/

/-- **`paciasp` touches nothing**: every resolution of its step, at index `k` of `W`, touches no
address. -/
theorem paciasp_touched [PACFunction] {Rs : SymbolResolver} {W : Code} [WellFormedLayout W]
    {k : Nat} (hk : W[k]? = some paciaspInstr) {u : MachineData} {ns : List Node}
    {o : Outcome MachineData}
    (hp : Path (effA Rs W.toExecutable ⟨u, W.toExecutable.addrOf k⟩) ns o) : touched ns = [] := by
  have h := path_at hk (size_pos_of_instr hk) hp
  simp only [AArch64Asm.Atomic.RawStep.T, paciaspInstr, Emit.ins, Directive.interp,
    Instr.interp, Operation.interp, path_exec_iff] at h
  obtain ⟨_, rfl, h⟩ := h
  split at h <;> cases h <;> rfl

/-- **The signing in a prefix with touches**: a raw prefix with touches from the entry `t` at
the signing's `paciasp` (index `i`, with `pacRet`) is at the entry, having touched nothing, or a
prefix with the same touches from the signed entry (`Pac.signState`) at index `i + 1`. -/
theorem sign_reachT [PACFunction] (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {i : Nat} {cfg : FrameConfig} (hc : CodeAt W i (signProg cfg.pacRet))
    (hp : cfg.pacRet.isSome) {t : MachineData} {ra : Int64}
    (h30 : t.regs.X30.toBitVec = ra.toBitVec) {S : MachineState → Prop} {log : List Nat}
    {u : MachineState}
    (hr : ReachT machine Rs W.toExecutable S ⟨t, W.toExecutable.addrOf i⟩ log u) :
    (u = ⟨t, W.toExecutable.addrOf i⟩ ∧ log = []) ∨
      ReachT machine Rs W.toExecutable S
        ⟨Pac.signState cfg ra t, W.toExecutable.addrOf (i + 1)⟩ log u := by
  have hk : W[i]? = some paciaspInstr := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
    rw [hx] at hc
    exact (CodeAt.cons.1 hc).1
  have h1 := sign_step1 Rs hc hp h30
  refine ReachT.induct (I := fun log st => (st = ⟨t, W.toExecutable.addrOf i⟩ ∧ log = []) ∨
      ReachT machine Rs W.toExecutable S
        ⟨Pac.signState cfg ra t, W.toExecutable.addrOf (i + 1)⟩ log st)
    (.inl ⟨rfl, rfl⟩) (fun log st ns st' ih hns hpa => ?_) hr
  rcases ih with ⟨rfl, rfl⟩ | ih
  · have he := step_next h1 hpa.resolvesTo
    subst he
    rw [paciasp_touched hk hpa]
    exact .inr .refl
  · exact .inr (ih.step hns hpa)

/-- **The prologue's prefix in a function's head**: a raw prefix with touches from the entry `t`
at the signing (index `i`) to the head's end (`headLen c` past it) that ends there is a prefix
of the prologue, with the same touches, from an entry `t'` with the entry's `sp` (the signed
entry with `pacRet`, `t` without), at the prologue's start. -/
theorem head_reachT [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} (hsc : CodeAt W i (sign c).prog) {t : MachineData}
    {log : List Nat} {u : MachineState}
    (hr : ReachT machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + headLen c))
      ⟨t, W.toExecutable.addrOf i⟩ log u)
    (hu : u.pc = W.toExecutable.addrOf (i + headLen c)) :
    ∃ t' : MachineData, t'.regs.SP = t.regs.SP ∧
      ReachT machine Rs W.toExecutable
        (fun st => st.pc =
          W.toExecutable.addrOf (i + (sign c).prog.length + (enter c).prog.length))
        ⟨t', W.toExecutable.addrOf (i + (sign c).prog.length)⟩ log u := by
  have hi : i + headLen c = i + (sign c).prog.length + (enter c).prog.length := by
    simp [headLen, Nat.add_assoc]
  rw [hi] at hr hu
  cases hp : c.cfg.pacRet with
  | none =>
    have hsl : (sign c).prog.length = 0 := by simp [sign, signFrag, signProg, hp]
    rw [hsl] at hr ⊢
    exact ⟨t, rfl, hr⟩
  | some x =>
    have hsl : (sign c).prog.length = 1 := by simp [sign, signFrag, signProg, hp]
    have hsc' : CodeAt W i (signProg c.cfg.pacRet) := hsc
    have hk : W[i]? = some paciaspInstr := by rw [hp] at hsc'; exact (CodeAt.cons.1 hsc').1
    rw [hsl] at hr hu ⊢
    have hs : c.cfg.pacRet.isSome := by simp [hp]
    have h30 : t.regs.X30.toBitVec = (Int64.ofBitVec t.regs.X30.toBitVec).toBitVec := by simp
    rcases sign_reachT Rs hsc' hs h30 hr with ⟨rfl, -⟩ | h
    · refine absurd ?_ (addrOf_ne_of_pos hk (size_pos_of_instr hk)
        (n := 1 + (enter c).prog.length) (by omega))
      rw [← Nat.add_assoc]
      exact hu.symm
    · exact ⟨_, Pac.signState_sp, h⟩

/-- **The caller's guard at every call of a dynamic function, from its entry** (milestone 21,
step 21.6; plan F5): for every function `Frame.function` emits with a dynamic area (the code
shape is checked at emission, `function_guard`) whose linked code is the unprotected `fnProg`
(`hlink`; a protected function's code is `fnProgSP`, which this does not cover), at `fl` in a
well-formed unit `before ++ (fl ++ after)` (`WellFormedLayout`), entered with `sp` 16-byte
aligned (`hal`) and `N + realignMax ≤ sp` (`hroom`: the frame's size and the realignment
allowance), after the completed prologue's trace (`hpro`), with `x29` the frame pointer at the
body's start (`hx29`)
and a body guarantee whose invariant implies `BodyInvPD` and whose exits stop (`hG`, `hinv`,
`hexit`): every state its body's run reaches is the activation's own (`OwnSt`) or a callee's
before its return, and at every own call state there is an address the activation itself
touched (in the prologue, or at an own state of the body: `ReachO`, the callees' touches
excluded) at most 1 KiB above `sp`. -/
theorem fn_callerGuard [PACFunction] {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {items : List Item}
    (hf : Frame.function c.cfg name parts = .ok items) (hd : c.cfg.dynamic = true)
    (hlink : LinkedAs (fnProg c name parts) fl) {Rs : SymbolResolver} {t : MachineData}
    (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {e : Nat} {ra : Int64} {VE : Int64 → Prop}
    {stop inv post : MachineState → Prop} {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩)
    (hG : Guarantee machine Rs (before ++ (fl ++ after)).toExecutable
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩)
    (hinv : ∀ u, inv u → BodyInvPD c.cfg e ra t
      Rs (before ++ (fl ++ after)).toExecutable
      (bodyCode c parts (before ++ (fl ++ after)) before.length)
      (fun _ _ st => bodyCode c parts (before ++ (fl ++ after)) before.length st.pc) VE
      (dynTargets c parts (before ++ (fl ++ after)) before.length) u)
    (hexit : ∀ u, atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
      pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c + j)) u → stop u)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) {log olog : List Nat}
    {st : MachineState}
    (hr : ReachO machine Rs (before ++ (fl ++ after)).toExecutable stop
      (OwnSt c parts (before ++ (fl ++ after)) before.length (dynFp c.cfg t.regs.SP.toBitVec))
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩ log olog st) :
    (OwnSt c parts (before ++ (fl ++ after)) before.length (dynFp c.cfg t.regs.SP.toBitVec) st ∨
        CalleeRun Rs (before ++ (fl ++ after)).toExecutable st) ∧
      (OwnSt c parts (before ++ (fl ++ after)) before.length
          (dynFp c.cfg t.regs.SP.toBitVec) st →
        CallAt (before ++ (fl ++ after)).toExecutable st →
        ∃ a ∈ logP ++ olog, a ≤ spN st.data + probeMin) := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hi : before.length + headLen c =
      before.length + (sign c).prog.length + (enter c).prog.length := by
    simp [headLen, Nat.add_assoc]
  have hS : CodeAt (before ++ (fl ++ after)) before.length (sign c).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid before (sign c).prog
      (((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ++ after)
    simpa using this
  have hW : CodeAt (before ++ (fl ++ after)) (before.length + (sign c).prog.length)
      (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid (before ++ (sign c).prog) (enter c (probeLabel name)).prog
      ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  obtain ⟨t', hsp', hpro⟩ := head_reachT c Rs hS hpro rfl
  rw [← hlen] at hpro
  replace hal : t'.regs.SP.toBitVec.toNat % 16 = 0 := by rw [hsp']; exact hal
  replace hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t'.regs.SP.toBitVec.toNat := by
    rw [hsp']; exact hroom
  obtain ⟨hcode, hrows⟩ := function_guard hf (FrameConfig.checked_cfg c)
  have hrec : c.cfg.record = true := by simp [FrameConfig.record, FrameConfig.fp, hd]
  have hlo := callerGuard_static c Rs hW hal hroom hpro (by rw [hlen, ← hi]) hrec []
  obtain ⟨-, hb, hend⟩ := enter_touches c Rs hW hal hroom hpro
  have hm := ((hend (by rw [hlen, ← hi])).1 hrec).2
  have h := body_callerGuard hd hrows hcode hlink hG hinv hexit hx29 hlo hr
  refine ⟨h.1, fun ho hc => touched_of_guard hm (fun a ha => (hb a ha).2) ?_⟩
  rw [lowest_append]
  exact h.2 ho hc

/-! ## Static frames -/

/-- **A call at an own position is in a frame with a record**: an exit is no call (`ExitOk`),
and an own call has a record (`InstrOk`). -/
theorem own_callAt_record {c : CheckedFrameConfig} {name : String}
    {parts : List FnPart} {W : Code} [WellFormedLayout W] {b : Nat}
    (hcode : GuardCode c name parts) (hq : LinkedAt W b (fnProg c name parts))
    {st : MachineState} (hp : BodyPos c parts W b st.pc)
    (hc : CallAt W.toExecutable st) : c.cfg.record = true := by
  obtain ⟨x0, hx0, hpc⟩ := hp
  obtain ⟨u, pc⟩ := st
  simp only at hpc
  subst hpc
  rcases own_row hcode hq _ (headLen c + x0) rfl
      ⟨Nat.le_add_right _ _, by simpa using hx0⟩ with
    ⟨x1, hx1, he⟩ | ⟨m, i, -, hk, hok, he⟩
  · have hE := hcode.2.2 x1 hx1
    unfold ExitOk at hE
    split at hE
    · rename_i ins hk
      obtain ⟨i', hW, hii⟩ := hq.instr hk
      have hii : i' = ins := hii.resolve_right fun h => by rw [h.1] at hE; cases hE
      subst hii
      rw [Nat.add_assoc, he, Nat.add_assoc] at hc
      exact absurd hc (not_callAt_of_instr hW hE u)
    · exact hE.elim
  · by_cases hic : isCall (.instr i) = true
    · have h2 := hok.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hic)] at h2
      exact h2.1
    · obtain ⟨i', hW, hii⟩ := hq.instr hk
      have hii : i' = i := hii.resolve_right fun h => hic h.1
      subst hii
      rw [Nat.add_assoc, he] at hc
      exact absurd hc (not_callAt_of_instr hW (by simpa using hic) u)

/-- **A state of a static body's own code**: at an own position (`BodyPos`), with `sp` the
body's `B`. A static body does not move `sp`, so this is the activation's identity, with a frame
pointer or without: `StaysOut` keeps every callee out of it. -/
def OwnStS (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (b : Nat)
    (B : BitVec 64) (st : MachineState) : Prop :=
  BodyPos c parts W b st.pc ∧ st.data.regs.SP.toBitVec = B

/-- **Every state of a static body's run is its own or a callee's** (milestone 21, step 21.6):
along every raw prefix of a run of a static body with the guard's code shape (`GuardCode`) and
own positions of body rows (`BodyRows`), linked in `W` from `b`, with a guarantee whose
invariant has `FunctionContractP`'s `BodyInvP` and whose stop holds at the body's exits at `B`,
from an own state (`OwnStS`), every state is the activation's own, at `B`, or a callee's before
its return. So every own call is at `sp = B`, derived from the run, not assumed. Every step is
read from the code, a call from `BodyInvP`'s callee (which returns to the next own position at
`B`, and stays out of the caller's own states, `StaysOut`) and a `br` from its targets. -/
theorem guard_body_s [PACFunction] {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {W : Code} [WellFormedLayout W] {b : Nat} {R : SymbolResolver} (hs : c.cfg.dynamic = false)
    (hrows : BodyRows c name parts) (hcode : GuardCode c name parts)
    (hq : LinkedAt W b (fnProg c name parts)) {ra : Int64} {t : MachineData}
    {VE : Int64 → Prop} {stop inv post : MachineState → Prop} {x : MachineState}
    (hG : Guarantee machine R W.toExecutable stop inv post x)
    (hinv : ∀ u, inv u → BodyInvP c.cfg ra t R W.toExecutable
      (bodyCode c parts W b)
      (OwnState (fnCode c parts W b) (cieCode c parts W b) (signedCode c parts W b)) VE
      (dynTargets c parts W b) u)
    (hexit : ∀ u, u.data.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec →
      (∃ j ∈ exits c parts, u.pc = W.toExecutable.addrOf (b + headLen c + j)) →
      stop u)
    (hx : OwnStS c parts W b ((geometry c.cfg).bodySp t.regs.SP.toBitVec) x)
    {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine R W.toExecutable stop
      (OwnStS c parts W b ((geometry c.cfg).bodySp t.regs.SP.toBitVec)) x log olog st) :
    OwnStS c parts W b ((geometry c.cfg).bodySp t.regs.SP.toBitVec) st ∨
      CalleeRun R W.toExecutable st := by
  have h := guard_trace hG (lo := 0)
    (OwnStS c parts W b ((geometry c.cfg).bodySp t.regs.SP.toBitVec))
    (fun _ => OwnStS c parts W b ((geometry c.cfg).bodySp t.regs.SP.toBitVec))
    (fun ret C u => OwnStS c parts W b ((geometry c.cfg).bodySp t.regs.SP.toBitVec) u →
      Returned ret C u)
    (fun _ _ h => h) (fun _ _ _ h ho => h ho) hx
    (fun tr log st ns st' _ hinvs hO hns hp => by
      obtain ⟨⟨x0, hx0, hpc⟩, hsp⟩ := hO
      have hbc := hrows.bodyCode hq ⟨x0, hx0, hpc⟩
      rcases own_row hcode hq _ (headLen c + x0) rfl
          ⟨Nat.le_add_right _ _, by simpa using hx0⟩ with
        ⟨x1, hx1, he⟩ | ⟨m, i, -, hk, hok, he⟩
      · exact absurd (hexit st hsp ⟨x1, hx1, by rw [hpc, Nat.add_assoc, he]⟩) hns
      have hpcm : st.pc = W.toExecutable.addrOf (b + m) := by rw [hpc, Nat.add_assoc, he]
      obtain ⟨u, pc⟩ := st
      simp only at hpcm hsp hbc
      subst hpcm
      obtain ⟨-, hcall, hbr⟩ := hinv _ hinvs hbc hsp
      obtain ⟨i', hW, hii⟩ := hq.instr hk
      obtain ⟨-, hok⟩ := hok
      by_cases hic : isCall (.instr i) = true
      · -- a call: the callee returns to the next own position at `B`
        have hic' : isCall (.instr i') = true := by
          rcases hii with rfl | h
          · exact hic
          · exact h.2.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hic)] at hok
        have hca := callAt_of_instr hW hic' u
        obtain ⟨-, hne, hgu⟩ := VerifiedAsm.step_next (M := machine) (hcall hca).2
          hp.resolvesTo
        obtain ⟨h30, -⟩ := path_call hW hic' hp
        refine .inr ⟨_, _, _, _, st', [], hgu, .refl, fun h => hne h.1, ?_, ?_, ?_⟩
        · exact Nat.le_trans (lowest_le _ _) (Nat.zero_le _)
        · intro u' hK hO
          exact hK.2.1 hO.2 (ownState_of_bodyCode (hrows.bodyCode hq hO.1))
        · intro log' u' hret _ _ _
          have hpc' : u'.pc = W.toExecutable.addrOf (b + (m + 1)) := by rw [hret.1, h30]; rfl
          exact ⟨bodyPos_of hok.2 hpc', hret.2⟩
      have hii : i' = i := hii.resolve_right fun h => hic h.1
      rw [hii] at hW
      rw [ite_eq_right_of_eq_false _ _ (eq_false hic)] at hok
      by_cases hb : isBrDir (.instr i) = true
      · -- a `br`: to a `dispatch` part's declared target, an own label
        have hT := VerifiedAsm.step_next (M := machine) (hbr (brAt_of_instr hW hb u)).2
          hp.resolvesTo
        obtain ⟨bb, hbb, -, l, hl, hlab⟩ := hT
        obtain ⟨⟨z, -, hzown, hz⟩, -⟩ := hcode.2.1 bb hbb l hl
        have hpz : st'.pc = W.toExecutable.addrOf (b + z) := by
          rw [← Kraken.Labels.label!_of_label? hlab, label!_eq_addrOf (hq.label hz)]
        obtain ⟨⟨-, hspf⟩, -⟩ := path_frame hW hp
        refine .inl ⟨bodyPos_of hzown hpz, ?_⟩
        rw [hspf (sp_of_isBr hb)]
        exact hsp
      rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hok
      obtain ⟨hret, hown1, hbt, hspc⟩ := hok
      have hs0 : (Writes.ofInstr i).sp = false :=
        hspc.resolve_right fun h => absurd (hs.symm.trans h.1) (by decide)
      obtain ⟨⟨-, hspf⟩, hpc' | hj⟩ := path_frame hW hp
      · -- the fall-through, keeping `sp`
        refine .inl ⟨bodyPos_of hown1 hpc', ?_⟩
        rw [hspf hs0]
        exact hsp
      · -- a jump: a direct branch to an own label, keeping `sp`
        obtain ⟨tg, hbt', hst'⟩ := jmp_target (by simpa using hic) hret hj
        rw [hbt'] at hbt
        obtain ⟨l, rfl, ⟨z, -, hzown, hz⟩, -⟩ := hbt.label
        have hpz : st'.pc = W.toExecutable.addrOf (b + z) := by
          rw [hst', evalBranchTarget_label, label!_eq_addrOf (hq.label hz)]
        refine .inl ⟨bodyPos_of hzown hpz, ?_⟩
        rw [hspf hs0]
        exact hsp) hr
  rcases h with ho | hcal
  · exact .inl ho
  · exact .inr hcal.calleeRun

/-- **The caller's guard at every call of a static function, from its entry** (milestone 21,
step 21.6; plan F5): for every function `Frame.function` emits with a static frame (with a frame
pointer or without; the code shape is checked at emission, `function_guard`), under
`FunctionContractP`'s premises on the body (its guarantee, `BodyInvP` at every state, its stop
at the exits at `B`), from the entry `E` through the signing and the prologue's run to the
body's start (whose `sp` is the body's `B`, `enter_end_sp`): every state the body's run reaches
is the activation's own (`OwnStS`, at `B`) or a callee's before its return, and at every own call
state there is an address the prologue of this activation touched at most 1 KiB above `sp` (a
frame whose body calls has a record, `own_callAt_record`, and its prologue's lowest touch is one
of its own, `enter_touches`). No callee's touch is used. -/
theorem fn_callerGuard_static [PACFunction] {c : CheckedFrameConfig} {name : String}
    {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {items : List Item}
    (hf : Frame.function c.cfg name parts = .ok items) (hs : c.cfg.dynamic = false)
    (hlink : LinkedAs (fnProg c name parts) fl) {Rs : SymbolResolver} {t : MachineData}
    (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {ra : Int64} {VE : Int64 → Prop}
    {stop inv post : MachineState → Prop} {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩)
    (hG : Guarantee machine Rs (before ++ (fl ++ after)).toExecutable
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩)
    (hinv : ∀ u, inv u → BodyInvP c.cfg ra t
      Rs (before ++ (fl ++ after)).toExecutable
      (bodyCode c parts (before ++ (fl ++ after)) before.length)
      (OwnState (fnCode c parts (before ++ (fl ++ after)) before.length)
        (cieCode c parts (before ++ (fl ++ after)) before.length)
        (signedCode c parts (before ++ (fl ++ after)) before.length)) VE
      (dynTargets c parts (before ++ (fl ++ after)) before.length) u)
    (hexit : ∀ u, ((∃ j ∈ exits c parts, u.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c + j)) ∧
      u.data.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec) → stop u)
    {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine Rs (before ++ (fl ++ after)).toExecutable stop
      (OwnStS c parts (before ++ (fl ++ after)) before.length
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec))
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩ log olog st) :
    (OwnStS c parts (before ++ (fl ++ after)) before.length
          ((geometry c.cfg).bodySp t.regs.SP.toBitVec) st ∨
        CalleeRun Rs (before ++ (fl ++ after)).toExecutable st) ∧
      (OwnStS c parts (before ++ (fl ++ after)) before.length
          ((geometry c.cfg).bodySp t.regs.SP.toBitVec) st →
        CallAt (before ++ (fl ++ after)).toExecutable st →
        ∃ a ∈ logP, a ≤ spN st.data + probeMin) := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hi : before.length + headLen c =
      before.length + (sign c).prog.length + (enter c).prog.length := by
    simp [headLen, Nat.add_assoc]
  have hS : CodeAt (before ++ (fl ++ after)) before.length (sign c).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid before (sign c).prog
      (((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ++ after)
    simpa using this
  have hW : CodeAt (before ++ (fl ++ after)) (before.length + (sign c).prog.length)
      (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid (before ++ (sign c).prog) (enter c (probeLabel name)).prog
      ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  obtain ⟨t', hsp', hpro⟩ := head_reachT c Rs hS hpro rfl
  rw [← hlen] at hpro
  replace hal : t'.regs.SP.toBitVec.toNat % 16 = 0 := by rw [hsp']; exact hal
  replace hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t'.regs.SP.toBitVec.toNat := by
    rw [hsp']; exact hroom
  obtain ⟨hcode, hrows⟩ := function_guard hf (FrameConfig.checked_cfg c)
  have hq := linkedAt_of hlink before after
  have hB := enter_end_sp c Rs hW hal hroom hpro (by rw [hlen, ← hi])
  rw [hsp'] at hB
  refine ⟨guard_body_s hs hrows hcode hq hG hinv (fun u hsp hex => hexit u ⟨hex, hsp⟩)
    ⟨⟨0, self_mem_ownPosFrom c 0 parts, rfl⟩, hB⟩ hr, fun ho hc => ?_⟩
  have hrec := own_callAt_record hcode hq ho.1 hc
  obtain ⟨-, -, hend⟩ := enter_touches c Rs hW hal hroom hpro
  obtain ⟨hlt, hm⟩ := (hend (by rw [hlen, ← hi])).1 hrec
  replace hlt : lowest (spN t') logP < spN s + probeMin := hlt
  refine ⟨_, hm, ?_⟩
  have : spN st.data = spN s := by
    show st.data.regs.SP.toBitVec.toNat = s.regs.SP.toBitVec.toNat
    rw [ho.2, hB]
  omega

/-- **The guard at a protected function's failure call** (milestone 21, step 21.6; plan F5): in a
static frame with a stack protector (`hp`, `hd`) whose linked code is `fnProgSP` (`hlink`: the
signing, the prologue, then the canary store) at `fl` in a well-formed unit
`before ++ (fl ++ after)` (`WellFormedLayout`), entered with `sp` 16-byte aligned (`hal`) and
`N + realignMax ≤ sp` (`hroom`), after the completed prologue's trace `logP` (`hpro`, a
`ReachT` to the body's start, which supplies the touch), at the canary check's failure call
`bl __stack_chk_fail`, whose state
`function_correct_sp`'s overwritten outcome gives with `CanaryExit` (`sp` the body's `B`), there
is an address the prologue of this activation touched at most 1 KiB above `sp`. A dynamic
frame's `CanaryExit` is at `x29`, with `sp` only aligned and no relation to the live blocks
beyond the caller's `Sk`, so its failure call's guard is not this one. -/
theorem fnSP_failGuard [PACFunction] {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hp : c.cfg.stackProtector = true) (hd : c.cfg.dynamic = false)
    (hlink : LinkedAs (fnProgSP c name parts) fl)
    {Rs : SymbolResolver} {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + headLen c)⟩)
    {slot g : Int64} {G v : UInt64} {st : MachineData}
    (hst : CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st) :
    ∃ a ∈ logP, a ≤ spN st + probeMin := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hi : before.length + headLen c =
      before.length + (sign c).prog.length + (enter c).prog.length := by
    simp [headLen, Nat.add_assoc]
  have hS : CodeAt (before ++ (fl ++ after)) before.length (sign c).prog := by
    obtain ⟨bfl, i, rfl, -⟩ := fnProgSP_linked hp hlink
    have := CodeAt.mid before (sign c).prog (((enter c (probeLabel name)).prog ++
      ((canaryStore c).prog ++ (bfl ++ protExitL c (okLabel name (earlyCount parts)) i))) ++
        after)
    simpa using this
  have hW : CodeAt (before ++ (fl ++ after)) (before.length + (sign c).prog.length)
      (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, i, rfl, -⟩ := fnProgSP_linked hp hlink
    have := CodeAt.mid (before ++ (sign c).prog) (enter c (probeLabel name)).prog
      (((canaryStore c).prog ++ (bfl ++ protExitL c (okLabel name (earlyCount parts)) i)) ++
        after)
    simpa using this
  have hrec : c.cfg.record = true := by simp [FrameConfig.record, hp]
  obtain ⟨t', hsp', hpro⟩ := head_reachT c Rs hS hpro rfl
  rw [← hlen] at hpro
  replace hal : t'.regs.SP.toBitVec.toNat % 16 = 0 := by rw [hsp']; exact hal
  replace hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t'.regs.SP.toBitVec.toNat := by
    rw [hsp']; exact hroom
  have hB := enter_end_sp c Rs hW hal hroom hpro (by rw [hlen, ← hi])
  rw [hsp'] at hB
  obtain ⟨-, -, hend⟩ := enter_touches c Rs hW hal hroom hpro
  obtain ⟨hlt, hm⟩ := (hend (by rw [hlen, ← hi])).1 hrec
  replace hlt : lowest (spN t') logP < spN s + probeMin := hlt
  refine ⟨_, hm, ?_⟩
  have : spN st = spN s := by
    have h1 := hst.2.1
    simp only [CanaryBase, hd, Bool.false_eq_true, ↓reduceIte] at h1
    show st.regs.SP.toBitVec.toNat = s.regs.SP.toBitVec.toNat
    rw [h1, hB]
  omega

/-- **The canary check keeps `sp`**: its failure call is at the check's `sp`. -/
theorem CheckOut.sp {v G : UInt64} {s s' : MachineData} (h : CheckOut v G s s') :
    s'.regs.SP = s.regs.SP :=
  h.1.2.1 rfl

end AArch64Asm.Frame
