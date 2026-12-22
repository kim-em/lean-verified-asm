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

Milestone 21, step 21.6: the 1 KiB caller's guard (`CallerGuard`) at every call state a
dynamic body reaches, for every body with the guard's code shape (`GuardCode`,
`AArch64Asm.Frame.Proof.GuardCode`) and own positions of body rows (`BodyRows`), which
`Frame.function` checks for every dynamic body it emits (`function_guard`), from any guarantee
whose invariant has `FunctionContractPD`'s `BodyInvPD`. No step of the body is proved for the
guard: each is read from its code. In a static frame the guard holds at the body's `sp`.

* `guard_body`: along every raw prefix of such a run, from an own state (`OwnSt`: an own
  position, `x29` the activation's frame pointer) within the guard, every own call state is
  within the guard of the lowest touch. The trace invariant (`GuardOwn`, through `guard_trace`)
  is the guard, or a probe pending (after a descent's `sub`, the probe touches the new `sp`), with
  the releases' checks (`RelJ`), at the own states, and the callee's guarantee across each call
  (`InCallee`). At each own state the code gives the step (`own_row`): at an exit, the stop; a
  call (`bl`, `blr`), `BodyInvPD`'s callee, which returns to the next own position with `sp` and
  `x29` as at the call; a `br`, `BodyInvPD`'s targets, own labels (`TargetOk`); any other
  instruction, `path_frame` (`Nexts.op_frame`, for every operation): `x29` kept, at the next
  own position or an own label (`BrOk`), and `sp` kept, lowered onto a probe, or raised by a
  release's `mov sp, x16` after its check (`RelJ`: `cmp sp, x16; b.ls`, taken only when
  `sp ≤ x16`).
* `body_callerGuard`: from the body's start, linked in a unit.
* `fn_callerGuard`: from the function's entry, for every function `Frame.function` emits with
  a dynamic area, the prologue's touches first (`callerGuard_static`).
* Static frames: `callerGuard_bodySp`, every state at the body's `sp` `B` (where a static body's
  calls are: it does not move `sp`), with any later touches, is within the guard, whatever the
  body writes to `x29`; `fn_callerGuard_static` from the entry of `fnProg`, `fnSP_callerGuard`
  of `fnProgSP` with a stack protector, whose failure call is at the check's `sp`
  (`CheckOut.sp`).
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
  ∀ j l, OwnIdx c parts j → (enter c).prog.length + 4 ≤ j →
    relLabel (fnProg c name parts) j = some l →
    (st.pc = W.toExecutable.addrOf (b + j) → spN st.data ≤ x16N st.data) ∧
    (st.pc = W.toExecutable.addrOf (b + (j - 3)) →
      (CondCode.LS.interp st.data.status = true ↔ spN st.data ≤ x16N st.data))

/-- **The `br` targets of a dynamic body** (`FunctionContractPD`'s `targets`): a `dispatch`
part's `br` goes to one of its declared labels. -/
def dynTargets (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (b : Nat)
    (brPc pc : Int64) : Prop :=
  ∃ bb ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (b + (enter c).prog.length + bb.1) ∧
    ∃ l ∈ bb.2, W.toExecutable.labels.label? l = some pc

/-- **The guard's trace invariant at an own state**: own (`OwnSt`), the releases' checks
(`RelJ`), and within the guard of the lowest touch from `lo`, or at a probe. -/
def GuardOwn (X : Executable) (c : CheckedFrameConfig) (name : String) (parts : List FnPart)
    (W : Code) [Layout W] (b : Nat) (F : BitVec 64) (lo : Nat) (log : List Nat)
    (st : MachineState) : Prop :=
  OwnSt c parts W b F st ∧ RelJ c name parts W b st ∧
    (CallerGuard (lowest lo log) (spN st.data) ∨ ProbeAt X st)

section Lemmas

variable {c : CheckedFrameConfig} {name : String} {parts : List FnPart} {W : Code}
  [WellFormedLayout W] {b : Nat}

/-- An own index's address is an own position's. -/
theorem bodyPos_of {i : Nat} (hi : OwnIdx c parts i) {pc : Int64}
    (hpc : pc = W.toExecutable.addrOf (b + i)) : BodyPos c parts W b pc :=
  ⟨i - (enter c).prog.length, hi.2, by rw [hpc, Nat.add_assoc, Nat.add_sub_cancel' hi.1]⟩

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
    (hrel : ∀ j, OwnIdx c parts j → (enter c).prog.length + 4 ≤ j →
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
    (hpc : st.pc = W.toExecutable.addrOf (b + (enter c).prog.length)) :
    RelJ c name parts W b st := fun _ _ _ ho hl =>
  ⟨fun h => absurd (hpc.symm.trans h) (start_ne_rel hq ho hl).1,
    fun h => absurd (hpc.symm.trans h) (start_ne_rel hq ho hl).2⟩

end Lemmas

/-- **The guard after a step that keeps `sp` or raises it**, from the guard or a probe (whose
step touches `sp`). -/
theorem guard_next {X : Executable} {lo : Nat} {log : List Nat} {st st' : MachineState}
    {ns : List Node} (hg : CallerGuard (lowest lo log) (spN st.data) ∨ ProbeAt X st)
    (hp : Path (effA X st) ns (.next st')) (hle : spN st.data ≤ spN st'.data) :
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
theorem guard_body {c : CheckedFrameConfig} {name : String} {parts : List FnPart} {W : Code}
    [WellFormedLayout W] {b : Nat} {R : SymbolResolver}
    (hrows : BodyRows c name parts) (hcode : GuardCode c name parts)
    (hq : LinkedAt W b (fnProg c name parts)) {e : Nat} {ra : Int64} {t : MachineData}
    {VE : Int64 → Prop} {stop inv post : MachineState → Prop} {x : MachineState}
    (hG : Guarantee machine (Executable.withResolver W.toExecutable R) stop inv post x)
    (hinv : ∀ u, inv u → BodyInvPD c.cfg e ra t (Executable.withResolver W.toExecutable R)
      (bodyCode c parts W b) (fun _ _ st => bodyCode c parts W b st.pc) VE
      (dynTargets c parts W b) u)
    (hexit : ∀ u, u.data.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec →
      (∃ j ∈ exits c parts, u.pc = W.toExecutable.addrOf (b + (enter c).prog.length + j)) →
      stop u)
    (hx : OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) x)
    (hxr : RelJ c name parts W b x) {lo : Nat} (hlo : CallerGuard lo (spN x.data))
    {log : List Nat} {st : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable R) stop x log st)
    (hown : OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) st)
    (hc : CallAt (Executable.withResolver W.toExecutable R) st) :
    CallerGuard (lowest lo log) (spN st.data) := by
  have h := guard_trace hG (lo := lo)
    (GuardOwn (Executable.withResolver W.toExecutable R) c name parts W b
      (dynFp c.cfg t.regs.SP.toBitVec) lo)
    (fun ret C u => OwnSt c parts W b (dynFp c.cfg t.regs.SP.toBitVec) u → Returned ret C u)
    ⟨hx, hxr, .inl hlo⟩
    (fun tr log st ns st' _ hinvs hO hns hp => by
      obtain ⟨⟨⟨x0, hx0, hpc⟩, h29⟩, hrel, hg⟩ := hO
      have hbc := hrows.bodyCode hq ⟨x0, hx0, hpc⟩
      rcases own_row hcode hq _ ((enter c).prog.length + x0) rfl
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
      have hx29' : XReg.X29 ∉ (Writes.ofInstr i).xregs := fun h => hx29 _ h rfl
      by_cases hic : isCall (.instr i) = true
      · -- a call: the callee's run, from the guard at the call site
        have hic' : isCall (.instr i') = true := by
          rcases hii with rfl | h
          · exact hic
          · exact h.2.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hic)] at hok
        have hca := callAt_of_instr (R := R) hW hic' u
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
          obtain ⟨-, -, -, -, -, -, -, -, -, -, h29Q⟩ := hQ.2.2
          refine ⟨⟨bodyPos_of hok hpc', ?_⟩, relJ_succ hq hk (ne_of_isCall hk hic rfl) hpc'
            fun h => absurd h (ne_of_isCall hk hic rfl), .inl ?_⟩
          · rw [h29Q, h29']; exact h29
          · show CallerGuard _ u'.data.regs.SP.toBitVec.toNat
            rw [hret.2]; exact hgu'
      have hii : i' = i := hii.resolve_right fun h => hic h.1
      rw [hii] at hW
      rw [ite_eq_right_of_eq_false _ _ (eq_false hic)] at hok
      by_cases hb : isBrDir (.instr i) = true
      · -- a `br`: to a `dispatch` part's declared target, an own label
        have hT := VerifiedAsm.step_next (M := machine) (hbr (brAt_of_instr (R := R) hW hb u)).2
          hp.resolvesTo
        obtain ⟨bb, hbb, -, l, hl, hlab⟩ := hT
        obtain ⟨⟨z, -, hzown, hz⟩, hnr⟩ := hcode.2 bb hbb l hl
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
        rcases hspc with hs0 | hpr | ⟨ho4, hrl⟩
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
  rcases h with ⟨-, -, hg⟩ | hcal
  · exact hg.resolve_right fun h => h.1 hc
  · obtain ⟨ret, C, hout, hnr⟩ := hcal.out
    exact absurd (hout hown) hnr

/-- **The caller's guard at every call of a dynamic function's body** (milestone 21, step
21.6): `guard_body` from the body's start, for a body with the guard's code shape (`GuardCode`)
and own positions of body rows (`BodyRows`), both decided for the body at hand. The guarantee
is any whose invariant has `FunctionContractPD`'s `BodyInvPD` and whose stop holds at the
body's exits (`atExitD`): `FunctionContractPD`'s body premise is one. Every own call state the
body's run reaches has `sp` less than 1 KiB below the lowest address touched since the body's
start (from any `lo` within the guard there). -/
theorem body_callerGuard {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hrows : BodyRows c name parts) (hcode : GuardCode c name parts)
    (hlink : LinkedAs (fnProg c name parts) fl) {Rs : SymbolResolver} {e : Nat} {ra : Int64}
    {t : MachineData} {VE : Int64 → Prop} {stop inv post : MachineState → Prop}
    {s : MachineData}
    (hG : Guarantee machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hinv : ∀ u, inv u → BodyInvPD c.cfg e ra t
      (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (bodyCode c parts (before ++ (fl ++ after)) before.length)
      (fun _ _ st => bodyCode c parts (before ++ (fl ++ after)) before.length st.pc) VE
      (dynTargets c parts (before ++ (fl ++ after)) before.length) u)
    (hexit : ∀ u, atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
      pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + j)) u → stop u)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) {lo : Nat}
    (hlo : CallerGuard lo (spN s)) {log : List Nat} {st : MachineState}
    (hr : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩ log st)
    (hown : OwnSt c parts (before ++ (fl ++ after)) before.length
      (dynFp c.cfg t.regs.SP.toBitVec) st)
    (hc : CallAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) st) :
    CallerGuard (lowest lo log) (spN st.data) :=
  guard_body hrows hcode (linkedAt_of hlink before after) hG hinv
    (fun u h29 hex => hexit u ⟨hex, h29⟩)
    ⟨⟨0, self_mem_ownPosFrom c 0 parts, rfl⟩, hx29⟩
    (relJ_start (linkedAt_of hlink before after) rfl) hlo hr hown hc

/-- **The caller's guard at every call of a dynamic function, from its entry**: for every
function `Frame.function` emits with a dynamic area (the code shape is checked at emission,
`function_guard`), the prologue's touches bound `sp` at the body's start (`callerGuard_static`,
a dynamic frame having a record), then `body_callerGuard`. Over the prologue's touches and the
body's, at every own call state the body's run reaches, `sp` is less than 1 KiB below the
lowest address touched since the entry's `sp`. -/
theorem fn_callerGuard {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {items : List Item}
    (hf : Frame.function c.cfg name parts = .ok items) (hd : c.cfg.dynamic = true)
    (hlink : LinkedAs (fnProg c name parts) fl) {Rs : SymbolResolver} {t : MachineData}
    (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {e : Nat} {ra : Int64} {VE : Int64 → Prop}
    {stop inv post : MachineState → Prop} {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hG : Guarantee machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      stop inv post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hinv : ∀ u, inv u → BodyInvPD c.cfg e ra t
      (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (bodyCode c parts (before ++ (fl ++ after)) before.length)
      (fun _ _ st => bodyCode c parts (before ++ (fl ++ after)) before.length st.pc) VE
      (dynTargets c parts (before ++ (fl ++ after)) before.length) u)
    (hexit : ∀ u, atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
      pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + j)) u → stop u)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) {log : List Nat}
    {st : MachineState}
    (hr : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩ log st)
    (hown : OwnSt c parts (before ++ (fl ++ after)) before.length
      (dynFp c.cfg t.regs.SP.toBitVec) st)
    (hc : CallAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) st) :
    CallerGuard (lowest (spN t) (logP ++ log)) (spN st.data) := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hW : CodeAt (before ++ (fl ++ after)) before.length (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid before (enter c (probeLabel name)).prog ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  rw [← hlen] at hpro
  obtain ⟨hcode, hrows⟩ := function_guard hf (FrameConfig.checked_cfg c) hd
  have hrec : c.cfg.record = true := by simp [FrameConfig.record, FrameConfig.fp, hd]
  have hlo := callerGuard_static c Rs hW hal hroom hpro (by rw [hlen]) hrec []
  rw [lowest_append]
  exact body_callerGuard hrows hcode hlink hG hinv hexit hx29 hlo hr hown hc

/-! ## Static frames -/

/-- **The guard at the body's `sp` of a static frame**: after the prologue, at `u` with the
body's `sp` `B`, every state at `B`, with any later touches, is within the guard. A static
body does not move `sp` (no part writes it, and a call returns with it), so its activation's
own states are the ones at `B`, those the static contracts' `BodyInvP` asks about: every call
of the body is one, with a frame pointer or without, whatever the body writes to `x29`. -/
theorem callerGuard_bodySp (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat} {u : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u)
    (hu : u.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
    (hrec : c.cfg.record = true)
    (hB : u.data.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec)
    (l : List Nat) {st : MachineData}
    (hst : st.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec) :
    CallerGuard (lowest (lowest (spN t) log) l) (spN st) := by
  have h := callerGuard_static c Rs hW hal hroom hr hu hrec l
  rwa [show spN u.data = spN st by simp only [spN, hB, hst]] at h

/-- **The caller's guard at every call of a static function, from its entry**: in a frame with
a record (one that calls), over the prologue's touches and any later ones, every state at the
body's `sp` `B` (every call of the body, `callerGuard_bodySp`) is within the guard. -/
theorem fn_callerGuard_static {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hlink : LinkedAs (fnProg c name parts) fl) (hrec : c.cfg.record = true)
    {Rs : SymbolResolver} {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hB : s.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec)
    (log : List Nat) {st : MachineData}
    (hst : st.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec) :
    CallerGuard (lowest (spN t) (logP ++ log)) (spN st) := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hW : CodeAt (before ++ (fl ++ after)) before.length (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, rfl, -⟩ := fnProg_linked hlink
    have := CodeAt.mid before (enter c (probeLabel name)).prog ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  rw [← hlen] at hpro
  rw [lowest_append]
  exact callerGuard_bodySp c Rs hW hal hroom hpro (by rw [hlen]) hrec hB log hst

/-- **The same with a stack protector** (`fnProgSP`: the prologue, then the canary store): a
protected frame has a record, and every state at `B` is within the guard, the canary check's
failure call `bl __stack_chk_fail` included (at the check's `sp`, `CheckOut.sp`). -/
theorem fnSP_callerGuard {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hp : c.cfg.stackProtector = true) (hlink : LinkedAs (fnProgSP c name parts) fl)
    {Rs : SymbolResolver} {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length)⟩)
    (hB : s.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec)
    (log : List Nat) {st : MachineData}
    (hst : st.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec) :
    CallerGuard (lowest (spN t) (logP ++ log)) (spN st) := by
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hW : CodeAt (before ++ (fl ++ after)) before.length (enter c (probeLabel name)).prog := by
    obtain ⟨bfl, i, rfl, -⟩ := fnProgSP_linked hp hlink
    have := CodeAt.mid before (enter c (probeLabel name)).prog
      (((canaryStore c).prog ++ (bfl ++ protExitL c (okLabel name (earlyCount parts)) i)) ++
        after)
    simpa using this
  have hrec : c.cfg.record = true := by simp [FrameConfig.record, hp]
  rw [← hlen] at hpro
  rw [lowest_append]
  exact callerGuard_bodySp c Rs hW hal hroom hpro (by rw [hlen]) hrec hB log hst

/-- **The canary check keeps `sp`**: its failure call is at the check's `sp`. -/
theorem CheckOut.sp {v G : UInt64} {s s' : MachineData} (h : CheckOut v G s s') :
    s'.regs.SP = s.regs.SP :=
  h.1.2.1 rfl

end AArch64Asm.Frame
