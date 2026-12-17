/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
public import X86Asm.Frame.Spec
public import X86Asm.Guarded

/-!
# Structured bodies: aligned at every call

`function_correct` (in `X86Asm.Frame.Spec`) constrains only the body's end states, and is
about the procedure alone. This module puts the procedure in a whole program, with the
procedures it calls, and covers every call:

* A body is a list of `BodyPart`s. A `seg p` part is label-closed code with no `call`
  instruction, checked syntactically (`BodyPart.ok`, decidable). A `call target` part is a
  single `call` (`Frame.callLabel f`, `Frame.call target`); `ok` rejects an unanchored
  symbolic target, which `Frame.call` anchors (`anchorTarget`).
* `calls_in_call_parts`: every `call` instruction of the emitted body is a call part.
* `call_rule`: a `call` at index `j` of the whole program `W`, from `FrameInvS` (the frame
  invariant with live slot contents `S`), given the target (`TargetIs`: the operand evaluates,
  memory reads included) and the callee's contract as a guarded run of `W` from the target to
  the first state at `ra'` with the post-return `%rsp` (`gstepUntil … Returned`), is a guarded run to the return address ending in
  `FrameInvS` again. So calls to procedures elsewhere in `W` compose.
* `PartsSpec` chains the parts' specifications, threading the layout `W` induces on each part:
  segments by `FragmentSpec` at that layout, calls by their callee's contract.
* `function_correct_grun`: prologue, body and epilogue go from `SysV.Call` to `SysV.Ret` by a
  *guarded* run of `W`, for any body with a guarded run over it: every `call` executed before
  the procedure returns (its callees' included) executes with `%rsp ≡ 0 mod 16`.
  `function_correct_calls` is the same for a structured body given by `PartsSpec`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm.Frame

/-- The condition at every call: `%rsp` is 16-byte aligned. -/
abbrev RspAligned (s : MachineData) : Prop := s.regs.rsp.toBitVec.toNat % 16 = 0

/-! ## The prologue and epilogue make no calls -/

theorem noCalls_pushInstr (r : CalleeSaved) : noCalls machine (pushInstr r) = true := by
  cases r <;> rfl
theorem noCalls_popInstr (r : CalleeSaved) : noCalls machine (popInstr r) = true := by
  cases r <;> rfl
theorem noCalls_pushesProg (rs : List CalleeSaved) : noCalls machine (pushesProg rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [pushesProg, noCalls_append, noCalls_pushInstr, ih]; rfl
theorem noCalls_popsProg (rs : List CalleeSaved) : noCalls machine (popsProg rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [popsProg, noCalls_append, noCalls_popInstr, ih]; rfl
theorem noCalls_probedAlloc (n : Nat) : noCalls machine (probedAlloc n) = true := by
  have : ∀ k, noCalls machine (List.replicate k probeStep).flatten = true := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, noCalls_append, ih]; rfl
  rw [probedAlloc, noCalls_append, this]; split <;> rfl
theorem noCalls_enterProg (cfg : FrameConfig) : noCalls machine cfg.enterProg = true := by
  rw [FrameConfig.enterProg, noCalls_append, noCalls_append, noCalls_append, noCalls_pushesProg]
  unfold FrameConfig.fpProg FrameConfig.realignProg FrameConfig.allocProg
  repeat' split
  all_goals first | rfl | (rw [noCalls_probedAlloc]; rfl)
theorem noCalls_leaveProg (cfg : FrameConfig) : noCalls machine cfg.leaveProg = true := by
  rw [FrameConfig.leaveProg, noCalls_append, noCalls_append, noCalls_popsProg]
  unfold FrameConfig.deallocProg FrameConfig.fpRestoreProg
  repeat' split
  all_goals rfl

/-! ## Structured bodies -/

/-- The `call` directive for a target. -/
abbrev callDir (target : RelRegOrMem) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.call target false) false)

/-- The program is label-closed (decidable form of `usedLabels ⊆ labels`). -/
def closedB (p : _root_.Program) : Bool := p.usedLabels.all (· ∈ Kraken.Program.labels p)

theorem closed_of_closedB {p : _root_.Program} (h : closedB p = true) :
    p.usedLabels ⊆ Kraken.Program.labels p := fun _ hx => by
  have := List.all_eq_true.mp h _ hx
  simpa using this

/-- A part of a body: a label-closed segment without calls, or a single `call`. -/
inductive BodyPart where
  | seg (p : _root_.Program)
  | call (target : RelRegOrMem)

/-- An absolute call destination by name: a label, or a label plus or minus an integer, with no
relocation modifier. -/
def absSymTarget (e : ConstExpr) : Bool := X86.isTarget e && (X86.constMods e).isEmpty

/-- The call targets a proof-bearing body accepts, in their normal form (`none`: rejected).

* A direct call to an absolute destination `f` (`absSymTarget`) is
  `.rel (f - after_current_instruction)`: Kraken's `.rel e` adds `e` to the end of the
  instruction. The pre-`b20d11486` spelling `.rel f` (an unanchored symbolic displacement,
  which the printer renders as `.+5+f` and GNU `as` rejects) is rewritten to it.
* An integer displacement `.rel k` is kept.
* Any other relative form is rejected rather than rewritten: an already relative displacement
  such as `f - before_current_instruction` would change meaning if the end address were
  subtracted again.
* A target with a relocation modifier (`f@PLT`, `*f@GOTPCREL(%rip)`) is rejected: the frame
  rules (`TargetIs`, `call_rule`) evaluate targets under the default symbol resolver, which
  resolves no modifier, so the proof would be about an unresolved address, not the linked PLT
  or GOT target. Calls through the PLT belong to linked code (`Link.Runs`).
* Register targets, and memory targets without modifiers, are kept. -/
def normTarget : RelRegOrMem → Option RelRegOrMem
  | .rel (.sub e .after_current_instruction) =>
    if absSymTarget e then some (.rel (.sub e .after_current_instruction)) else none
  | .rel (.int64 k) => some (.rel (.int64 k))
  | .rel e => if absSymTarget e then some (.rel (.sub e .after_current_instruction)) else none
  | .reg r => some (.reg r)
  | .mem a =>
    if (X86.addr a).all (fun (_, c) => (X86.constMods c).isEmpty) then some (.mem a) else none

/-- `Frame.call`'s target: the normal form (`normTarget`) when the target is accepted, else the
target unchanged (and the part is not `ok`). -/
def anchorTarget (t : RelRegOrMem) : RelRegOrMem := (normTarget t).getD t

namespace BodyPart

def prog : BodyPart → _root_.Program
  | seg p => p
  | call target => [callDir target]

/-- The syntactic check: segments contain no `call` instruction and are label-closed. -/
def ok : BodyPart → Bool
  | seg p => noCalls machine p && closedB p
  | call t => decide (normTarget t = some t)

def isCallPart : BodyPart → Bool
  | seg _ => false
  | call _ => true

end BodyPart

/-- `Frame.call`: a single direct or indirect (`call *%reg`, `call *mem`) call. An absolute
symbolic `.rel` target is anchored (`anchorTarget`), so `Frame.call (.rel (.label f))` is
`Frame.callLabel f`; targets `normTarget` rejects (other relative forms, relocation modifiers)
are kept as given and fail `BodyPart.ok`. -/
def call (target : RelRegOrMem) : BodyPart := .call (anchorTarget target)

/-- `Frame.callLabel f`: `call f`, a direct call to the label `f`. -/
def callLabel (f : Kraken.Label) : BodyPart :=
  .call (.rel (.sub (.label f) .after_current_instruction))

/-- The emitted body. -/
def bodyProg : List BodyPart → _root_.Program
  | [] => []
  | b :: bs => b.prog ++ bodyProg bs

/-- **Every call of the emitted body is a call part** (for parts that pass the check). -/
theorem calls_in_call_parts (parts : List BodyPart) (hok : ∀ b ∈ parts, b.ok = true)
    (d : _root_.Directive) (hd : d ∈ bodyProg parts) (hc : isCall d = true) :
    ∃ b ∈ parts, b.isCallPart = true ∧ d ∈ b.prog := by
  induction parts with
  | nil => cases hd
  | cons b bs ih =>
    rcases List.mem_append.mp hd with hd | hd
    · refine ⟨b, List.mem_cons_self, ?_, hd⟩
      cases b with
      | call p => rfl
      | seg p =>
        have h := hok _ List.mem_cons_self
        simp only [BodyPart.ok, Bool.and_eq_true] at h
        have := List.all_eq_true.mp h.1 d hd
        simp_all
    · obtain ⟨b', hb', h1, h2⟩ := ih (fun b hb => hok b (List.mem_cons_of_mem _ hb)) hd
      exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩

/-! ## The call rule, in the whole program

A `call` at index `j` of the whole program `W` jumps to its target, wherever that is in `W`,
and the callee's contract is a guarded run of `W` from the target back to the return address
`addrOf (j + 1)`. So a call to a procedure elsewhere in `W` (a local helper, say) composes. -/

/-- The state just after a `call` in `s` that pushed the return address `ra'`: `%rsp` down 8,
the return address stored there, everything else as in `s`. -/
def AfterCall (ra' : Int64) (s s' : MachineData) : Prop :=
  ∃ m, s' = { s with regs := { s.regs with rsp := s.regs.rsp - 8 }, dmem := m } ∧
    ∀ F : Mem 64 → Prop, (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ F) →
      (m =⋆ RetCell ra' (s.regs.rsp.toBitVec - 8) ⋆ F)

theorem AfterCall.rsp {ra' : Int64} {s s' : MachineData} (h : AfterCall ra' s s') :
    s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 := by
  obtain ⟨m, rfl, -⟩ := h
  simp

theorem AfterCall.saved {ra' : Int64} {s s' : MachineData} (h : AfterCall ra' s s')
    (q : CalleeSaved) : q.get s'.regs = q.get s.regs := by
  obtain ⟨m, rfl, -⟩ := h
  cases q <;> rfl

/-- The target operand `tgt` of the `call` at index `j` of `W` evaluates, in state `s`, to the
address `a`: its evaluation succeeds (for a memory operand `call *mem`, the load can read) and
continues with `a`. -/
def TargetIs (W : _root_.Program) [Kraken.Layout W] (j : Nat) (tgt : RelRegOrMem)
    (s : MachineData) (a : Int64) : Prop :=
  ∀ (ret : BitVec 64 → MachineData → Effects) (post : MachineState → Prop),
    (ret a.toBitVec s).All post →
      (@RelRegOrMem.interp W.toExecutable.labels _ ⟨.W64⟩ tgt s
        ⟨W.toExecutable.addrOf j, W.toExecutable.addrOf (j + 1)⟩ ret).All post

/-- The callee has returned to `ra'`, from the call whose post-call state is `s'`: `pc = ra'`
with `%rsp` back above the return-address slot. A nested activation executing the code at `ra'`
(in a recursive call, say) runs at a lower `%rsp`, so it is not a return from this call. Only
these two are checked: a jump to `ra'` at another `%rsp` is not `Returned`, so a callee contract
stopping at `Returned` holds at the first state matching both, which need not be the first
transfer of control back to the caller (`docs/FRAMES.md`). -/
def Returned (ra' : Int64) (s' : MachineData) (st : MachineState) : Prop :=
  st.pc = ra' ∧ st.data.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8

/-- The `call` step at index `j` of `W`, to the address `a` its target denotes. -/
theorem call_step {W : _root_.Program} [l : WellFormedLayout W] {j : Nat} {tgt : RelRegOrMem}
    (hj : W[j]? = some (callDir tgt))
    {A : MachineData → Prop} {post : MachineState → Prop} {s : MachineData} (a : Int64)
    (htgt : TargetIs W j tgt s a)
    (hA : A s) (F : Mem 64 → Prop) (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ F)
    (h : ∀ s', AfterCall (W.toExecutable.addrOf (j + 1)) s s' → post ⟨s', a⟩) :
    Eventually (gstep machine A W.toExecutable) post ⟨s, W.toExecutable.addrOf j⟩ := by
  refine geventually_of_interp hj (fun _ => hA) ?_
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hmem
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp]
  refine htgt _ _ ?_
  have e8 : s.regs.get64 Reg64.rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  rw [e8]
  refine (congrArg (Kraken.Effects.All post)
    (store_sep { s with regs := s.regs.set64 Reg64.rsp (s.regs.rsp.toBitVec - 8) } _ .W64 _ _
      bs F hm hbs)).mpr ?_
  rw [Kraken.Effects.All_require_write_access]
  simp only [Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  refine h _ ⟨_, rfl, fun F' hF' => ?_⟩
  obtain ⟨bs', hbs', hm'⟩ := Owned.elim hF'
  exact Mem.storeInt_sep _ 8 bs' _ _ ⟨hm', hbs'⟩ _

/-- A direct call `call f` jumps to the label `f`. -/
theorem targetIs_label {W : _root_.Program} [Kraken.Layout W] {j : Nat} (f : Kraken.Label)
    (s : MachineData) :
    TargetIs W j (.rel (.sub (.label f) .after_current_instruction)) s
      (@Kraken.Labels.label! W.toExecutable.labels f) := by
  intro ret post h
  simpa only [RelRegOrMem.interp, ConstExpr.interp!, Int64.add_sub_cancel_left] using h

/-- An indirect call `call *%r` jumps to the address in `%r`. -/
theorem targetIs_reg {W : _root_.Program} [Kraken.Layout W] {j : Nat} (r : Reg .W64)
    (s : MachineData) : TargetIs W j (.reg r) s (Int64.ofBitVec (s.regs.get r)) := by
  intro ret post h
  simpa only [RelRegOrMem.interp, Int64.toBitVec_ofBitVec] using h

/-- A memory-indirect call `call *m` jumps to the address stored at `m`, when those 8 bytes are
readable (`bs`, in a separating conjunct). -/
theorem targetIs_mem {W : _root_.Program} [Kraken.Layout W] {j : Nat} (m : AddrExpr)
    (s : MachineData) (bs : List UInt8) (F : Mem 64 → Prop)
    (hmem : s.dmem =⋆ Eq (bs.At (@MachineData.linear ⟨.W64⟩ s m.seg
      (@AddrExpr.interp W.toExecutable.labels _ ⟨.W64⟩ m s.regs
        ⟨W.toExecutable.addrOf j, W.toExecutable.addrOf (j + 1)⟩))) ⋆ F)
    (hlen : bs.length = 8) :
    TargetIs W j (.mem m) s (Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes bs))) := by
  intro ret post h
  simp only [RelRegOrMem.interp]
  rw [load_sep _ _ .W64 _ bs F hmem hlen, Kraken.Effects.All_require_read_access]
  simpa only [Int64.toBitVec_ofBitVec] using h

theorem interp_callLabel [Kraken.Labels] (f : Kraken.Label) (s : MachineData)
    (p : Std.Rco Int64) (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp _ _ ⟨.W64⟩ (.rel (.sub (.label f) .after_current_instruction)) s p ret =
      ret (Kraken.Labels.label! f).toBitVec s := by
  simp only [RelRegOrMem.interp, ConstExpr.interp!, Int64.add_sub_cancel_left]

/-- An indirect call `call *%r` jumps to the address in `%r`. -/
theorem interp_callReg [Kraken.Labels] (r : Reg .W64) (s : MachineData)
    (p : Std.Rco Int64) (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp _ _ ⟨.W64⟩ (.reg r) s p ret =
      ret (Int64.ofBitVec (s.regs.get r)).toBitVec s := by
  simp only [RelRegOrMem.interp, Int64.toBitVec_ofBitVec]

/-- A `ret` at index `k` of `W`, from a state with the return address `ra` at `%rsp = E`: it
returns to `ra` with `%rsp = E + 8` and nothing else changed. For a callee's last step: the
run stops there (`stop`), provided `stop` does not already hold before the `ret`. -/
theorem ret_stepUntil {W : _root_.Program} [l : WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some (.instr (.regular .W64 .W64 .ret false))) {A : MachineData → Prop}
    {stop : MachineState → Prop} (s : MachineData) (E : BitVec 64) (ra : Int64)
    (F : Mem 64 → Prop) (hs : ¬ stop ⟨s, W.toExecutable.addrOf k⟩)
    (hE : s.regs.rsp.toBitVec = E) (hm : s.dmem =⋆ RetCell ra E ⋆ F) :
    Eventually (gstepUntil machine A W.toExecutable stop)
      (fun st => st.pc = ra ∧ st.data.regs = { s.regs with rsp := .ofBitVec (E + 8) } ∧
        st.data.zmms = s.zmms ∧ st.data.status = s.status ∧ st.data.df = s.df ∧
        st.data.fsBase = s.fsBase ∧ st.data.gsBase = s.gsBase ∧ st.data.dmem = s.dmem)
      ⟨s, W.toExecutable.addrOf k⟩ := by
  refine geventuallyUntil_of_interp hk hs (fun h => by simp [isCall] at h) ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp]
  have e : s.regs.get64 Reg64.rsp = E := hE
  rw [e, load_sep _ _ .W64 _ _ F hm (Int.toBytes_length _ _), Kraken.Effects.All_require_read_access]
  subst hE
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show Int64.ofBitVec _ = ra
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]

/-- A label: a guarded run from its address to the next, the state unchanged. -/
theorem GRun.label {W : _root_.Program} [WellFormedLayout W] {k : Nat} {lbl : Kraken.Label}
    (hk : W[k]? = some (.label lbl)) (A : MachineData → Prop) (P : MachineData → Prop) :
    GRun machine A W.toExecutable (W.toExecutable.addrOf k) (W.toExecutable.addrOf (k + 1)) P
      (fun s s' => s' = s) := fun s _ =>
  geventually_of_interp hk (fun h => by simp [isCall] at h)
    (by simp [Directive.interp, Kraken.Effects.All])

/-- A conditional jump `jcc lbl` at index `k` of `W`: both continuations, the target and the
fall-through, in the state unchanged. -/
theorem jcc_step {W : _root_.Program} [WellFormedLayout W] {k : Nat} {cc : CondCode}
    {lbl : Kraken.Label} (hk : W[k]? = some (.instr (.regular .W64 .W64 (.jcc cc lbl) false)))
    {A : MachineData → Prop} {post : MachineState → Prop} {s : MachineData}
    (htaken : post ⟨s, @Kraken.Labels.label! W.toExecutable.labels lbl⟩)
    (hnot : post ⟨s, W.toExecutable.addrOf (k + 1)⟩) :
    Eventually (gstep machine A W.toExecutable) post ⟨s, W.toExecutable.addrOf k⟩ := by
  refine geventually_of_interp hk (fun h => by simp [isCall] at h) ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp]
  split
  · exact htaken
  · exact hnot

/-- **The call rule.** A `call` at index `j` of the whole program `W`, from a state in the frame
invariant with slots `S`, is a guarded run from `addrOf j` to the return address
`ra' = addrOf (j + 1)`, given the callee's contract: from every state just after the call (which
satisfies the callee's `SysV.Call (e - 8)`, with the frame, `S` included, as its rest of
memory), every guarded run of `W` from the target returns to `ra'` with `SysV.Ret` (the frame now
`S'`, `R'`) and `M`. The call itself is aligned (`FrameInvS.rsp_aligned`), and afterwards the
frame invariant holds with `S'` and `R'`. -/
theorem call_rule (cfg : FrameConfig) (hst : cfg.static = true) (hleaf : cfg.leaf = false)
    {e : Nat} (he : 8 ≤ e) (he' : e < 2 ^ 64) {W : _root_.Program} [l : WellFormedLayout W]
    {j : Nat} {tgt : RelRegOrMem} (hj : W[j]? = some (callDir tgt))
    {S R S' R' : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    {P : MachineData → Prop} {M : MachineData → MachineData → Prop}
    (callee : MachineData → Int64)
    (htgt : ∀ s, P s → TargetIs W j tgt s (callee s))
    (hP : ∀ s, P s → FrameInvS cfg e S R ra t s)
    (hcallee : ∀ s, P s → ∀ s', AfterCall (W.toExecutable.addrOf (j + 1)) s s' →
      SysV.Call (e - 8) (FrameMemS cfg S R ra t) (W.toExecutable.addrOf (j + 1)) s' →
      Eventually (gstepUntil machine RspAligned W.toExecutable
        (Returned (W.toExecutable.addrOf (j + 1)) s'))
        (fun st => st.pc = W.toExecutable.addrOf (j + 1) ∧
          SysV.Ret (e - 8) (FrameMemS cfg S' R' ra t) (W.toExecutable.addrOf (j + 1)) s' st.data ∧
          M s st.data)
        ⟨s', callee s⟩) :
    GRun machine RspAligned W.toExecutable (W.toExecutable.addrOf j)
      (W.toExecutable.addrOf (j + 1)) P
      (fun s s'' => FrameInvS cfg e S' R' ra t s'' ∧ M s s'') := by
  intro s hs
  have hinv := hP s hs
  have hre : cfg.realign = false := by
    simp only [FrameConfig.static, Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1.2
  have hB : s.regs.rsp.toBitVec = slotBase cfg t := by
    have hrz : cfg.useRedZone = false := by simp [FrameConfig.useRedZone, hleaf]
    rw [hinv.2.1, FrameConfig.bodyRsp, hrz]; rfl
  have hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆ S ⋆
        Reserve (e - 8) (slotBase cfg t - 8) ⋆ R) := by
    have hm := hinv.2.2.2.2.2
    rw [reserve_call e _ he he'] at hm
    rw [hB]
    have : s.dmem =⋆ Owned 8 (slotBase cfg t - 8) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
        SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆ S ⋆
        Reserve (e - 8) (slotBase cfg t - 8) ⋆ R := by ecancel
    simpa only [sep_assoc] using this
  refine eventually_trans _ _ _ _ (call_step (post := fun st => Eventually
      (gstep machine RspAligned W.toExecutable) (fun st => st.pc = W.toExecutable.addrOf (j + 1) ∧
        FrameInvS cfg e S' R' ra t st.data ∧ M s st.data) st)
      hj (callee s) (htgt s hs) (hinv.rsp_aligned hre hleaf) _ hmem fun s' hac => ?_)
    (fun _ h => h)
  have hcall := hinv.call_entry hst hleaf he he' (W.toExecutable.addrOf (j + 1)) s' hac.rsp
    (by obtain ⟨m, rfl, -⟩ := hac; rfl) (by obtain ⟨m, rfl, hm⟩ := hac; exact hm)
  refine eventually_weaken _ _ _ _ ?_ (Eventually.of_gstepUntil (hcallee s hs s' hac hcall))
  rintro st ⟨hpc, hret, hM⟩
  exact ⟨hpc, hinv.of_ret hleaf he he' hac.rsp hac.saved hret, hM⟩

/-! ## Specifications of structured bodies

The body's specification is checked at the layout the whole program `W` induces on each part
(`PartsSpec` threads it, as `function_correct` does for an unstructured body), and each call is
specified by its callee's contract in `W`. -/

/-- The specification of one part at index `i` of the whole program `W`, from `P` to `N`, in a
procedure with configuration `cfg`, callee reservation `e`, return address `ra` and entry state
`t`. A segment needs a `FragmentSpec` at its layout `lp` (the one `W` induces on it). A call
needs a non-leaf frame, a precondition that implies the frame invariant (with some slot
predicate `S`), its target (`callee`), and the callee's contract in `W` (as in `call_rule`). -/
def PartSpec (cfg : FrameConfig) (e : Nat) (ra : Int64) (t : MachineData) (W : _root_.Program)
    [WellFormedLayout W] (i : Nat) :
    (b : BodyPart) → WellFormedLayout b.prog → (MachineData → Prop) → (MachineData → Prop) → Prop
  | .seg p, lp, P, N => @FragmentSpec p lp P (fun _ s => N s)
  | .call tgt, _, P, N => cfg.leaf = false ∧ 8 ≤ e ∧
      ∃ (S R S' R' : Mem 64 → Prop) (callee : MachineData → Int64)
        (M : MachineData → MachineData → Prop),
      (∀ s, P s → FrameInvS cfg e S R ra t s) ∧
      (∀ s, P s → TargetIs W i tgt s (callee s)) ∧
      (∀ s, P s → ∀ s', AfterCall (W.toExecutable.addrOf (i + 1)) s s' →
        SysV.Call (e - 8) (FrameMemS cfg S R ra t) (W.toExecutable.addrOf (i + 1)) s' →
        Eventually (gstepUntil machine RspAligned W.toExecutable
          (Returned (W.toExecutable.addrOf (i + 1)) s'))
          (fun st => st.pc = W.toExecutable.addrOf (i + 1) ∧
            SysV.Ret (e - 8) (FrameMemS cfg S' R' ra t) (W.toExecutable.addrOf (i + 1)) s'
              st.data ∧ M s st.data)
          ⟨s', callee s⟩) ∧
      (∀ s s'', P s → FrameInvS cfg e S' R' ra t s'' → M s s'' → N s'')

/-- The parts' specifications chained from `P` to `M`, the parts starting at index `i` of `W`,
each at the layout induced by the layout `l` of the parts' program. -/
def PartsSpec (cfg : FrameConfig) (e : Nat) (ra : Int64) (t : MachineData) (W : _root_.Program)
    [WellFormedLayout W] :
    (parts : List BodyPart) → (i : Nat) → WellFormedLayout (bodyProg parts) →
      (MachineData → Prop) → (MachineData → Prop) → Prop
  | [], _, _, P, M => ∀ s, P s → M s
  | b :: bs, i, l, P, M => ∃ N, PartSpec cfg e ra t W i b (layoutLeft (p₂ := bodyProg bs) l) P N ∧
      PartsSpec cfg e ra t W bs (i + b.prog.length) (layoutRight (p₁ := b.prog) l) N M

/-- A part, as specified, is a guarded run of `W` between its addresses. -/
theorem PartSpec.grun {cfg : FrameConfig} (hst : cfg.static = true) {e : Nat} (he' : e < 2 ^ 64)
    {ra : Int64} {t : MachineData} {W : _root_.Program} [WellFormedLayout W] {i : Nat}
    {b : BodyPart} {lb : WellFormedLayout b.prog} (hsub : Sub b.prog W i) (hok : b.ok = true)
    {P N : MachineData → Prop} (h : PartSpec cfg e ra t W i b lb P N) :
    GRun machine RspAligned W.toExecutable (W.toExecutable.addrOf i)
      (W.toExecutable.addrOf (i + b.prog.length)) P (fun _ s => N s) := by
  cases b with
  | seg p =>
    simp only [BodyPart.ok, Bool.and_eq_true] at hok
    exact GRun.of_fragmentSpec (M := machine) hsub (closed_of_closedB hok.2) hok.1 _ h
  | call tgt =>
    obtain ⟨hleaf, he, S, R, S', R', callee, M, hP, htgt, hcallee, hN⟩ := h
    have hj : W[i]? = some (callDir tgt) := by
      have := hsub.get 0 (by simp [BodyPart.prog])
      simpa [BodyPart.prog] using this
    exact (call_rule cfg hst hleaf he he' hj callee htgt hP hcallee).weaken (fun _ h => h)
      (fun s s'' hs ⟨hi, hm⟩ => hN s s'' hs hi hm)

/-- The parts, as specified, are a guarded run of `W` over the body. -/
theorem PartsSpec.grun {cfg : FrameConfig} (hst : cfg.static = true) {e : Nat}
    (he' : e < 2 ^ 64) {ra : Int64} {t : MachineData} {W : _root_.Program} [WellFormedLayout W]
    (parts : List BodyPart) (hok : ∀ b ∈ parts, b.ok = true) :
    ∀ (i : Nat) (l : WellFormedLayout (bodyProg parts))
      (_ : @Sub _ _ (bodyProg parts) l.toLayout W _ i)
      {P M : MachineData → Prop} (_ : PartsSpec cfg e ra t W parts i l P M),
    GRun machine RspAligned W.toExecutable (W.toExecutable.addrOf i)
      (W.toExecutable.addrOf (i + (bodyProg parts).length)) P (fun _ s => M s) := by
  induction parts with
  | nil =>
    intro i l hsub P M h
    simp only [bodyProg, List.length_nil, Nat.add_zero]
    exact GRun.refl _ _ _ _ _ h
  | cons b bs ih =>
    intro i l hsub P M h
    obtain ⟨N, hb, hbs⟩ := h
    have hok' := fun b hb => hok b (List.mem_cons_of_mem _ hb)
    have hsl : @Sub _ _ b.prog (layoutLeft (p₂ := bodyProg bs) l).toLayout W _ i :=
      ((Sub.left (l := l) b.prog (bodyProg bs)).trans hsub).congr (Nat.add_zero i)
    have hsr : @Sub _ _ (bodyProg bs) (layoutRight (p₁ := b.prog) l).toLayout W _
        (i + b.prog.length) :=
      (Sub.right (l := l) b.prog (bodyProg bs)).trans hsub
    have h1 := PartSpec.grun hst he' hsl (hok b List.mem_cons_self) hb
    have h2 := ih hok' (i + b.prog.length) (layoutRight l) hsr hbs
    have hlen : i + (bodyProg (b :: bs)).length = i + b.prog.length + (bodyProg bs).length := by
      simp [bodyProg, Nat.add_assoc]
    rw [hlen]
    exact h1.trans fun _ _ => h2

/-- The layout the whole program's layout induces on the body. -/
abbrev bodyLayout {cfg : FrameConfig} {body X Y : _root_.Program}
    (l : WellFormedLayout (X ++ (fnProg cfg body ++ Y))) : WellFormedLayout body :=
  layoutLeft (p₂ := cfg.leaveProg ++ retInstr) (layoutRight (p₁ := cfg.enterProg)
    (layoutLeft (p₂ := Y) (layoutRight (p₁ := X) l)))

/-- The body, as a part of the whole program, at the layout the whole program induces. -/
theorem Sub.fnBody (cfg : FrameConfig) (body X Y : _root_.Program)
    [l : WellFormedLayout (X ++ (fnProg cfg body ++ Y))] :
    @Sub _ _ body (bodyLayout l).toLayout (X ++ (fnProg cfg body ++ Y)) l.toLayout
      (X.length + cfg.enterProg.length) :=
  ((Sub.left (l := layoutRight (p₁ := cfg.enterProg) (layoutLeft (p₂ := Y)
      (layoutRight (p₁ := X) l))) body _).trans
    ((Sub.right (l := layoutLeft (p₂ := Y) (layoutRight (p₁ := X) l)) cfg.enterProg _).trans
      (((Sub.left (l := layoutRight (p₁ := X) l) (fnProg cfg body) Y).trans
        (Sub.right (l := l) X _)).congr (Nat.add_zero X.length)))).congr (Nat.add_zero _)

/-- **Prologue, body and epilogue compose into a System V procedure inside a whole program,
aligned at every call.** The procedure `fnProg cfg body` sits in the whole program
`W = X ++ (fnProg cfg body ++ Y)`, at its layout `l`; `X` and `Y` hold the rest of the program,
such as the procedures it calls. The body's contract is a guarded run of `W` from the body's
first address to its end (any code: branches around calls included), from the frame invariant
to the frame invariant and `Q`. The conclusion is a guarded run of `W`: every `call` executed
before the procedure returns (in the procedure or in its callees) executes with
`%rsp ≡ 0 mod 16`. `function_correct_calls` builds the body's run from a list of parts. -/
theorem function_correct_grun (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (body X Y : _root_.Program)
    [l : WellFormedLayout (X ++ (fnProg cfg body ++ Y))]
    (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (hdisj : d.disjoint cfg.leaveClobbers = true) (hQ : ReadsOnly d (Q t))
    (hbody : GRun machine RspAligned (X ++ (fnProg cfg body ++ Y)).toExecutable
      ((X ++ (fnProg cfg body ++ Y)).toExecutable.addrOf (X.length + cfg.enterProg.length))
      ((X ++ (fnProg cfg body ++ Y)).toExecutable.addrOf
        (X.length + cfg.enterProg.length + body.length))
      (fun s => FrameInv cfg e R ra t s ∧ cfg.enterClobbers.Agree t s)
      (fun _ s => FrameInv cfg e R' ra t s ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) R ra t) :
    Eventually (gstep machine RspAligned (X ++ (fnProg cfg body ++ Y)).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (X ++ (fnProg cfg body ++ Y)).toExecutable.addrOf X.length⟩ := by
  -- The parts of the procedure, as parts of the whole program.
  let lFY := layoutRight (p₁ := X) l
  let lF := layoutLeft (p₂ := Y) lFY
  let lBR := layoutRight (p₁ := cfg.enterProg) lF
  let lR := layoutRight (p₁ := body) lBR
  have sF := ((Sub.left (l := lFY) (fnProg cfg body) Y).trans
    (Sub.right (l := l) X _)).congr (Nat.add_zero X.length)
  have sEnter := ((Sub.left (l := lF) cfg.enterProg _).trans sF).congr (Nat.add_zero X.length)
  have sBR := (Sub.right (l := lF) cfg.enterProg _).trans sF
  have sRest := (Sub.right (l := lBR) body _).trans sBR
  have sLeave := ((Sub.left (l := lR) cfg.leaveProg retInstr).trans sRest).congr
    (Nat.add_zero _)
  have sRet := (Sub.right (l := lR) cfg.leaveProg retInstr).trans sRest
  have hEnter := GRun.of_fragmentSpec (M := machine) sEnter
    (closed_of_nil (usedLabels_enterProg cfg))
    (noCalls_enterProg cfg) RspAligned (@enter_spec cfg hst e R ra t hd (layoutLeft lF))
  have hBody := hbody
  have hLeave := GRun.of_fragmentSpec (M := machine) sLeave
    (closed_of_nil (usedLabels_leaveProg cfg))
    (noCalls_leaveProg cfg) RspAligned (@leave_spec cfg hst e R' ra t hd (layoutLeft lR))
  refine eventually_trans _ _ _ _ (hEnter t ⟨rfl, hcall⟩) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hinv1, hag1⟩
  dsimp only at hpc1; subst hpc1
  refine eventually_trans _ _ _ _ (hBody s1 ⟨hinv1, hag1⟩) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hinv2, hq2⟩
  dsimp only at hpc2; subst hpc2
  refine eventually_trans _ _ _ _ (hLeave s2 hinv2) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, ⟨hsp3, hsaved, hdf3, hm3⟩, hag3⟩
  dsimp only at hpc3; subst hpc3
  have hr0 := @Sub.addr _ _ _ (layoutRight lR).toLayout _ _ _ sRet 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at hr0
  rw [← hr0]
  refine eventually_weaken _ _ _ _ ?_ (GEventually.of_sub sRet (fun _ h => by cases h)
    (@GEventually.of_noCalls machine _ retInstr (layoutRight lR).toLayout rfl RspAligned _ _
      (@ret_spec (layoutRight lR) _ ra _ s3 hsp3 hm3)))
  rintro st ⟨hpc, hr4, hz4, hs4, hd4, hf4, hg4, hm4⟩
  have hag4 : cfg.leaveClobbers.Agree s3 st.data := by
    refine ⟨fun r hr => ?_, fun v _ => by rw [hz4], fun _ => hs4, fun _ => hd4, hf4, hg4⟩
    rw [hr4]
    cases r <;> first | rfl | exact absurd List.mem_cons_self hr
  refine ⟨hpc, ⟨?_, by rw [hd4, hdf3], ?_, ?_⟩, ?_⟩
  · rw [hr4]
  · have h := fun q => (get_rsp_update q s3.regs _).symm.trans (hsaved q)
    simp only [SysV.SavedRegs, hr4]
    exact ⟨h .rbx, h .rbp, h .r12, h .r13, h .r14, h .r15⟩
  · rw [hm4]
    exact Owned.intro hm3 (Int.toBytes_length _ _)
  · exact Clobbers.frame hdisj hQ (Clobbers.agree_union_self (hag3.trans hag4)) hq2


/-- **Prologue, structured body and epilogue** (`function_correct_grun`, for a body given as a
list of parts): label-closed segments without calls (checked by `BodyPart.ok`), specified at
the layout `l` induces on them, and calls, each specified by its callee's contract in `W`. A
convenience for straight-line call sequences; bodies with branches around calls use
`function_correct_grun` directly. -/
theorem function_correct_calls (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (parts : List BodyPart)
    (hok : ∀ b ∈ parts, b.ok = true) (X Y : _root_.Program)
    [l : WellFormedLayout (X ++ (fnProg cfg (bodyProg parts) ++ Y))]
    (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (hdisj : d.disjoint cfg.leaveClobbers = true) (hQ : ReadsOnly d (Q t))
    (hbody : PartsSpec cfg e ra t (X ++ (fnProg cfg (bodyProg parts) ++ Y)) parts
      (X.length + cfg.enterProg.length) (bodyLayout l)
      (fun s => FrameInv cfg e R ra t s ∧ cfg.enterClobbers.Agree t s)
      (fun s => FrameInv cfg e R' ra t s ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) R ra t) :
    Eventually (gstep machine RspAligned (X ++ (fnProg cfg (bodyProg parts) ++ Y)).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (X ++ (fnProg cfg (bodyProg parts) ++ Y)).toExecutable.addrOf X.length⟩ :=
  function_correct_grun cfg hst e hd (bodyProg parts) X Y R R' ra Q d t hdisj hQ
    (PartsSpec.grun hst (by omega) parts hok _ _ (Sub.fnBody cfg (bodyProg parts) X Y) hbody)
    hcall

/-- What the guarded run says: in every state of the run from which it takes a step at a
`call` instruction, `%rsp ≡ 0 mod 16`. -/
theorem CallGuard.aligned {e : Executable} {st : MachineState}
    (h : CallGuard machine RspAligned e st) {c : Kraken.Sized (Kraken.Directive Instr ConstExpr)}
    (hc : c ∈ e.directivesAtAddress st.pc) (hcall : isCall c.directive = true) :
    st.data.regs.rsp.toBitVec.toNat % 16 = 0 :=
  h c hc hcall

end X86Asm.Frame
