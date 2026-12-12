/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
public import LeanX86Asm.Frame.Spec
public import LeanX86Asm.Guarded

/-!
# Structured bodies: aligned at every call

`function_correct` (in `LeanX86Asm.Frame.Spec`) constrains only the body's end states. This
module gives the composition theorem whose conclusion covers every call:

* A body is a list of `BodyPart`s. A `seg p` part is code with no `call` instruction, checked
  syntactically (`BodyPart.ok`, decidable). A `call p` part (`Frame.call target` for a single
  direct or indirect call) contains the calls.
* `calls_in_call_parts`: every `call` instruction of the emitted body is in a `call` part.
* `PartsSpec` chains the parts' specifications. Each segment is specified with ordinary
  `FragmentSpec`. Each call part must start in the frame invariant (so the state before it,
  the end of the previous segment, is `FrameInv`), in a non-leaf function, and is specified
  with a guarded run (`GSpec RspAligned`), so `%rsp ≡ 0 mod 16` is required at every call it
  executes; `FrameInv.rsp_aligned` and the call rule (`FrameInv.call_entry`) discharge that.
* `function_correct_calls`: prologue, body and epilogue go from `SysV.Call` to `SysV.Ret`, by
  a *guarded* run of the whole procedure: every `call` instruction the procedure executes
  (before it returns) executes with `%rsp ≡ 0 mod 16`. This is a statement about the composed
  program.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace LeanX86Asm.Frame

/-- The condition at every call: `%rsp` is 16-byte aligned. -/
abbrev RspAligned (s : MachineData) : Prop := s.regs.rsp.toBitVec.toNat % 16 = 0

/-! ## The prologue and epilogue make no calls -/

theorem noCalls_pushInstr (r : CalleeSaved) : noCalls (pushInstr r) = true := by cases r <;> rfl
theorem noCalls_popInstr (r : CalleeSaved) : noCalls (popInstr r) = true := by cases r <;> rfl
theorem noCalls_pushesProg (rs : List CalleeSaved) : noCalls (pushesProg rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [pushesProg, noCalls_append, noCalls_pushInstr, ih]; rfl
theorem noCalls_popsProg (rs : List CalleeSaved) : noCalls (popsProg rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [popsProg, noCalls_append, noCalls_popInstr, ih]; rfl
theorem noCalls_probedAlloc (n : Nat) : noCalls (probedAlloc n) = true := by
  have : ∀ k, noCalls (List.replicate k probeStep).flatten = true := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, noCalls_append, ih]; rfl
  rw [probedAlloc, noCalls_append, this]; split <;> rfl
theorem noCalls_enterProg (cfg : FrameConfig) : noCalls cfg.enterProg = true := by
  rw [FrameConfig.enterProg, noCalls_append, noCalls_append, noCalls_append, noCalls_pushesProg]
  unfold FrameConfig.fpProg FrameConfig.realignProg FrameConfig.allocProg
  repeat' split
  all_goals first | rfl | (rw [noCalls_probedAlloc]; rfl)
theorem noCalls_leaveProg (cfg : FrameConfig) : noCalls cfg.leaveProg = true := by
  rw [FrameConfig.leaveProg, noCalls_append, noCalls_append, noCalls_popsProg]
  unfold FrameConfig.deallocProg FrameConfig.fpRestoreProg
  repeat' split
  all_goals rfl

/-! ## Structured bodies -/

/-- A part of a body: a segment without calls, or a part that makes calls. -/
inductive BodyPart where
  | seg (p : _root_.Program)
  | call (p : _root_.Program)

namespace BodyPart

def prog : BodyPart → _root_.Program
  | seg p => p
  | call p => p

/-- The syntactic check: segments contain no `call` instruction. -/
def ok : BodyPart → Bool
  | seg p => noCalls p
  | call _ => true

def isCallPart : BodyPart → Bool
  | seg _ => false
  | call _ => true

end BodyPart

/-- `Frame.call`: a single direct (`call label`) or indirect (`call *%reg`, `call *mem`) call. -/
def call (target : RelRegOrMem) : BodyPart :=
  .call [.instr (.regular .W64 .W64 (.call target) false)]

/-- The emitted body. -/
def bodyProg : List BodyPart → _root_.Program
  | [] => []
  | b :: bs => b.prog ++ bodyProg bs

/-- **Every call of the emitted body is in a call part** (for parts that pass the check). -/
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
        have := List.all_eq_true.mp (hok _ List.mem_cons_self) d hd
        simp_all
    · obtain ⟨b', hb', h1, h2⟩ := ih (fun b hb => hok b (List.mem_cons_of_mem _ hb)) hd
      exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩

theorem closed_append {p q : _root_.Program}
    (hp : p.usedLabels ⊆ Kraken.Program.labels p) (hq : q.usedLabels ⊆ Kraken.Program.labels q) :
    (p ++ q).usedLabels ⊆ Kraken.Program.labels (p ++ q) := by
  intro x hx
  rw [usedLabels_append] at hx
  simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl (hp hx)
  · exact .inr (hq hx)

theorem closed_bodyProg (parts : List BodyPart)
    (h : ∀ b ∈ parts, b.prog.usedLabels ⊆ Kraken.Program.labels b.prog) :
    (bodyProg parts).usedLabels ⊆ Kraken.Program.labels (bodyProg parts) := by
  induction parts with
  | nil => intro _ h; cases h
  | cons b bs ih =>
    exact closed_append (h b List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The specification of one part, from `P` to `M`, in a procedure with configuration `cfg`,
callee reservation `e`, return address `ra` and entry state `t`. A call part needs a non-leaf
function, starts in the frame invariant, and has a guarded specification. -/
def PartSpec (cfg : FrameConfig) (e : Nat) (ra : Int64) (t : MachineData) :
    BodyPart → (MachineData → Prop) → (MachineData → Prop) → Prop
  | .seg p, P, M => ∀ l : WellFormedLayout p, @FragmentSpec p l P (fun _ s => M s)
  | .call p, P, M => cfg.leaf = false ∧ (∀ s, P s → ∃ R, FrameInv cfg e R ra t s) ∧
      ∀ l : WellFormedLayout p, @GSpec RspAligned p l P (fun _ s => M s)

/-- The parts' specifications chained from `P` to `M`. -/
def PartsSpec (cfg : FrameConfig) (e : Nat) (ra : Int64) (t : MachineData) :
    List BodyPart → (MachineData → Prop) → (MachineData → Prop) → Prop
  | [], P, M => ∀ s, P s → M s
  | b :: bs, P, M => ∃ N, PartSpec cfg e ra t b P N ∧ PartsSpec cfg e ra t bs N M

theorem GSpec.nil [l : WellFormedLayout ([] : _root_.Program)] (A : MachineData → Prop)
    (P M : MachineData → Prop) (h : ∀ s, P s → M s) :
    GSpec A ([] : _root_.Program) P (fun _ s => M s) :=
  @GSpec.of_noCalls [] l rfl A _ _ (@FragmentSpec.weaken [] l _ _ _ _ (@FragmentSpec.nil l P)
    (fun _ h => h) (fun s s' hs (he : s' = s) => he ▸ h s hs))

theorem PartSpec.gspec {cfg : FrameConfig} {e : Nat} {ra : Int64} {t : MachineData}
    {b : BodyPart} {P M : MachineData → Prop} (hok : b.ok = true) (h : PartSpec cfg e ra t b P M)
    [l : WellFormedLayout b.prog] : GSpec RspAligned b.prog P (fun _ s => M s) := by
  cases b with
  | seg p => exact @GSpec.of_noCalls p l hok _ _ _ (h l)
  | call p => exact h.2.2 l

/-- The body runs, guarded, from `P` to `M`. -/
theorem PartsSpec.gspec {cfg : FrameConfig} {e : Nat} {ra : Int64} {t : MachineData}
    (parts : List BodyPart) (hok : ∀ b ∈ parts, b.ok = true)
    (hcl : ∀ b ∈ parts, b.prog.usedLabels ⊆ Kraken.Program.labels b.prog)
    {P M : MachineData → Prop} (h : PartsSpec cfg e ra t parts P M) :
    ∀ [WellFormedLayout (bodyProg parts)],
      GSpec RspAligned (bodyProg parts) P (fun _ s => M s) := by
  induction parts generalizing P with
  | nil => intro l; exact @GSpec.nil l _ P M h
  | cons b bs ih =>
    intro l
    obtain ⟨N, hb, hbs⟩ := h
    have hok' := fun b hb => hok b (List.mem_cons_of_mem _ hb)
    have hcl' := fun b hb => hcl b (List.mem_cons_of_mem _ hb)
    change @GSpec RspAligned (b.prog ++ bodyProg bs) l P (fun _ s => M s)
    exact GSpec.seq (l := l) (hcl b List.mem_cons_self) (closed_bodyProg bs hcl')
      (@PartSpec.gspec cfg e ra t b P N (hok b List.mem_cons_self) hb (layoutLeft l))
      (fun _ _ => @ih hok' hcl' N hbs (layoutRight l))

/-- **Prologue, structured body and epilogue compose into a System V procedure, aligned at
every call.** As `function_correct`, for a body given as parts: segments without calls
(checked by `BodyPart.ok`) and call parts that start in the frame invariant. The conclusion is
a guarded run of the whole procedure: every `call` it executes before returning executes with
`%rsp ≡ 0 mod 16`. -/
theorem function_correct_calls (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (parts : List BodyPart)
    (hok : ∀ b ∈ parts, b.ok = true)
    (hlbl : ∀ b ∈ parts, b.prog.usedLabels ⊆ Kraken.Program.labels b.prog)
    [l : WellFormedLayout (fnProg cfg (bodyProg parts))] (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (hdisj : d.disjoint cfg.leaveClobbers = true) (hQ : ReadsOnly d (Q t))
    (hbody : PartsSpec cfg e ra t parts
      (fun s => FrameInv cfg e R ra t s ∧ cfg.enterClobbers.Agree t s)
      (fun s => FrameInv cfg e R' ra t s ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) R ra t) :
    Eventually (gstep RspAligned (fnProg cfg (bodyProg parts)).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (fnProg cfg (bodyProg parts)).toExecutable.startAddr⟩ := by
  have hbcl := closed_bodyProg parts hlbl
  have hcl := closed_append hbcl
    (closed_of_nil (p := cfg.leaveProg ++ retInstr) (by
      rw [usedLabels_append, usedLabels_leaveProg]; rfl))
  refine GSpec.seq_exit (l := l) (closed_of_nil (usedLabels_enterProg cfg)) hcl
    (@GSpec.of_noCalls _ (layoutLeft l) (noCalls_enterProg cfg) RspAligned _ _
      (@enter_spec cfg hst e R ra t hd (layoutLeft l))) ⟨rfl, hcall⟩ ?_
  rintro s1 ⟨hinv1, hag1⟩
  refine GSpec.seq_exit (l := layoutRight l) hbcl
    (closed_of_nil (by rw [usedLabels_append, usedLabels_leaveProg]; rfl))
    (@PartsSpec.gspec cfg e ra t parts hok hlbl _ _ hbody (layoutLeft (layoutRight l)))
    ⟨hinv1, hag1⟩ ?_
  rintro s2 ⟨hinv2, hq2⟩
  refine GSpec.seq_exit (l := layoutRight (layoutRight l))
    (closed_of_nil (usedLabels_leaveProg cfg)) (closed_of_nil rfl)
    (@GSpec.of_noCalls _ (layoutLeft (layoutRight (layoutRight l))) (noCalls_leaveProg cfg)
      RspAligned _ _
      (@leave_spec cfg hst e R' ra t hd (layoutLeft (layoutRight (layoutRight l))))) hinv2 ?_
  rintro s3 ⟨⟨hsp3, hsaved, hdf3, hm3⟩, hag3⟩
  refine eventually_weaken _ _ _ _ ?_ (@GEventually.of_noCalls retInstr
    (layoutRight (layoutRight (layoutRight l))).toLayout rfl RspAligned _ _
    (@ret_spec (layoutRight (layoutRight (layoutRight l))) _ ra _ s3 hsp3 hm3))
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

/-- What the guarded run says: in every state of the run from which it takes a step at a
`call` instruction of the procedure, `%rsp ≡ 0 mod 16`. -/
theorem CallGuard.aligned {e : Executable} {st : MachineState}
    (h : CallGuard RspAligned e st) {c : Kraken.Sized (Kraken.Directive Instr ConstExpr)}
    (hc : c ∈ e.directivesAtAddress st.pc) (hsz : 0 < c.size) (hcall : isCall c.directive = true) :
    st.data.regs.rsp.toBitVec.toNat % 16 = 0 :=
  h c hc hsz hcall

end LeanX86Asm.Frame
