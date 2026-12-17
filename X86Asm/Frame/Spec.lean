/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import Kraken.X64.Sep
public import Kraken.X64.SysV
public import X86Asm.Frame.Code

/-!
# The prologue and epilogue contracts

Proved for every *static* frame configuration (`FrameConfig.static`: no dynamic area, no
realignment, and a frame below one page, so the prologue needs no stack probes), with or
without a frame pointer, in the red zone or not, and for any list of callee-saved registers:

* `enter_spec`: `SysV.Call (frameBytes + e) R ra` (and the entry state) to `FrameInv`, changing
  only `enterClobbers`;
* `leave_spec`: `FrameInv` to `AfterLeave`, changing only `leaveClobbers`;
* `ret_spec`: `ret` from `AfterLeave`'s shape;
* `function_correct`: prologue, any body taking `FrameInv` to `FrameInv`, epilogue and `ret`
  go from `SysV.Call` to `SysV.Ret`; `empty_function_correct` instantiates it;
* `FrameInv.rsp_aligned`: `%rsp` is 16-byte aligned in the body of a non-leaf function;
* the call rule, `FrameInv.call_entry` and `FrameInv.of_ret`: a `call` from a frame-invariant
  state establishes the callee's `SysV.Call` (which includes `EntryAligned`, so the call is
  aligned), and the callee's `SysV.Ret` gives the frame invariant back;
* `FrameInvS`: the frame invariant with a separation predicate for the slot contents, and the
  call rule for it (`FrameInvS.call_entry`/`of_ret`), so live slots survive calls;
* `enterVerified`/`leaveVerified`: the same as `Verified` fragments.

The prologue is proved by sequencing per-instruction specifications (`push_spec`, `pop_spec`,
`fpSetup_spec`, `subRsp_spec`, `addRsp_spec`, stepped once with `kstep` for an arbitrary
register) with `FragmentSpec.seq (M := X86Asm.machine)`, by induction over the list of saved registers
(`pushes_spec`, `pops_spec`). A probed allocation (a frame of a page or more) is proved by
induction on its pages (`probeStep_spec`, `pages_spec`, `probedAlloc_spec`): each probe
rewrites a word of the slot area with its own value, so `enter_spec_gen` holds for every frame
size. The static theorems (`enter_spec`, `leave_spec`, `function_correct`) are stated for
`FrameConfig.static` frames (below a page); dynamic frames, of any size, are in
`X86Asm.Frame.Dynamic`.

Not proved, but generated (`X86Asm.Frame.Code`) and tested by the frames harness:
realignment for over-aligned slots.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm.Frame

/-- The 8 bytes at `a` hold `v`. -/
abbrev Slot (v : UInt64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 v.toBitVec.toInt).At a)

attribute [local kstep] CalleeSaved.reg

theorem push_spec (r : CalleeSaved) [WellFormedLayout (pushInstr r)] (A : BitVec 64)
    (F : Mem 64 → Prop) :
    FragmentSpec (pushInstr r)
      (fun s => s.regs.rsp.toBitVec = A ∧ (s.dmem =⋆ Owned 8 (A - 8) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (A - 8) } ∧ s'.zmms = s.zmms ∧
        s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Slot (r.get s.regs) (A - 8) ⋆ F)) := by
  rintro s ⟨hA, hmem⟩
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hmem
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ (r.get s.regs).toBitVec.toInt
  change Eventually (step1 (pushInstr r).toExecutable) _ ⟨s, (pushInstr r).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hA]
    exact hmem1
  case h_len => exact hbs
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases r <;> exact hst


/-- Set a callee-saved register. -/
def CalleeSaved.set (r : CalleeSaved) (regs : Reg64s) (v : UInt64) : Reg64s :=
  match r with
  | .rbx => { regs with rbx := v } | .rbp => { regs with rbp := v }
  | .r12 => { regs with r12 := v } | .r13 => { regs with r13 := v }
  | .r14 => { regs with r14 := v } | .r15 => { regs with r15 := v }

theorem roundtrip (v : UInt64) :
    (⟨BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toBitVec.toInt))⟩ : UInt64) = v := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem pop_spec (r : CalleeSaved) [WellFormedLayout (popInstr r)] (A : BitVec 64) (v : UInt64)
    (F : Mem 64 → Prop) :
    FragmentSpec (popInstr r)
      (fun s => s.regs.rsp.toBitVec = A ∧ (s.dmem =⋆ Slot v A ⋆ F))
      (fun s s' => s'.regs = r.set { s.regs with rsp := .ofBitVec (A + 8) } v ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  rintro s ⟨hA, hmem⟩
  change Eventually (step1 (popInstr r).toExecutable) _ ⟨s, (popInstr r).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hA]
    exact hmem
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases r <;> simp (config := { zetaDelta := true }) [CalleeSaved.set, CalleeSaved.reg64, roundtrip]

theorem fpSetup_spec [WellFormedLayout fpSetup] (A : BitVec 64) (F : Mem 64 → Prop) :
    FragmentSpec fpSetup
      (fun s => s.regs.rsp.toBitVec = A ∧ (s.dmem =⋆ Owned 8 (A - 8) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (A - 8), rbp := .ofBitVec (A - 8) } ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ (s'.dmem =⋆ Slot s.regs.rbp (A - 8) ⋆ F)) := by
  rintro s ⟨hA, hmem⟩
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hmem
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ s.regs.rbp.toBitVec.toInt
  change Eventually (step1 fpSetup.toExecutable) _ ⟨s, fpSetup.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hA]
    exact hmem1
  case h_len => exact hbs
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, hst⟩
  simp (config := { zetaDelta := true })
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_ofNat, UInt64.toBitVec_sub, ← UInt64.toNat_toBitVec]
  bv_omega

theorem subRsp_spec (n : Nat) [WellFormedLayout (subRsp n)] (A : BitVec 64) :
    FragmentSpec (subRsp n) (fun s => s.regs.rsp.toBitVec = A)
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (A - .ofNat 64 n) } ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  rintro s hA
  change Eventually (step1 (subRsp n).toExecutable) _ ⟨s, (subRsp n).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true })

theorem addRsp_spec (n : Nat) [WellFormedLayout (addRsp n)] (A : BitVec 64) :
    FragmentSpec (addRsp n) (fun s => s.regs.rsp.toBitVec = A)
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (A + .ofNat 64 n) } ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  rintro s hA
  change Eventually (step1 (addRsp n).toExecutable) _ ⟨s, (addRsp n).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true })
  exact UInt64.add_comm _ _


/-! ## Saved-register areas -/

/-- The values (from `regs`) of `rs` in consecutive 8-byte slots below `A`, the first at
`A - 8`. -/
def SaveArea : List CalleeSaved → Reg64s → BitVec 64 → Mem 64 → Prop
  | [], _, _ => emp
  | r :: rs, regs, A => Slot (r.get regs) (A - 8) ⋆ SaveArea rs regs (A - 8)

theorem SaveArea.congr {rs : List CalleeSaved} {a b : Reg64s}
    (h : ∀ q ∈ rs, q.get a = q.get b) (A : BitVec 64) : SaveArea rs a A = SaveArea rs b A := by
  induction rs generalizing A with
  | nil => rfl
  | cons r rs ih =>
    simp only [SaveArea]
    rw [h r List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem SaveArea.append (rs rs' : List CalleeSaved) (regs : Reg64s) (A : BitVec 64) :
    SaveArea (rs ++ rs') regs A =
      SaveArea rs regs A ⋆ SaveArea rs' regs (A - .ofNat 64 (8 * rs.length)) := by
  induction rs generalizing A with
  | nil => simp [SaveArea, emp_sep]
  | cons r rs ih =>
    simp only [List.cons_append, SaveArea, ih, sep_assoc, List.length_cons]
    congr 3
    bv_omega

theorem get_rsp_update (q : CalleeSaved) (regs : Reg64s) (v : UInt64) :
    q.get { regs with rsp := v } = q.get regs := by cases q <;> rfl

theorem get_set (q r : CalleeSaved) (regs : Reg64s) (v : UInt64) :
    q.get (r.set regs v) = if q = r then v else q.get regs := by
  cases q <;> cases r <;> rfl

theorem rsp_set (r : CalleeSaved) (regs : Reg64s) (v : UInt64) : (r.set regs v).rsp = regs.rsp := by
  cases r <;> rfl

/-- The caller-saved registers other than `%rsp` agree. -/
def OthersEq (a b : Reg64s) : Prop :=
  a.rax = b.rax ∧ a.rcx = b.rcx ∧ a.rdx = b.rdx ∧ a.rsi = b.rsi ∧ a.rdi = b.rdi ∧
  a.r8 = b.r8 ∧ a.r9 = b.r9 ∧ a.r10 = b.r10 ∧ a.r11 = b.r11

theorem OthersEq.refl (a : Reg64s) : OthersEq a a := by
  simp [OthersEq]

theorem OthersEq.trans {a b c : Reg64s} (h₁ : OthersEq a b) (h₂ : OthersEq b c) : OthersEq a c := by
  simp only [OthersEq] at *
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h₁
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h₂
  exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6,
    h7.trans g7, h8.trans g8, h9.trans g9⟩

theorem OthersEq.set (a : Reg64s) (r : CalleeSaved) (v : UInt64) : OthersEq a (r.set a v) := by
  cases r <;> simp [OthersEq, CalleeSaved.set]

theorem OthersEq.rsp (a : Reg64s) (v : UInt64) : OthersEq a { a with rsp := v } := by
  simp [OthersEq]

/-- Registers are determined by `%rsp`, the callee-saved ones and the others. -/
theorem get64_eq {a b : Reg64s} (ho : OthersEq a b) (r : Reg64) (hr : r ≠ .rsp)
    (hq : ∀ q : CalleeSaved, q.reg64 = r → q.get b = q.get a) : b.get64 r = a.get64 r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ho
  cases r <;> simp only [Reg64s.get64] <;>
    first
    | exact absurd rfl hr
    | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8] | rw [h9]
    | exact congrArg UInt64.toBitVec (hq .rbx rfl) | exact congrArg UInt64.toBitVec (hq .rbp rfl)
    | exact congrArg UInt64.toBitVec (hq .r12 rfl) | exact congrArg UInt64.toBitVec (hq .r13 rfl)
    | exact congrArg UInt64.toBitVec (hq .r14 rfl) | exact congrArg UInt64.toBitVec (hq .r15 rfl)

/-! ## Pushing and popping lists of registers -/

/-! ## Label-closedness -/

theorem usedLabels_append (p q : _root_.Program) :
    (p ++ q).usedLabels = p.usedLabels ++ q.usedLabels := by
  simp [Program.usedLabels]

theorem usedLabels_pushInstr (r : CalleeSaved) : (pushInstr r).usedLabels = [] := by
  cases r <;> rfl
theorem usedLabels_popInstr (r : CalleeSaved) : (popInstr r).usedLabels = [] := by
  cases r <;> rfl
theorem usedLabels_pushesProg (rs : List CalleeSaved) : (pushesProg rs).usedLabels = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [pushesProg, usedLabels_append, usedLabels_pushInstr, ih]; rfl
theorem usedLabels_popsProg (rs : List CalleeSaved) : (popsProg rs).usedLabels = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [popsProg, usedLabels_append, usedLabels_popInstr, ih]; rfl

theorem closed_of_nil {p : _root_.Program} (h : p.usedLabels = []) :
    p.usedLabels ⊆ Kraken.Program.labels p := by
  rw [h]; intro _ h; cases h

theorem pushes_spec (rs : List CalleeSaved) (hn : 8 * rs.length < 2 ^ 64) :
    ∀ (A : BitVec 64) (F : Mem 64 → Prop) [WellFormedLayout (pushesProg rs)],
    FragmentSpec (pushesProg rs)
      (fun s => s.regs.rsp.toBitVec = A ∧
        (s.dmem =⋆ Owned (8 * rs.length) (A - .ofNat 64 (8 * rs.length)) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (A - .ofNat 64 (8 * rs.length)) } ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ (s'.dmem =⋆ SaveArea rs s.regs A ⋆ F)) := by
  induction rs with
  | nil =>
    intro A F l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨hA, hm⟩ rfl
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · subst hA; simp
    · simpa [SaveArea] using hm
  | cons r rs ih =>
    intro A F l
    simp only [List.length_cons] at hn
    specialize ih (by omega)
    change @FragmentSpec (pushInstr r ++ pushesProg rs) l _ _
    letI : WellFormedLayout (pushInstr r ++ pushesProg rs) := l
    have hsplit : Owned (8 * (r :: rs).length) (A - .ofNat 64 (8 * (r :: rs).length)) =
        Owned (8 * rs.length) (A - 8 - .ofNat 64 (8 * rs.length)) ⋆ Owned 8 (A - 8) := by
      rw [List.length_cons, show 8 * (rs.length + 1) = 8 * rs.length + 8 by omega,
        Owned.split _ _ _ (by omega)]
      congr 2
      · bv_omega
      · bv_omega
    have h1 := @push_spec r (layoutLeft l) A
      (Owned (8 * rs.length) (A - 8 - .ofNat 64 (8 * rs.length)) ⋆ F)
    refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil (usedLabels_pushInstr r))
      (closed_of_nil (usedLabels_pushesProg rs))
      (FragmentSpec.weaken (M := X86Asm.machine) h1 (fun s ⟨hA, hm⟩ => ⟨hA, by rw [hsplit] at hm; ecancel⟩)
        (fun _ _ _ h => h)) ?_
    rintro s ⟨hA, hm⟩
    refine FragmentSpec.weaken (M := X86Asm.machine) (@ih (A - 8) (Slot (r.get s.regs) (A - 8) ⋆ F) (layoutRight l))
      ?_ ?_
    · rintro s1 ⟨hr, -, -, -, -, -, hm1⟩
      refine ⟨by rw [hr], ?_⟩
      ecancel
    · rintro s1 s2 ⟨hr1, hz1, hs1, hd1, hf1, hg1, hm1⟩ ⟨hr2, hz2, hs2, hd2, hf2, hg2, hm2⟩
      refine ⟨?_, hz2.trans hz1, hs2.trans hs1, hd2.trans hd1, hf2.trans hf1, hg2.trans hg1, ?_⟩
      · rw [hr2, hr1]
        simp only [List.length_cons, Reg64s.mk.injEq, and_true, true_and]
        apply UInt64.toBitVec_inj.mp
        show A - 8 - BitVec.ofNat 64 (8 * rs.length) = A - BitVec.ofNat 64 (8 * (rs.length + 1))
        bv_omega
      · rw [SaveArea.congr (b := s.regs) (fun q _ => by rw [hr1, get_rsp_update])] at hm2
        simp only [SaveArea]
        ecancel

theorem pops_spec (rs : List CalleeSaved) (hn : 8 * rs.length < 2 ^ 64) (vals : Reg64s) :
    ∀ (A : BitVec 64) (F : Mem 64 → Prop) [WellFormedLayout (popsProg rs)],
    FragmentSpec (popsProg rs)
      (fun s => s.regs.rsp.toBitVec = A - .ofNat 64 (8 * rs.length) ∧
        (s.dmem =⋆ SaveArea rs vals A ⋆ F))
      (fun s s' => s'.regs.rsp.toBitVec = A ∧ OthersEq s.regs s'.regs ∧
        (∀ q, q.get s'.regs = if q ∈ rs then q.get vals else q.get s.regs) ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  induction rs with
  | nil =>
    intro A F l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨hA, -⟩ rfl
    refine ⟨by simpa using hA, OthersEq.refl _, fun q => by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    intro A F l
    simp only [List.length_cons] at hn
    specialize ih (by omega)
    change @FragmentSpec (popsProg rs ++ popInstr r) l _ _
    letI : WellFormedLayout (popsProg rs ++ popInstr r) := l
    have h1 := @ih (A - 8) (Slot (r.get vals) (A - 8) ⋆ F) (layoutLeft l)
    refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil (usedLabels_popsProg rs))
      (closed_of_nil (usedLabels_popInstr r))
      (FragmentSpec.weaken (M := X86Asm.machine) h1 (fun s ⟨hA, hm⟩ => ⟨?_, ?_⟩) (fun _ _ _ h => h)) ?_
    · rw [hA, List.length_cons]; bv_omega
    · simp only [SaveArea] at hm; ecancel
    rintro s ⟨hA, hm⟩
    refine FragmentSpec.weaken (M := X86Asm.machine) (@pop_spec r (layoutRight l) (A - 8) (r.get vals)
      (SaveArea rs vals (A - 8) ⋆ F)) ?_ ?_
    · rintro s1 ⟨hr, -, -, -, -, -, -, -, hd1⟩
      refine ⟨hr, ?_⟩
      rw [hd1]; simp only [SaveArea] at hm; ecancel
    · rintro s1 s2 ⟨hr1, ho1, hq1, hz1, hs1, hd1, hf1, hg1, hm1⟩
        ⟨hr2, hz2, hs2, hdf2, hf2, hg2, hm2⟩
      refine ⟨?_, ?_, ?_, hz2.trans hz1, hs2.trans hs1, hdf2.trans hd1, hf2.trans hf1,
        hg2.trans hg1, hm2.trans hm1⟩
      · rw [hr2, rsp_set]; show A - 8 + 8 = A; bv_omega
      · rw [hr2]
        exact ho1.trans ((OthersEq.rsp _ _).trans (OthersEq.set _ _ _))
      · intro q
        rw [hr2, get_set]
        by_cases hqr : q = r
        · subst hqr; simp
        · simp only [hqr, ↓reduceIte, List.mem_cons, false_or]
          exact (get_rsp_update q s1.regs _).trans (hq1 q)

theorem ret_spec [WellFormedLayout retInstr] (E : BitVec 64) (ra : Int64) (F : Mem 64 → Prop)
    (s : MachineData) (hE : s.regs.rsp.toBitVec = E) (hm : s.dmem =⋆ RetCell ra E ⋆ F) :
    Eventually (step1 retInstr.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs = { s.regs with rsp := .ofBitVec (E + 8) } ∧
        st.data.zmms = s.zmms ∧ st.data.status = s.status ∧ st.data.df = s.df ∧
        st.data.fsBase = s.fsBase ∧ st.data.gsBase = s.gsBase ∧ st.data.dmem = s.dmem)
      ⟨s, retInstr.toExecutable.startAddr⟩ := by
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hE]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  subst hE
  refine .done _ ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show Int64.ofBitVec _ = ra
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]

/-! ## Memory bookkeeping -/

theorem SaveArea.owned (rs : List CalleeSaved) (regs : Reg64s) (hn : 8 * rs.length < 2 ^ 64) :
    ∀ (A : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64), (m =⋆ SaveArea rs regs A ⋆ F) →
      (m =⋆ Owned (8 * rs.length) (A - .ofNat 64 (8 * rs.length)) ⋆ F) := by
  induction rs with
  | nil => intro A F m h; simpa [SaveArea] using h
  | cons r rs ih =>
    intro A F m h
    simp only [List.length_cons] at hn
    simp only [SaveArea] at h
    have h1 := Owned.intro (n := 8) (by ecancel : m =⋆ Slot (r.get regs) (A - 8) ⋆
      (SaveArea rs regs (A - 8) ⋆ F)) (Int.toBytes_length _ _)
    have h2 := ih (by omega) (A - 8) (Owned 8 (A - 8) ⋆ F) m (by ecancel)
    rw [List.length_cons, show 8 * (rs.length + 1) = 8 * rs.length + 8 by omega,
      Owned.split _ _ _ (by omega)]
    have e1 : A - BitVec.ofNat 64 (8 * rs.length + 8) = A - 8 - BitVec.ofNat 64 (8 * rs.length) := by
      bv_omega
    have e2 : A - 8 - BitVec.ofNat 64 (8 * rs.length) + BitVec.ofNat 64 (8 * rs.length) = A - 8 := by
      bv_omega
    rw [e1, e2, sep_assoc]
    exact h2

/-- The caller's reservation of `a + b + c + e` bytes below `E`: from the bottom, the callee's
`e` bytes, then `c`, `b` and `a` bytes. -/
theorem reserve_split (a b c e : Nat) (E : BitVec 64) (h : a + b + c + e < 2 ^ 64) :
    Reserve (a + b + c + e) E =
      Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 c) ⋆
        (Owned c (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 c) ⋆
          (Owned b (E - .ofNat 64 a - .ofNat 64 b) ⋆ Owned a (E - .ofNat 64 a))) := by
  rw [Reserve, Reserve, show a + b + c + e = e + (c + (b + a)) by omega,
    Owned.split e _ _ (by omega), Owned.split c _ _ (by omega), Owned.split b a _ (by omega)]
  have h1 : E - .ofNat 64 (e + (c + (b + a))) =
      E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 c - .ofNat 64 e := by simp only [BitVec.ofNat_add]; grind
  have h2 : E - .ofNat 64 (e + (c + (b + a))) + .ofNat 64 e =
      E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 c := by simp only [BitVec.ofNat_add]; grind
  have h3 : E - .ofNat 64 (e + (c + (b + a))) + .ofNat 64 e + .ofNat 64 c =
      E - .ofNat 64 a - .ofNat 64 b := by simp only [BitVec.ofNat_add]; grind
  have h4 : E - .ofNat 64 (e + (c + (b + a))) + .ofNat 64 e + .ofNat 64 c + .ofNat 64 b =
      E - .ofNat 64 a := by simp only [BitVec.ofNat_add]; grind
  rw [h4, h3, h2, h1]


/-! ## The stages of the prologue and the epilogue -/

namespace FrameConfig
variable (cfg : FrameConfig)

/-- The frame-pointer save, as a list. -/
def fpList : List CalleeSaved := if cfg.fp then [.rbp] else []
/-- The frame-pointer save, as a count. -/
def fpSaves : Nat := if cfg.fp then 1 else 0
/-- Everything saved below the return address, from the top: the frame pointer, then
`pushes`. -/
def saveList : List CalleeSaved := cfg.fpList ++ cfg.pushes

/-- `%rsp` in the body, for a procedure entered with `%rsp = E`. -/
def bodyRsp (E : BitVec 64) : BitVec 64 :=
  if cfg.useRedZone then E - .ofNat 64 (8 * cfg.saves) else E - .ofNat 64 cfg.frameBytes

theorem fpList_length : cfg.fpList.length = cfg.fpSaves := by
  unfold fpList fpSaves; split <;> rfl

theorem saveList_length : cfg.saveList.length = cfg.saves := by
  rw [saveList, List.length_append, fpList_length, saves, fpSaves, Nat.add_comm]

theorem rbp_not_mem_pushes (h : cfg.fp = true) : CalleeSaved.rbp ∉ cfg.pushes := by
  simp [pushes, List.mem_eraseDups, List.mem_filter, h]

theorem saves_eq : cfg.saves = cfg.fpSaves + cfg.pushes.length := by
  rw [saves, fpSaves, Nat.add_comm]

end FrameConfig

theorem fpProg_spec (cfg : FrameConfig) (E : BitVec 64) (F : Mem 64 → Prop) :
    ∀ [WellFormedLayout cfg.fpProg], FragmentSpec cfg.fpProg
      (fun s => s.regs.rsp.toBitVec = E ∧
        (s.dmem =⋆ Owned (8 * cfg.fpSaves) (E - .ofNat 64 (8 * cfg.fpSaves)) ⋆ F))
      (fun s s' => s'.regs = (if cfg.fp then
          { s.regs with rsp := .ofBitVec (E - 8), rbp := .ofBitVec (E - 8) } else s.regs) ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ (s'.dmem =⋆ SaveArea cfg.fpList s.regs E ⋆ F)) := by
  cases hfp : cfg.fp
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := []) (by simp [FrameConfig.fpProg, hfp]) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, hm⟩ rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simpa [FrameConfig.fpList, FrameConfig.fpSaves, hfp, SaveArea] using hm
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := fpSetup) (by simp [FrameConfig.fpProg, hfp]) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (fpSetup_spec E F) ?_ ?_
    · rintro s ⟨hA, hm⟩
      exact ⟨hA, by simpa [FrameConfig.fpSaves, hfp] using hm⟩
    · rintro s s' - ⟨hr, hz, hs, hd, hf, hg, hm⟩
      refine ⟨hr, hz, hs, hd, hf, hg, ?_⟩
      simp only [FrameConfig.fpList, hfp, ↓reduceIte, SaveArea, sep_emp]
      exact hm

theorem probe_addr0 (v : BitVec 64) : BitVec.setWidth 64 (BitVec.ofInt 64
    (BitVec.ofNat 64 ({ toBitVec := v } : UInt64).toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)) = v := by simp

theorem probe_addr0b (v : BitVec 64) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)) = v := by simp

theorem probe_shift0 (x : BitVec 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x := by
  simp

theorem probe_sw : BitVec.setWidth 64 (Int64.ofNat probeInterval).toBitVec = 4096#64 := rfl

set_option maxHeartbeats 1000000 in
/-- One page of a probed allocation: `%rsp` moves down a page; the probe rewrites the word it
touches with its own value. -/
theorem probeStep_spec [WellFormedLayout probeStep] (X : BitVec 64) (F : Mem 64 → Prop) :
    FragmentSpec probeStep (fun s => s.regs.rsp.toBitVec = X ∧ (s.dmem =⋆ Owned 4096 (X - 4096#64) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (X - 4096#64) } ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Owned 4096 (X - 4096#64) ⋆ F)) := by
  rintro s ⟨hX, hm⟩
  have hsplit : Owned 4096 (X - 4096#64) =
      Owned 8 (X - 4096#64) ⋆ Owned 4088 (X - 4096#64 + BitVec.ofNat 64 8) :=
    Owned.split 8 4088 _ (by omega)
  rw [hsplit] at hm
  have hm' : s.dmem =⋆ Owned 8 (X - 4096#64) ⋆ (Owned 4088 (X - 4096#64 + BitVec.ofNat 64 8) ⋆ F) := by
    ecancel
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hm'
  change Eventually (step1 probeStep.toExecutable) _ ⟨s, probeStep.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    refine (fun a (ha : a = X - 4096#64) => (ha ▸ hmem1 : (Eq (bs.At a) ⋆ _) s.dmem)) _ ?_
    simp only [probe_addr0b, probe_shift0, probe_sw, hX]
  case h_len => exact hbs
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    refine (fun a (ha : a = X - 4096#64) => (ha ▸ hmem1 : (Eq (bs.At a) ⋆ _) s.dmem)) _ ?_
    simp only [probe_addr0, probe_shift0, probe_sw, hX]
  case h_len => exact hbs
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp (config := { zetaDelta := true }) only [probe_shift0, probe_sw]
    rw [hX]
  · simp (config := { zetaDelta := true }) only [probe_addr0, probe_shift0, probe_sw, hX]
    rw [hsplit]
    rw [Std.ExtHashMap.sep_assoc]
    exact Owned.intro (Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ _) (Int.toBytes_length _ _)

theorem usedLabels_pages (k : Nat) : _root_.Program.usedLabels (List.replicate k probeStep).flatten = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, usedLabels_append, ih]; rfl

/-- `m` pages of a probed allocation. -/
theorem pages_spec (m : Nat) : ∀ (X : BitVec 64) (F : Mem 64 → Prop), 4096 * m ≤ 2 ^ 64 →
    ∀ [WellFormedLayout (List.replicate m probeStep).flatten],
    FragmentSpec (List.replicate m probeStep).flatten
      (fun s => s.regs.rsp.toBitVec = X ∧
        (s.dmem =⋆ Owned (4096 * m) (X - BitVec.ofNat 64 (4096 * m)) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (X - BitVec.ofNat 64 (4096 * m)) } ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Owned (4096 * m) (X - BitVec.ofNat 64 (4096 * m)) ⋆ F)) := by
  induction m with
  | zero =>
    intro X F _ l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨hX, hm⟩ rfl
    refine ⟨?_, rfl, rfl, rfl, rfl, hm⟩
    subst hX; simp
  | succ m ih =>
    intro X F hm4 l
    have e : (List.replicate (m + 1) probeStep).flatten =
        probeStep ++ (List.replicate m probeStep).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    refine @FragmentSpec.of_eq X86Asm.machine _ _ e _ _ ?_ l
    intro l'
    have hsplit : Owned (4096 * (m + 1)) (X - BitVec.ofNat 64 (4096 * (m + 1))) =
        Owned (4096 * m) (X - BitVec.ofNat 64 (4096 * (m + 1))) ⋆ Owned 4096 (X - 4096#64) := by
      rw [show 4096 * (m + 1) = 4096 * m + 4096 by omega, Owned.split _ _ _ (by omega)]
      congr 2
      rw [BitVec.ofNat_add]; bv_omega
    have hX' : X - 4096#64 - BitVec.ofNat 64 (4096 * m) = X - BitVec.ofNat 64 (4096 * (m + 1)) := by
      rw [show 4096 * (m + 1) = 4096 * m + 4096 by omega, BitVec.ofNat_add]; bv_omega
    refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil rfl) (closed_of_nil (usedLabels_pages m))
      (FragmentSpec.weaken (M := X86Asm.machine) (@probeStep_spec (layoutLeft l') X (Owned (4096 * m) (X - BitVec.ofNat 64 (4096 * (m + 1))) ⋆ F))
        ?_ (fun _ _ _ h => h)) ?_
    · rintro s ⟨hX, hm⟩
      refine ⟨hX, ?_⟩
      rw [hsplit] at hm
      ecancel
    rintro s ⟨hX, -⟩
    refine FragmentSpec.weaken (M := X86Asm.machine) (@ih (X - 4096#64) (Owned 4096 (X - 4096#64) ⋆ F) (by omega) (layoutRight l'))
      ?_ ?_
    · rintro s1 ⟨hr1, -, -, -, -, hm1⟩
      refine ⟨by rw [hr1], ?_⟩
      rw [hX']
      ecancel
    · rintro s1 s2 ⟨hr1, hz1, hd1, hf1, hg1, -⟩ ⟨hr2, hz2, hd2, hf2, hg2, hm2⟩
      refine ⟨?_, hz2.trans hz1, hd2.trans hd1, hf2.trans hf1, hg2.trans hg1, ?_⟩
      · rw [hr2, hr1, hX']
      · rw [hX'] at hm2
        rw [hsplit]
        ecancel

/-- **A probed allocation** of `n` bytes (`probedAlloc`): `%rsp` moves down by `n`; the probes
rewrite words of `[X - n, X)` with their own values, so the memory assertion is kept. -/
theorem probedAlloc_spec (n : Nat) (X : BitVec 64) (F : Mem 64 → Prop) (hn : n < 2 ^ 64) :
    ∀ [WellFormedLayout (probedAlloc n)],
    FragmentSpec (probedAlloc n)
      (fun s => s.regs.rsp.toBitVec = X ∧ (s.dmem =⋆ Owned n (X - BitVec.ofNat 64 n) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := .ofBitVec (X - BitVec.ofNat 64 n) } ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Owned n (X - BitVec.ofNat 64 n) ⋆ F)) := by
  intro l
  have hq : n = n % 4096 + 4096 * (n / 4096) := by omega
  have hN : BitVec.ofNat 64 n =
      BitVec.ofNat 64 (n % 4096) + BitVec.ofNat 64 (4096 * (n / 4096)) := by
    rw [← BitVec.ofNat_add, ← hq]
  have hsplit : Owned n (X - BitVec.ofNat 64 n) =
      Owned (n % 4096) (X - BitVec.ofNat 64 n) ⋆
        Owned (4096 * (n / 4096)) (X - BitVec.ofNat 64 (4096 * (n / 4096))) := by
    have e1 : Owned n (X - BitVec.ofNat 64 n) =
        Owned (n % 4096 + 4096 * (n / 4096)) (X - BitVec.ofNat 64 n) := by rw [← hq]
    rw [e1, Owned.split _ _ _ (by omega)]
    have e2 : X - BitVec.ofNat 64 n + BitVec.ofNat 64 (n % 4096) =
        X - BitVec.ofNat 64 (4096 * (n / 4096)) := by rw [hN]; bv_omega
    rw [e2]
  have hX : X - BitVec.ofNat 64 (4096 * (n / 4096)) - BitVec.ofNat 64 (n % 4096) =
      X - BitVec.ofNat 64 n := by rw [hN]; bv_omega
  refine @FragmentSpec.of_eq X86Asm.machine _ ((List.replicate (n / 4096) probeStep).flatten ++
    (if n % 4096 = 0 then [] else subRsp (n % 4096))) rfl _ _ ?_ l
  intro l
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil (usedLabels_pages _))
    (closed_of_nil (by split <;> rfl))
    (FragmentSpec.weaken (M := X86Asm.machine) (@pages_spec (n / 4096) X (Owned (n % 4096) (X - BitVec.ofNat 64 n) ⋆ F)
      (by omega) (layoutLeft l)) ?_ (fun _ _ _ h => h)) ?_
  · rintro s ⟨hX, hm⟩
    refine ⟨hX, ?_⟩
    rw [hsplit] at hm
    ecancel
  rintro s ⟨hX0, -⟩
  have hfin : ∀ s1 s2 : MachineData,
      s1.regs = { s.regs with rsp := .ofBitVec (X - BitVec.ofNat 64 (4096 * (n / 4096))) } →
      s1.zmms = s.zmms → s1.df = s.df → s1.fsBase = s.fsBase → s1.gsBase = s.gsBase →
      (s1.dmem =⋆ Owned (4096 * (n / 4096)) (X - BitVec.ofNat 64 (4096 * (n / 4096))) ⋆
        (Owned (n % 4096) (X - BitVec.ofNat 64 n) ⋆ F)) →
      s2.regs = { s1.regs with rsp := .ofBitVec (X - BitVec.ofNat 64 n) } →
      s2.zmms = s1.zmms → s2.df = s1.df → s2.fsBase = s1.fsBase → s2.gsBase = s1.gsBase →
      s2.dmem = s1.dmem →
      s2.regs = { s.regs with rsp := .ofBitVec (X - BitVec.ofNat 64 n) } ∧
        s2.zmms = s.zmms ∧ s2.df = s.df ∧ s2.fsBase = s.fsBase ∧ s2.gsBase = s.gsBase ∧
        (s2.dmem =⋆ Owned n (X - BitVec.ofNat 64 n) ⋆ F) := by
    intro s1 s2 hr1 hz1 hd1 hf1 hg1 hm1 hr2 hz2 hd2 hf2 hg2 hm2
    refine ⟨by rw [hr2, hr1], hz2.trans hz1, hd2.trans hd1, hf2.trans hf1, hg2.trans hg1, ?_⟩
    rw [hm2, hsplit]
    ecancel
  by_cases h0 : n % 4096 = 0
  · refine @FragmentSpec.of_eq X86Asm.machine _ [] (ite_eq_left h0) _ _ ?_ (layoutRight l)
    intro l2
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l2) _) (fun _ h => h) ?_
    rintro s1 s2 ⟨hr1, hz1, hd1, hf1, hg1, hm1⟩ h12
    refine hfin s1 s2 hr1 hz1 hd1 hf1 hg1 hm1 ?_ (by rw [h12]) (by rw [h12]) (by rw [h12])
      (by rw [h12]) (by rw [h12])
    have e : X - BitVec.ofNat 64 (4096 * (n / 4096)) = X - BitVec.ofNat 64 n := by
      rw [show 4096 * (n / 4096) = n by omega]
    rw [h12, hr1, e]
  · refine @FragmentSpec.of_eq X86Asm.machine _ (subRsp (n % 4096)) (ite_eq_right h0) _ _ ?_ (layoutRight l)
    intro l2
    refine FragmentSpec.weaken (M := X86Asm.machine) (@subRsp_spec (n % 4096) l2
      (X - BitVec.ofNat 64 (4096 * (n / 4096)))) (fun s1 h => by rw [h.1]) ?_
    rintro s1 s2 ⟨hr1, hz1, hd1, hf1, hg1, hm1⟩ ⟨hr2, hz2, hd2, hf2, hg2, hm2⟩
    refine hfin s1 s2 hr1 hz1 hd1 hf1 hg1 hm1 ?_ hz2 hd2 hf2 hg2 hm2
    rw [hr2, hX]

/-- The allocation (no realignment): `%rsp` moves down by `frameSize` when the frame allocates.
A frame below a page is one `subq`; a larger one is probed page by page (`probedAlloc_spec`),
and the probes keep the memory assertion on the slot area. -/
theorem allocProg_spec (cfg : FrameConfig) (h : cfg.realign = false) (X : BitVec 64)
    (F : Mem 64 → Prop) (hn : cfg.frameSize < 2 ^ 64) :
    ∀ [WellFormedLayout (cfg.realignProg ++ cfg.allocProg)],
    FragmentSpec (cfg.realignProg ++ cfg.allocProg)
      (fun s => s.regs.rsp.toBitVec = X ∧
        (s.dmem =⋆ Owned cfg.frameSize (X - .ofNat 64 cfg.frameSize) ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := UInt64.ofBitVec (if cfg.allocates then
          X - .ofNat 64 cfg.frameSize else X) } ∧
        s'.zmms = s.zmms ∧ (cfg.allocates = false → s'.status = s.status) ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Owned cfg.frameSize (X - .ofNat 64 cfg.frameSize) ⋆ F)) := by
  cases ha : cfg.allocates
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := []) (by simp [FrameConfig.allocProg, FrameConfig.realignProg, ha, h]) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨hX, hm⟩ rfl
    refine ⟨?_, rfl, fun _ => rfl, rfl, rfl, rfl, hm⟩
    subst hX; simp
  · by_cases hlt : cfg.frameSize < probeInterval
    · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := subRsp cfg.frameSize)
        (by simp [FrameConfig.allocProg, FrameConfig.realignProg, ha, h, hlt]) ?_
      intro l
      refine FragmentSpec.weaken (M := X86Asm.machine) (subRsp_spec cfg.frameSize X) (fun _ h => h.1) ?_
      rintro s s' ⟨-, hm⟩ ⟨hr, hz, hd, hf, hg, hm'⟩
      exact ⟨hr, hz, fun h => absurd h (by simp), hd, hf, hg, by rw [hm']; exact hm⟩
    · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := probedAlloc cfg.frameSize)
        (by simp [FrameConfig.allocProg, FrameConfig.realignProg, ha, h, hlt]) ?_
      intro l
      refine FragmentSpec.weaken (M := X86Asm.machine) (probedAlloc_spec cfg.frameSize X F hn) (fun _ h => h) ?_
      rintro s s' - ⟨hr, hz, hd, hf, hg, hm⟩
      exact ⟨hr, hz, fun h => absurd h (by simp), hd, hf, hg, hm⟩

theorem deallocProg_spec (cfg : FrameConfig) (h : cfg.static = true) (X : BitVec 64) :
    ∀ [WellFormedLayout cfg.deallocProg],
    FragmentSpec cfg.deallocProg (fun s => s.regs.rsp.toBitVec = X)
      (fun s s' => s'.regs = { s.regs with rsp := UInt64.ofBitVec (if cfg.allocates then
          X + .ofNat 64 cfg.frameSize else X) } ∧
        s'.zmms = s.zmms ∧ (cfg.allocates = false → s'.status = s.status) ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  simp only [FrameConfig.static, Bool.and_eq_true, Bool.not_eq_true'] at h
  cases ha : cfg.allocates
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := []) (by simp [FrameConfig.deallocProg, ha, h]) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' hX rfl
    refine ⟨?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
    subst hX; simp
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := addRsp cfg.frameSize)
      (by simp [FrameConfig.deallocProg, ha, h]) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (addRsp_spec cfg.frameSize X) (fun _ h => h) ?_
    rintro s s' - ⟨hr, hz, hd, hf, hg, hm⟩
    exact ⟨hr, hz, fun h => absurd h (by simp), hd, hf, hg, hm⟩

theorem fpRestoreProg_spec (cfg : FrameConfig) (E : BitVec 64) (vals : Reg64s)
    (F : Mem 64 → Prop) :
    ∀ [WellFormedLayout cfg.fpRestoreProg], FragmentSpec cfg.fpRestoreProg
      (fun s => s.regs.rsp.toBitVec = E - .ofNat 64 (8 * cfg.fpSaves) ∧
        (s.dmem =⋆ SaveArea cfg.fpList vals E ⋆ F))
      (fun s s' => s'.regs = (if cfg.fp then
          CalleeSaved.rbp.set { s.regs with rsp := .ofBitVec E } vals.rbp else s.regs) ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  cases hfp : cfg.fp
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := []) (by simp [FrameConfig.fpRestoreProg, hfp]) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' - rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine FragmentSpec.of_eq (M := X86Asm.machine) (q := popInstr .rbp) (by simp [FrameConfig.fpRestoreProg, hfp]; rfl) ?_
    intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (pop_spec .rbp (E - 8) vals.rbp F) ?_ ?_
    · rintro s ⟨hA, hm⟩
      refine ⟨by simpa [FrameConfig.fpSaves, hfp] using hA, ?_⟩
      simp only [FrameConfig.fpList, hfp, ↓reduceIte, SaveArea, sep_emp] at hm
      exact hm
    · rintro s s' - ⟨hr, hz, hs, hd, hf, hg, hm⟩
      refine ⟨?_, hz, hs, hd, hf, hg, hm⟩
      rw [hr]; simp only [↓reduceIte, BitVec.sub_add_cancel]

/-! ## The frame invariant -/

/-- **The frame invariant**, between the prologue and the epilogue, of a procedure entered in
state `t` with `SysV.Call (cfg.frameBytes + e) R ra t`. With `E` the entry `%rsp` (pointing at
the return address) and `B = E - frameBytes` the slot area base:
* `E ≡ 8 (mod 16)`;
* `%rsp` is `cfg.bodyRsp E` (`B`, or `E - 8 * saves` in the red zone);
* with a frame pointer, `%rbp = E - 8`;
* the callee-saved registers the prologue did not save are as on entry, and DF is clear;
* memory: the return address at `E`, the saved registers (their entry values) below it, then
  `frameSize` bytes of slots at `B`, the `e` bytes below `B` for callees, and the rest `R`. -/
def FrameInv (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.rsp.toBitVec = cfg.bodyRsp t.regs.rsp.toBitVec ∧
  (cfg.fp = true → s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 8) ∧
  (∀ q, q ∉ cfg.saveList → q.get s.regs = q.get t.regs) ∧
  s.df = false ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆
    Owned cfg.frameSize (t.regs.rsp.toBitVec - .ofNat 64 cfg.frameBytes) ⋆
    Reserve e (t.regs.rsp.toBitVec - .ofNat 64 cfg.frameBytes) ⋆ R)

/-- **Calls are aligned.** In a non-leaf function, `%rsp` is 16-byte aligned in the body (so at
every call site, outgoing arguments being at `%rsp`). -/
theorem FrameInv.rsp_aligned {cfg : FrameConfig} {e R ra t s} (h : FrameInv cfg e R ra t s)
    (hre : cfg.realign = false) (hleaf : cfg.leaf = false) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  obtain ⟨hE, hsp, -⟩ := h
  have hrz : cfg.useRedZone = false := by simp [FrameConfig.useRedZone, hleaf]
  have hfa := cfg.frame_aligned hrz hre (.inl hleaf)
  rw [hsp, FrameConfig.bodyRsp, hrz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h16 : (2 : Nat) ^ 64 % 16 = 0 := by decide
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## Calls from the body

Every call to a System V procedure must establish the callee's `SysV.Call`, which includes
`EntryAligned` (`%rsp ≡ 8 mod 16` after the `call` pushes the return address). These two
lemmas are the call rule for a body in the frame invariant: `FrameInv.call_entry` gives the
callee's `SysV.Call` (alignment included) for the state just after `call`, with the frame
itself as the callee's untouched rest of memory, and `FrameInv.of_ret` re-establishes the frame
invariant from the callee's `SysV.Ret`. -/

/-- The frame's memory above the callees' reservation: what a callee must leave alone. -/
abbrev FrameMem (cfg : FrameConfig) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) :
    Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆
    (Owned cfg.frameSize (t.regs.rsp.toBitVec - .ofNat 64 cfg.frameBytes) ⋆ R))

/-- The callees' reservation, split at the return-address slot of a call. -/
theorem reserve_call (e : Nat) (B : BitVec 64) (he : 8 ≤ e) (he' : e < 2 ^ 64) :
    Reserve e B = Owned 8 (B - 8) ⋆ Reserve (e - 8) (B - 8) := by
  rw [Reserve, Reserve, show e = (e - 8) + 8 by omega, Owned.split (e - 8) 8 _ (by omega),
    sep_comm]
  have h1 : B - BitVec.ofNat 64 (e - 8 + 8) + BitVec.ofNat 64 (e - 8) = B - 8 := by
    simp only [BitVec.ofNat_add]; grind
  have h2 : B - BitVec.ofNat 64 (e - 8 + 8) = B - 8 - BitVec.ofNat 64 (e - 8) := by
    simp only [BitVec.ofNat_add]; grind
  rw [h1, h2, show e - 8 + 8 - 8 = e - 8 by omega]

theorem FrameInv.rsp_eq {cfg : FrameConfig} {e R ra t s} (h : FrameInv cfg e R ra t s)
    (hleaf : cfg.leaf = false) :
    s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - .ofNat 64 cfg.frameBytes := by
  have hrz : cfg.useRedZone = false := by simp [FrameConfig.useRedZone, hleaf]
  rw [h.2.1, FrameConfig.bodyRsp, hrz]; rfl

/-- **The call rule, entry.** In a non-leaf static frame, the state just after a `call` from
a frame-invariant state (`%rsp` down 8, the return address `ra'` stored there, DF unchanged)
satisfies the callee's `SysV.Call (e - 8)`: in particular it is `EntryAligned`. -/
theorem FrameInv.call_entry {cfg : FrameConfig} {e R ra t s} (h : FrameInv cfg e R ra t s)
    (hst : cfg.static = true) (hleaf : cfg.leaf = false) (he : 8 ≤ e) (he' : e < 2 ^ 64)
    (ra' : Int64) (s' : MachineData)
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8) (hdf : s'.df = s.df)
    (hmem : ∀ F : Mem 64 → Prop, (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ F) →
      (s'.dmem =⋆ RetCell ra' (s.regs.rsp.toBitVec - 8) ⋆ F)) :
    SysV.Call (e - 8) (FrameMem cfg R ra t) ra' s' := by
  have hre : cfg.realign = false := by
    simp only [FrameConfig.static, Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1.2
  have hal := h.rsp_aligned hre hleaf
  have hB := h.rsp_eq hleaf
  obtain ⟨-, -, -, -, hdf0, hm⟩ := h
  refine ⟨?_, by rw [hdf, hdf0], ?_⟩
  · show s'.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp, BitVec.toNat_sub]
    have h16 : (2 : Nat) ^ 64 % 16 = 0 := by decide
    have : (8 : BitVec 64).toNat = 8 := rfl
    omega
  · rw [hrsp]
    refine hmem _ ?_
    rw [reserve_call e _ he he'] at hm
    simp only [FrameMem]
    rw [hB]
    ecancel

/-- **The call rule, return.** After the callee returns (`SysV.Ret`, from the state just after
the `call`, which left the callee-saved registers as they were), the frame invariant holds
again, with the callee's update `R'` of the rest of memory. -/
theorem FrameInv.of_ret {cfg : FrameConfig} {e R R' ra t s s' s''} {ra' : Int64}
    (h : FrameInv cfg e R ra t s) (hleaf : cfg.leaf = false) (he : 8 ≤ e) (he' : e < 2 ^ 64)
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8)
    (hregs : ∀ q : CalleeSaved, q.get s'.regs = q.get s.regs)
    (hret : SysV.Ret (e - 8) (FrameMem cfg R' ra t) ra' s' s'') :
    FrameInv cfg e R' ra t s'' := by
  have hB := h.rsp_eq hleaf
  obtain ⟨hE, hsp, hfp, hq, -, -⟩ := h
  obtain ⟨hrsp'', hdf'', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm⟩ := hret
  have hget : ∀ q : CalleeSaved, q.get s''.regs = q.get s.regs := by
    intro q; rw [← hregs q]; cases q
    · exact hbx
    · exact hbp
    · exact h12
    · exact h13
    · exact h14
    · exact h15
  have hrsp_eq : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by
    rw [hrsp'', hrsp, BitVec.sub_add_cancel]
  refine ⟨hE, hrsp_eq.trans hsp, fun hf => ?_, fun q hq' => (hget q).trans (hq q hq'), hdf'', ?_⟩
  · have := congrArg UInt64.toBitVec (hget .rbp)
    simp only [CalleeSaved.get] at this
    rw [this]; exact hfp hf
  · rw [hrsp, hB] at hm
    rw [reserve_call e _ he he']
    simp only [FrameMem] at hm
    ecancel

/-! ## Live slots across calls

`FrameInv` describes the slot area only as `Owned` bytes, so a callee given the frame as its
untouched rest of memory gives back no facts about what the slots hold. `FrameInvS` is the frame
invariant with a caller-chosen separation predicate `S` for the slot area in place of `Owned`:
for example `Owned k B ⋆ L`, where the first `k` bytes are the writable outgoing-argument area
and `L` describes the live spills and locals above it. The call rule (`FrameInvS.call_entry`,
`FrameInvS.of_ret`) hands `S` to the callee as part of the memory it must leave alone, so a
callee whose contract preserves the rest of memory preserves `L`. `FrameInv` is the instance
`S = Owned frameSize B` (`frameInv_eq`), and `FrameInvS.toFrameInv` forgets the contents. -/

/-- The slot area base, `E - frameBytes`, for the entry state `t`. -/
abbrev slotBase (cfg : FrameConfig) (t : MachineData) : BitVec 64 :=
  t.regs.rsp.toBitVec - .ofNat 64 cfg.frameBytes

/-- `FrameInv` with the separation predicate `S` for the slot area. -/
def FrameInvS (cfg : FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.rsp.toBitVec = cfg.bodyRsp t.regs.rsp.toBitVec ∧
  (cfg.fp = true → s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 8) ∧
  (∀ q, q ∉ cfg.saveList → q.get s.regs = q.get t.regs) ∧
  s.df = false ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆
    S ⋆ Reserve e (slotBase cfg t) ⋆ R)

theorem frameInv_eq (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) :
    FrameInv cfg e R ra t s = FrameInvS cfg e (Owned cfg.frameSize (slotBase cfg t)) R ra t s :=
  rfl

/-- Forget the slot contents. -/
theorem FrameInvS.toFrameInv {cfg : FrameConfig} {e S R ra t s}
    (h : FrameInvS cfg e S R ra t s)
    (hS : ∀ m, S m → Owned cfg.frameSize (slotBase cfg t) m) : FrameInv cfg e R ra t s := by
  obtain ⟨h1, h2, h3, h4, h5, hm⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h) hS h) (fun _ h => h) h)
    (fun _ h => h) hm

theorem FrameInvS.of_frameInv {cfg : FrameConfig} {e R ra t s} (h : FrameInv cfg e R ra t s) :
    FrameInvS cfg e (Owned cfg.frameSize (slotBase cfg t)) R ra t s := h

theorem FrameInvS.rsp_aligned {cfg : FrameConfig} {e S R ra t s} (h : FrameInvS cfg e S R ra t s)
    (hre : cfg.realign = false) (hleaf : cfg.leaf = false) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  obtain ⟨hE, hsp, -⟩ := h
  have hrz : cfg.useRedZone = false := by simp [FrameConfig.useRedZone, hleaf]
  have hfa := cfg.frame_aligned hrz hre (.inl hleaf)
  rw [hsp, FrameConfig.bodyRsp, hrz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h16 : (2 : Nat) ^ 64 % 16 = 0 := by decide
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's memory above the callees' reservation, with the slot area described by `S`. -/
abbrev FrameMemS (cfg : FrameConfig) (S R : Mem 64 → Prop) (ra : Int64) (t : MachineData) :
    Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆ (S ⋆ R))

/-- **The call rule, entry**, with live slots: the callee's `SysV.Call (e - 8)` has the frame,
slots `S` included, as its rest of memory. -/
theorem FrameInvS.call_entry {cfg : FrameConfig} {e S R ra t s} (h : FrameInvS cfg e S R ra t s)
    (hst : cfg.static = true) (hleaf : cfg.leaf = false) (he : 8 ≤ e) (he' : e < 2 ^ 64)
    (ra' : Int64) (s' : MachineData)
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8) (hdf : s'.df = s.df)
    (hmem : ∀ F : Mem 64 → Prop, (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ F) →
      (s'.dmem =⋆ RetCell ra' (s.regs.rsp.toBitVec - 8) ⋆ F)) :
    SysV.Call (e - 8) (FrameMemS cfg S R ra t) ra' s' := by
  have hre : cfg.realign = false := by
    simp only [FrameConfig.static, Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1.2
  have hal := h.rsp_aligned hre hleaf
  have hB : s.regs.rsp.toBitVec = slotBase cfg t := by
    have hrz : cfg.useRedZone = false := by simp [FrameConfig.useRedZone, hleaf]
    rw [h.2.1, FrameConfig.bodyRsp, hrz]; rfl
  obtain ⟨-, -, -, -, hdf0, hm⟩ := h
  refine ⟨?_, by rw [hdf, hdf0], ?_⟩
  · show s'.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp, BitVec.toNat_sub]
    have h16 : (2 : Nat) ^ 64 % 16 = 0 := by decide
    have : (8 : BitVec 64).toNat = 8 := rfl
    omega
  · rw [hrsp]
    refine hmem _ ?_
    rw [reserve_call e _ he he'] at hm
    simp only [FrameMemS]
    rw [hB]
    ecancel

/-- **The call rule, return**, with live slots: from the callee's `SysV.Ret` with the frame
(slots now described by `S'`) as its rest of memory, `FrameInvS cfg e S' R'` holds again. -/
theorem FrameInvS.of_ret {cfg : FrameConfig} {e S S' R R' ra t s s' s''} {ra' : Int64}
    (h : FrameInvS cfg e S R ra t s) (hleaf : cfg.leaf = false) (he : 8 ≤ e) (he' : e < 2 ^ 64)
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8)
    (hregs : ∀ q : CalleeSaved, q.get s'.regs = q.get s.regs)
    (hret : SysV.Ret (e - 8) (FrameMemS cfg S' R' ra t) ra' s' s'') :
    FrameInvS cfg e S' R' ra t s'' := by
  have hB : s.regs.rsp.toBitVec = slotBase cfg t := by
    have hrz : cfg.useRedZone = false := by simp [FrameConfig.useRedZone, hleaf]
    rw [h.2.1, FrameConfig.bodyRsp, hrz]; rfl
  obtain ⟨hE, hsp, hfp, hq, -, -⟩ := h
  obtain ⟨hrsp'', hdf'', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm⟩ := hret
  have hget : ∀ q : CalleeSaved, q.get s''.regs = q.get s.regs := by
    intro q; rw [← hregs q]; cases q
    · exact hbx
    · exact hbp
    · exact h12
    · exact h13
    · exact h14
    · exact h15
  have hrsp_eq : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by
    rw [hrsp'', hrsp, BitVec.sub_add_cancel]
  refine ⟨hE, hrsp_eq.trans hsp, fun hf => ?_, fun q hq' => (hget q).trans (hq q hq'), hdf'', ?_⟩
  · have := congrArg UInt64.toBitVec (hget .rbp)
    simp only [CalleeSaved.get] at this
    rw [this]; exact hfp hf
  · rw [hrsp, hB] at hm
    rw [reserve_call e _ he he']
    simp only [FrameMemS] at hm
    ecancel

/-- The state just before the final `ret`: `%rsp` back at the return address, every
callee-saved register as on entry, DF clear, and the caller's reservation handed back. -/
def AfterLeave (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧
  (∀ q : CalleeSaved, q.get s.regs = q.get t.regs) ∧
  s.df = false ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
    (Reserve (cfg.frameBytes + e) t.regs.rsp.toBitVec ⋆ R))

theorem rsp_after_alloc (cfg : FrameConfig) (E : BitVec 64) :
    (if cfg.allocates then E - .ofNat 64 (8 * cfg.fpSaves) - .ofNat 64 (8 * cfg.pushes.length) -
        .ofNat 64 cfg.frameSize
      else E - .ofNat 64 (8 * cfg.fpSaves) - .ofNat 64 (8 * cfg.pushes.length)) =
      cfg.bodyRsp E := by
  have hs := cfg.saves_eq
  have e1 : E - .ofNat 64 (8 * cfg.fpSaves) - .ofNat 64 (8 * cfg.pushes.length) =
      E - .ofNat 64 (8 * cfg.saves) := by
    rw [hs, Nat.mul_add]; simp only [BitVec.ofNat_add]; grind
  rw [e1, FrameConfig.bodyRsp, FrameConfig.frameBytes]
  unfold FrameConfig.allocates
  cases hr : cfg.useRedZone
  · by_cases hN : cfg.frameSize = 0
    · simp [hN]
    · have : (cfg.frameSize != 0) = true := by simpa using hN
      simp only [Bool.not_false, this, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
      simp only [BitVec.ofNat_add]; grind
  · simp

theorem get_fp_update (q : CalleeSaved) (regs : Reg64s) (x y : UInt64) (hq : q ≠ .rbp) :
    q.get { regs with rsp := x, rbp := y } = q.get regs := by
  cases q <;> first | rfl | exact absurd rfl hq

theorem OthersEq.fp (a : Reg64s) (x y : UInt64) : OthersEq a { a with rsp := x, rbp := y } := by
  simp [OthersEq]

theorem usedLabels_fpProg (cfg : FrameConfig) : cfg.fpProg.usedLabels = [] := by
  unfold FrameConfig.fpProg; split <;> rfl
theorem usedLabels_probedAlloc (n : Nat) : (probedAlloc n).usedLabels = [] := by
  have : ∀ k, _root_.Program.usedLabels (List.replicate k probeStep).flatten = [] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, usedLabels_append, ih]; rfl
  rw [probedAlloc, usedLabels_append, this]; split <;> rfl
theorem usedLabels_allocProg (cfg : FrameConfig) :
    (cfg.realignProg ++ cfg.allocProg).usedLabels = [] := by
  rw [usedLabels_append]
  unfold FrameConfig.allocProg FrameConfig.realignProg
  split <;> split <;> (try split) <;> (try rw [usedLabels_probedAlloc]) <;> rfl
theorem usedLabels_deallocProg (cfg : FrameConfig) : cfg.deallocProg.usedLabels = [] := by
  unfold FrameConfig.deallocProg; split
  · rfl
  · split <;> rfl
theorem usedLabels_fpRestoreProg (cfg : FrameConfig) : cfg.fpRestoreProg.usedLabels = [] := by
  unfold FrameConfig.fpRestoreProg; split <;> rfl
theorem usedLabels_enterProg (cfg : FrameConfig) : cfg.enterProg.usedLabels = [] := by
  rw [FrameConfig.enterProg, usedLabels_append, usedLabels_append, usedLabels_fpProg,
    usedLabels_pushesProg, usedLabels_allocProg]; rfl
theorem usedLabels_leaveProg (cfg : FrameConfig) : cfg.leaveProg.usedLabels = [] := by
  rw [FrameConfig.leaveProg, usedLabels_append, usedLabels_append, usedLabels_deallocProg,
    usedLabels_popsProg, usedLabels_fpRestoreProg]; rfl

/-- **The prologue**: from `SysV.Call`, it establishes the frame invariant, changing only
`%rsp`, `%rbp` (with a frame pointer) and the flags (if it adjusts `%rsp`). It holds for every
configuration without realignment, static or dynamic, whatever the slot area's size (a page or
more is allocated page by page with probes, `probedAlloc_spec`). -/
theorem enter_spec_gen (cfg : FrameConfig) (hreal : cfg.realign = false)
    (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (hd : cfg.frameBytes + e < 2 ^ 64) :
    ∀ [WellFormedLayout cfg.enterProg],
    FragmentSpec cfg.enterProg (fun s => s = t ∧ SysV.Call (cfg.frameBytes + e) R ra s)
      (fun s s' => FrameInv cfg e R ra t s' ∧ cfg.enterClobbers.Agree s s') := by
  intro l
  have hs := cfg.saves_eq
  have hfb : cfg.frameBytes + e =
      8 * cfg.fpSaves + 8 * cfg.pushes.length + cfg.frameSize + e := by
    rw [FrameConfig.frameBytes, hs]; omega
  -- names for the addresses
  generalize hE : t.regs.rsp.toBitVec = E
  generalize ha : (8 * cfg.fpSaves) = a
  generalize hb : (8 * cfg.pushes.length) = b
  have hB : E - .ofNat 64 cfg.frameBytes =
      E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
    rw [FrameConfig.frameBytes, hs, ← ha, ← hb, Nat.mul_add]
    simp only [BitVec.ofNat_add]; grind
  change @FragmentSpec (cfg.fpProg ++ (pushesProg cfg.pushes ++ (cfg.realignProg ++ cfg.allocProg)))
    l _ _
  letI : WellFormedLayout (cfg.fpProg ++ (pushesProg cfg.pushes ++
    (cfg.realignProg ++ cfg.allocProg))) := l
  let F1 : Mem 64 → Prop := RetCell ra E ⋆ (Owned b (E - .ofNat 64 a - .ofNat 64 b) ⋆
    (Owned cfg.frameSize (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆
      (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R)))
  have h1 := @fpProg_spec cfg E F1 (layoutLeft l)
  rw [ha] at h1
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil (usedLabels_fpProg cfg))
    (closed_of_nil (by rw [usedLabels_append, usedLabels_pushesProg, usedLabels_allocProg]; rfl))
    (FragmentSpec.weaken (M := X86Asm.machine) h1 (P' := fun s => s = t ∧ SysV.Call (cfg.frameBytes + e) R ra s)
      ?_ (fun _ _ _ h => h)) ?_
  · rintro s ⟨rfl, -, -, hm⟩
    refine ⟨hE, ?_⟩
    rw [hE, hfb, reserve_split _ _ _ _ _ (by omega), ha, hb] at hm
    simp only [F1]
    ecancel
  rintro s ⟨rfl, hal, hdf, -⟩
  let F2 : Mem 64 → Prop := SaveArea cfg.fpList s.regs E ⋆ (RetCell ra E ⋆
    (Owned cfg.frameSize (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆
      (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R)))
  have h2 := @pushes_spec cfg.pushes (by omega) (E - .ofNat 64 a) F2
    (layoutLeft (layoutRight l))
  rw [hb] at h2
  refine FragmentSpec.seq (M := X86Asm.machine) (l := layoutRight l) (closed_of_nil (usedLabels_pushesProg _))
    (closed_of_nil (usedLabels_allocProg cfg)) (FragmentSpec.weaken (M := X86Asm.machine) h2 ?_ (fun _ _ _ h => h)) ?_
  · rintro s1 ⟨hr1, -, -, -, -, -, hm1⟩
    refine ⟨?_, ?_⟩
    · rw [hr1, ← ha, ← hE]; unfold FrameConfig.fpSaves; split <;> simp_all
    · simp only [F1, F2] at hm1 ⊢
      ecancel
  rintro s1 ⟨hr1, hz1, hs1, hd1, hf1, hg1, hm1⟩
  let F3 : Mem 64 → Prop := SaveArea cfg.pushes s1.regs (E - .ofNat 64 a) ⋆
    (SaveArea cfg.fpList s.regs E ⋆ (RetCell ra E ⋆
      (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R)))
  refine FragmentSpec.weaken (M := X86Asm.machine) (@allocProg_spec cfg hreal (E - .ofNat 64 a - .ofNat 64 b) F3
    (by omega) (layoutRight (layoutRight l))) ?_ ?_
  · rintro s2 ⟨hr2, -, -, -, -, -, hm2⟩
    refine ⟨by rw [hr2], ?_⟩
    simp only [F2, F3] at hm2 ⊢
    ecancel
  rintro s2 s3 ⟨hr2, hz2, hs2, hd2, hf2, hg2, hm2⟩ ⟨hr3, hz3, hs3, hd3, hf3, hg3, hm3⟩
  -- the callee-saved registers outside the frame pointer are as on entry
  have hq1 : ∀ q : CalleeSaved, (cfg.fp = true → q ≠ .rbp) → q.get s1.regs = q.get s.regs := by
    intro q hq
    rw [hr1]; split
    · exact get_fp_update q _ _ _ (hq ‹_›)
    · rfl
  have hq3 : ∀ q : CalleeSaved, q.get s3.regs = q.get s1.regs := by
    intro q; rw [hr3, get_rsp_update, hr2, get_rsp_update]
  have ho : OthersEq s.regs s3.regs := by
    rw [hr3]
    refine OthersEq.trans ?_ (OthersEq.rsp _ _)
    rw [hr2]
    refine OthersEq.trans ?_ (OthersEq.rsp _ _)
    rw [hr1]; split
    · exact OthersEq.fp _ _ _
    · exact OthersEq.refl _
  refine ⟨⟨hal, ?_, ?_, ?_, hd3.trans (hd2.trans (hd1.trans hdf)), ?_⟩, ?_⟩
  · -- %rsp
    rw [hr3, hE, ← rsp_after_alloc, ha, hb]
  · -- %rbp
    intro hfp
    rw [hr3, hr2, hr1, hE]; simp [hfp]
  · -- unsaved registers
    intro q hq
    rw [hq3, hq1 q fun hfp h => hq (by simp [FrameConfig.saveList, FrameConfig.fpList, hfp, h])]
  · -- memory
    rw [hE]
    simp only [F3] at hm3
    rw [SaveArea.congr (b := s.regs) (fun q hq => hq1 q fun hfp h =>
      cfg.rbp_not_mem_pushes hfp (h ▸ hq))] at hm3
    rw [FrameConfig.saveList, SaveArea.append, cfg.fpList_length, ha, hB]
    ecancel
  · -- clobbers
    refine ⟨fun r hr => ?_, fun v _ => by rw [hz3, hz2, hz1], fun hfl => ?_,
      fun _ => hd3.trans (hd2.trans hd1), hf3.trans (hf2.trans hf1), hg3.trans (hg2.trans hg1)⟩
    · refine get64_eq ho r (fun h => hr (h ▸ List.mem_cons_self)) fun q hqr => ?_
      rw [hq3, hq1 q fun hfp h => hr (by simp [FrameConfig.enterClobbers, hfp, ← hqr, h,
        CalleeSaved.reg64])]
    · simp only [FrameConfig.enterClobbers, Bool.or_eq_false_iff] at hfl
      rw [hs3 hfl.1, hs2, hs1]

/-- `enter_spec_gen` for a static configuration. -/
theorem enter_spec (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (hd : cfg.frameBytes + e < 2 ^ 64) :
    ∀ [WellFormedLayout cfg.enterProg],
    FragmentSpec cfg.enterProg (fun s => s = t ∧ SysV.Call (cfg.frameBytes + e) R ra s)
      (fun s s' => FrameInv cfg e R ra t s' ∧ cfg.enterClobbers.Agree s s') :=
  enter_spec_gen cfg (by
    simp only [FrameConfig.static, Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1.2)
    e R ra t hd

theorem rsp_after_dealloc (cfg : FrameConfig) (E : BitVec 64) :
    (if cfg.allocates then cfg.bodyRsp E + .ofNat 64 cfg.frameSize else cfg.bodyRsp E) =
      E - .ofNat 64 (8 * cfg.fpSaves) - .ofNat 64 (8 * cfg.pushes.length) := by
  rw [← rsp_after_alloc]
  cases cfg.allocates
  · simp
  · simp only [↓reduceIte]; grind

/-- **The epilogue** (before `ret`): from the frame invariant, it restores every callee-saved
register and `%rsp`, and hands the reservation back. It changes only `%rsp`, the restored
registers and (if it adds to `%rsp`) the flags. -/
theorem leave_spec (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (hd : cfg.frameBytes + e < 2 ^ 64) :
    ∀ [WellFormedLayout cfg.leaveProg],
    FragmentSpec cfg.leaveProg (FrameInv cfg e R ra t)
      (fun s s' => AfterLeave cfg e R ra t s' ∧ cfg.leaveClobbers.Agree s s') := by
  intro l
  have hs := cfg.saves_eq
  have hstatic := hst
  simp only [FrameConfig.static, Bool.and_eq_true, Bool.not_eq_true'] at hstatic
  have hpb : 8 * cfg.pushes.length ≤ cfg.frameBytes := by rw [FrameConfig.frameBytes, hs]; omega
  generalize hE : t.regs.rsp.toBitVec = E
  generalize ha : (8 * cfg.fpSaves) = a
  generalize hb : (8 * cfg.pushes.length) = b
  have hB : E - .ofNat 64 cfg.frameBytes =
      E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
    rw [FrameConfig.frameBytes, hs, ← ha, ← hb, Nat.mul_add]
    simp only [BitVec.ofNat_add]; grind
  change @FragmentSpec (cfg.deallocProg ++ (popsProg cfg.pushes ++ cfg.fpRestoreProg)) l _ _
  letI : WellFormedLayout (cfg.deallocProg ++ (popsProg cfg.pushes ++ cfg.fpRestoreProg)) := l
  have h1 := @deallocProg_spec cfg hst (cfg.bodyRsp E) (layoutLeft l)
  rw [rsp_after_dealloc, ha, hb] at h1
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil (usedLabels_deallocProg cfg))
    (closed_of_nil (by rw [usedLabels_append, usedLabels_popsProg, usedLabels_fpRestoreProg]; rfl))
    (FragmentSpec.weaken (M := X86Asm.machine) h1 (P' := FrameInv cfg e R ra t) ?_ (fun _ _ _ h => h)) ?_
  · rintro s ⟨-, hsp, -⟩
    rw [hsp, hE]
  rintro s0 ⟨hal, hsp0, hbp0, hq0, hdf0, hm0⟩
  rw [hE] at hm0
  rw [FrameConfig.saveList, SaveArea.append, cfg.fpList_length, ha, hB] at hm0
  have h2 := @pops_spec cfg.pushes (by omega) t.regs (E - .ofNat 64 a)
    (SaveArea cfg.fpList t.regs E ⋆ (RetCell ra E ⋆
      (Owned cfg.frameSize (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆
        (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R))))
    (layoutLeft (layoutRight l))
  rw [hb] at h2
  refine FragmentSpec.seq (M := X86Asm.machine) (l := layoutRight l) (closed_of_nil (usedLabels_popsProg _))
    (closed_of_nil (usedLabels_fpRestoreProg cfg)) (FragmentSpec.weaken (M := X86Asm.machine) h2 ?_ (fun _ _ _ h => h)) ?_
  · rintro s1 ⟨hr1, -, -, -, -, -, hm1⟩
    refine ⟨by rw [hr1], ?_⟩
    rw [hm1]; ecancel
  rintro s1 ⟨hr1, hz1, hs1, hd1, hf1, hg1, hm1⟩
  have h3 := @fpRestoreProg_spec cfg E t.regs
    (SaveArea cfg.pushes t.regs (E - .ofNat 64 a) ⋆ (RetCell ra E ⋆
      (Owned cfg.frameSize (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆
        (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R))))
    (layoutRight (layoutRight l))
  rw [ha] at h3
  refine FragmentSpec.weaken (M := X86Asm.machine) h3 ?_ ?_
  · rintro s2 ⟨hr2, -, -, -, -, -, -, -, hm2⟩
    refine ⟨hr2, ?_⟩
    rw [hm2, hm1]; ecancel
  rintro s2 s3 ⟨hr2, ho2, hq2, hz2, hs2, hd2, hf2, hg2, hm2⟩ ⟨hr3, hz3, hs3, hd3, hf3, hg3, hm3⟩
  -- every callee-saved register is restored
  have hq1 : ∀ q : CalleeSaved, q.get s1.regs = q.get s0.regs := by
    intro q; rw [hr1, get_rsp_update]
  have hq3 : ∀ q : CalleeSaved, q.get s3.regs =
      if cfg.fp = true ∧ q = .rbp then q.get t.regs else q.get s2.regs := by
    intro q; rw [hr3]
    by_cases hfp : cfg.fp = true
    · simp only [hfp, ↓reduceIte, true_and, get_set]
      split
      · subst_vars; rfl
      · exact get_rsp_update _ _ _
    · simp [hfp]
  have hsaved : ∀ q : CalleeSaved, q.get s3.regs = q.get t.regs := by
    intro q
    rw [hq3]; split
    · rfl
    · rw [hq2]; split
      · rfl
      · rw [hq1, hq0]
        simp only [FrameConfig.saveList, FrameConfig.fpList, List.mem_append, not_or]
        refine ⟨?_, ‹_›⟩
        split
        · simp_all
        · simp
  have hunch : ∀ q : CalleeSaved, q ∉ cfg.pushes → (cfg.fp = true → q ≠ .rbp) →
      q.get s3.regs = q.get s0.regs := by
    intro q hq hfq
    rw [hq3]
    simp only [show ¬(cfg.fp = true ∧ q = .rbp) from fun h => hfq h.1 h.2, ↓reduceIte]
    rw [hq2]
    simp only [hq, ↓reduceIte, hq1]
  have ho : OthersEq s0.regs s3.regs := by
    refine (OthersEq.trans ?_ ho2).trans ?_
    · rw [hr1]; exact OthersEq.rsp _ _
    · rw [hr3]; split
      · exact (OthersEq.rsp _ _).trans (OthersEq.set _ _ _)
      · exact OthersEq.refl _
  have hrsp3 : s3.regs.rsp.toBitVec = E := by
    rw [hr3]; split
    · rw [rsp_set]
    · rename_i hfp
      rw [hr2, ← ha]
      simp [FrameConfig.fpSaves, hfp]
  refine ⟨⟨by rw [hrsp3, hE], hsaved, by rw [hd3, hd2, hd1, hdf0], ?_⟩, ?_⟩
  · -- memory
    rw [hm3, hm2, hm1, hE]
    have hsa := SaveArea.owned cfg.saveList t.regs
      (by rw [cfg.saveList_length]; rw [FrameConfig.frameBytes] at hd; omega) E
    rw [FrameConfig.saveList, SaveArea.append, cfg.fpList_length, ha] at hsa
    have hm0' := hsa _ _ (by
      refine cast (congrFun ?_ _) hm0
      ecancel)
    rw [← FrameConfig.saveList, cfg.saveList_length] at hm0'
    have hfb : cfg.frameBytes + e = 8 * cfg.saves + cfg.frameSize + 0 + e := by
      rw [FrameConfig.frameBytes]; omega
    rw [hfb, reserve_split _ _ _ _ _ (by omega), Owned.zero, emp_sep]
    have hB' : E - .ofNat 64 (8 * cfg.saves) - .ofNat 64 cfg.frameSize - .ofNat 64 0 =
        E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
      rw [← hB, FrameConfig.frameBytes]; simp only [BitVec.ofNat_add]; grind
    have hB'' : E - .ofNat 64 (8 * cfg.saves) - .ofNat 64 cfg.frameSize =
        E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
      rw [← hB, FrameConfig.frameBytes]; simp only [BitVec.ofNat_add]; grind
    rw [hB', hB'']
    refine cast (congrFun ?_ _) hm0'
    ecancel
  · -- clobbers
    refine ⟨fun r hr => ?_, fun v _ => by rw [hz3, hz2, hz1], fun hfl => ?_,
      fun _ => hd3.trans (hd2.trans hd1), hf3.trans (hf2.trans hf1), hg3.trans (hg2.trans hg1)⟩
    · refine get64_eq ho r (fun h => hr (h ▸ List.mem_cons_self)) fun q hqr => ?_
      refine hunch q (fun hq => hr ?_) (fun hfp h => hr ?_)
      · simp only [FrameConfig.leaveClobbers, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_map]
        exact .inr (.inr ⟨q, hq, hqr⟩)
      · simp [FrameConfig.leaveClobbers, hfp, ← hqr, h, CalleeSaved.reg64]
    · have : cfg.allocates = false := by
        simpa [FrameConfig.leaveClobbers, hstatic.1, hstatic.2] using hfl
      rw [hs3, hs2, hs1 this]

/-! ## The whole procedure -/

/-- A procedure: prologue, body, epilogue, `ret`. -/
def fnProg (cfg : FrameConfig) (body : _root_.Program) : _root_.Program :=
  cfg.enterProg ++ (body ++ (cfg.leaveProg ++ retInstr))

theorem Clobbers.agree_union_self {c : Clobbers} {s s' : MachineData}
    (h : (c ∪ c).Agree s s') : c.Agree s s' :=
  Clobbers.Agree.mono (a := c ∪ c)
    ⟨fun r hr => by simpa using hr, fun v hv => by simpa using hv, fun h => by simpa using h,
      fun h => by simpa using h⟩ h

/-- **Prologue, body and epilogue compose into a System V procedure.** For every static frame
configuration (any slots, any set of callee-saved registers, with or without a frame pointer,
in the red zone or not) and every label-closed body that takes the frame invariant back to the
frame invariant (with the rest of memory changed from `R` to `R'`) and establishes `Q`, the
procedure goes from `SysV.Call` to `SysV.Ret` with `Q` holding on return. `Q` must read only
state (`d`) the epilogue does not clobber, typically the result registers. The body sees the
arguments as on entry (`enterClobbers.Agree t s`). `hbody` is needed only for the given entry
state `t` (so its proof may use whatever the caller knows about `t`, such as an argument
pointing to readable memory) and only at the layout the procedure's layout induces on the
body. -/
theorem function_correct (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (body : _root_.Program)
    (hlbl : body.usedLabels ⊆ Kraken.Program.labels body)
    [l : WellFormedLayout (fnProg cfg body)] (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (hdisj : d.disjoint cfg.leaveClobbers = true) (hQ : ReadsOnly d (Q t))
    (hbody : @FragmentSpec body (layoutLeft (layoutRight l))
        (fun s => FrameInv cfg e R ra t s ∧ cfg.enterClobbers.Agree t s)
        (fun _ s => FrameInv cfg e R' ra t s ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) R ra t) :
    Eventually (step1 (fnProg cfg body).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (fnProg cfg body).toExecutable.startAddr⟩ := by
  have hcl : (body ++ (cfg.leaveProg ++ retInstr)).usedLabels ⊆
      Kraken.Program.labels (body ++ (cfg.leaveProg ++ retInstr)) := by
    intro x hx
    rw [usedLabels_append, usedLabels_append, usedLabels_leaveProg] at hx
    simp only [List.nil_append, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
      exact .inl (hlbl hx)
    · cases hx
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := l) (closed_of_nil (usedLabels_enterProg cfg)) hcl
    (@enter_spec cfg hst e R ra t hd (layoutLeft l)) ⟨rfl, hcall⟩ ?_
  rintro s1 ⟨hinv1, hag1⟩
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := layoutRight l) hlbl
    (closed_of_nil (by rw [usedLabels_append, usedLabels_leaveProg]; rfl))
    hbody ⟨hinv1, hag1⟩ ?_
  rintro s2 ⟨hinv2, hq2⟩
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := layoutRight (layoutRight l))
    (closed_of_nil (usedLabels_leaveProg cfg)) (closed_of_nil rfl)
    (@leave_spec cfg hst e R' ra t hd (layoutLeft (layoutRight (layoutRight l)))) hinv2 ?_
  rintro s3 ⟨⟨hsp3, hsaved, hdf3, hm3⟩, hag3⟩
  refine eventually_weaken _ _ _ _ ?_
    (@ret_spec (layoutRight (layoutRight (layoutRight l))) _ ra _ s3 hsp3 hm3)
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

/-- The simplest instance: an empty body, for any static configuration. -/
theorem empty_function_correct (cfg : FrameConfig) (hst : cfg.static = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) [l : WellFormedLayout (fnProg cfg [])]
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call (cfg.frameBytes + e) R ra t) :
    Eventually (step1 (fnProg cfg []).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) R ra t st.data)
      ⟨t, (fnProg cfg []).toExecutable.startAddr⟩ := by
  refine eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩)
    (function_correct cfg hst e hd [] (fun _ h => by cases h) R R ra (fun _ _ => True) {} t
      rfl (fun _ _ _ h => h) ?_ hcall)
  refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := layoutLeft (layoutRight l)) _)
    (fun _ h => h) ?_
  rintro s s' ⟨h, -⟩ rfl
  exact ⟨h, trivial⟩

/-! ## As `Verified` fragments -/

/-- The ghost values a frame's contracts share: the callees' reservation `e`, the rest of memory
`R`, the return address and the entry state. -/
structure FrameGhost where
  e : Nat
  R : Mem 64 → Prop
  ra : Int64
  entry : MachineData

/-- `Frame.enter` with its contract: `SysV.Call` (in the entry state) to the frame invariant. -/
def enterVerified (c : CheckedFrameConfig) (hst : c.cfg.static = true) : Verified FrameGhost where
  toFragment := enter c
  pre _ g s := s = g.entry ∧ c.cfg.frameBytes + g.e < 2 ^ 64 ∧
    SysV.Call (c.cfg.frameBytes + g.e) g.R g.ra s
  post _ g _ s' := FrameInv c.cfg g.e g.R g.ra g.entry s'
  closed := closed_of_nil (usedLabels_enterProg c.cfg)
  spec l g := fun s ⟨h1, h2, h3⟩ =>
    @enter_spec c.cfg hst g.e g.R g.ra g.entry h2 l s ⟨h1, h1 ▸ h3⟩

/-- `Frame.leave` (without the `ret`) with its contract: the frame invariant to `AfterLeave`,
from which `ret` gives `SysV.Ret` (`ret_spec`). -/
def leaveVerified (c : CheckedFrameConfig) (hst : c.cfg.static = true) : Verified FrameGhost where
  toFragment := leave c
  pre _ g s := c.cfg.frameBytes + g.e < 2 ^ 64 ∧ FrameInv c.cfg g.e g.R g.ra g.entry s
  post _ g _ s' := AfterLeave c.cfg g.e g.R g.ra g.entry s'
  closed := closed_of_nil (usedLabels_leaveProg c.cfg)
  spec l g := fun s ⟨h1, h2⟩ => @leave_spec c.cfg hst g.e g.R g.ra g.entry h1 l s h2

/-- A concrete configuration is static by evaluation. -/
example : FrameConfig.static
    { saved := [.rbx, .r12], framePointer := true, slots := [{ size := 24 }] } = true := by
  decide
end X86Asm.Frame
