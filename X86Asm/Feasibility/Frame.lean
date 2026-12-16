/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import X86Asm.Verified

/-!
# A frame-pointer prologue and epilogue, composed with an abstract body

`frameFn N body` is

    pushq %rbp; movq %rsp, %rbp; pushq %rbx; subq $N, %rsp
    <body>
    addq $N, %rsp; popq %rbx; popq %rbp; ret

(Kraken has no `leave`.) With `N % 16 = 8`, `%rsp` is 16-byte aligned inside the body. The
procedure needs `N + 16 + e` bytes of stack: 16 for the saved registers, `N` of locals and `e`
for the body's callees.

`subq $N, %rsp`/`addq $N, %rsp` (`REX.W 81 /5 id`, `REX.W 81 /0 id`) take a sign-extended imm32,
so the theorems assume `N < 2^31`. Kraken's semantics uses the 64-bit immediate as written and
relies on the assembler rejecting oversized ones, so this is an encodability condition the
encoder will enforce; the proofs do not need it. Larger frames need a different `%rsp`
adjustment sequence (e.g. through a scratch register, or `movabsq` then `subq %reg, %rsp`),
left to a later milestone.

* `prologue_spec`: `SysV.Call` to `FrameInv` (and the arguments unchanged);
* `epilogue_spec`: `FrameInv` to `SysV.Ret` (and the result registers unchanged);
* `frame_correct`: for any label-closed `body` whose `FragmentSpec`, under the layout of `body`
  induced by that of the whole procedure, takes `FrameInv` back to `FrameInv`, the whole
  procedure goes from `SysV.Call` to `SysV.Ret`. Only the induced layout is required, so a body
  whose behaviour depends on where things are placed (e.g. one reading a constant pool at its
  resolved address) can be composed.

The parts are proved standalone, under arbitrary layouts, and lifted into the whole program with
the core's `Machine.run_left` (at `X86Asm.machine`) and Kraken's `Eventually.append_right`.
Those need the lifted part's
labels to be its own, hence the label-closed body.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

@[expose] public section

namespace X86Asm.Feasibility.Frame

/-- Save `%rbp` and `%rbx`, set up `%rbp`, and reserve `N` bytes of locals. -/
def prologue (N : Nat) : _root_.Program := ⸨prog|
  pushq %rbp
  movq %rsp, %rbp
  pushq %rbx
  subq $❰.int64 (.ofNat N)❱, %rsp
⸩

/-- Release the locals, restore `%rbx` and `%rbp`, and return. -/
def epilogue (N : Nat) : _root_.Program := ⸨prog|
  addq $❰.int64 (.ofNat N)❱, %rsp
  popq %rbx
  popq %rbp
  ret
⸩

/-- The 8 bytes at `a` hold `v`. -/
abbrev Slot (v : UInt64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 v.toBitVec.toInt).At a)

/-- The frame invariant, between the prologue and the epilogue, of a procedure entered in state
`t` (`SysV.Call (N + 16 + e) R ra t`): `%rbp` points at the saved `%rbp`, below it the saved
`%rbx` and then `N` bytes of locals, which `%rsp` points to; `%rsp` is 16-byte aligned; below it
the `e` bytes of reservation for the body's callees. `%r12`-`%r15` and DF are as on entry. -/
def FrameInv (N e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 8 ∧
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16 - .ofNat 64 N ∧
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.df = false ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
    Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
    Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
    Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R)

/-- The argument registers (`%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8`, `%r9`, the vector registers)
are as on entry. -/
def SameArgs (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
  s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.zmms = t.zmms

/-- The caller's reservation splits into the saved-register slots, the locals and the body's
reservation. -/
theorem reserve_split (N e : Nat) (r : BitVec 64) (h : N + 16 + e < 2 ^ 64) :
    Reserve (N + 16 + e) r =
      Reserve e (r - 16 - .ofNat 64 N) ⋆ (Owned N (r - 16 - .ofNat 64 N) ⋆
        (Owned 8 (r - 16) ⋆ Owned 8 (r - 8))) := by
  rw [Reserve, Reserve, show N + 16 + e = e + (N + (8 + 8)) by omega,
    Owned.split e _ _ (by omega), Owned.split N _ _ (by omega), Owned.split 8 8 _ (by omega)]
  have h4 : r - .ofNat 64 (e + (N + (8 + 8))) + .ofNat 64 e + .ofNat 64 N + .ofNat 64 8 = r - 8 := by
    bv_omega
  have h3 : r - .ofNat 64 (e + (N + (8 + 8))) + .ofNat 64 e + .ofNat 64 N = r - 16 := by bv_omega
  have h2 : r - .ofNat 64 (e + (N + (8 + 8))) + .ofNat 64 e = r - 16 - .ofNat 64 N := by bv_omega
  have h1 : r - .ofNat 64 (e + (N + (8 + 8))) = r - 16 - .ofNat 64 N - .ofNat 64 e := by bv_omega
  rw [h4, h3, h2, h1]

theorem prologue_spec (N e : Nat) (hN : N % 16 = 8) (_hN32 : N < 2 ^ 31)
    (hsz : N + 16 + e < 2 ^ 64)
    [WellFormedLayout (prologue N)] (R : Mem 64 → Prop) (ra : Int64) :
    FragmentSpec (prologue N) (SysV.Call (N + 16 + e) R ra)
      (fun t s => FrameInv N e R ra t s ∧ SameArgs t s) := by
  rintro t ⟨hal, hdf, hmem⟩
  rw [reserve_split N e _ (by omega)] at hmem
  have hmem1 : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
        Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R)) := by
    ecancel
  obtain ⟨bs1, hbs1, hmem1⟩ := Owned.elim hmem1
  rw [sep_comm_l] at hmem1
  obtain ⟨bs2, hbs2, hmem1⟩ := Owned.elim hmem1
  rw [sep_comm_l] at hmem1
  clear hmem
  have hst1 := Mem.storeInt_sep _ 8 bs1 _ _ ⟨hmem1, hbs1⟩ t.regs.rbp.toBitVec.toInt
  rw [sep_comm_l] at hst1
  change Eventually (step1 (prologue N).toExecutable) _ ⟨t, (prologue N).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hmem1
  case h_len => exact hbs1
  kstep 2
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16 by bv_omega]
    exact hst1
  case h_len => exact hbs2
  kstep
  tactic =>
  refine .done _ ⟨rfl, And.intro ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hst2 := Mem.storeInt_sep _ 8 bs2 _ _ ⟨hst1, hbs2⟩ t.regs.rbx.toBitVec.toInt
  refine ⟨?_, ?_, ?_, hdf, rfl, rfl, rfl, rfl, ?_⟩
  all_goals simp (config := { zetaDelta := true })
  · rw [← UInt64.toNat_toBitVec]; bv_omega
  · rw [← UInt64.toNat_toBitVec]; bv_omega
  · have : t.regs.rsp.toNat % 16 = 8 := hal
    omega
  · rw [show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16 by bv_omega]
    -- `simp` wrote the literals as `8#64`/`16#64`, which `ecancel` does not match with `8`/`16`;
    -- and `ecancel` does not find `hst2` itself, so cast along the reassociation it proves.
    have e8 : t.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 8 := rfl
    have e16 : t.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 16 := rfl
    simp only [e8, e16]
    refine cast (congrFun ?_ _) hst2
    ecancel

/-- The registers that carry results (`%rax`, `%rdx`, the vector registers) are unchanged. -/
def SameResults (s s' : MachineData) : Prop :=
  s'.regs.rax = s.regs.rax ∧ s'.regs.rdx = s.regs.rdx ∧ s'.zmms = s.zmms

theorem epilogue_spec (N e : Nat) (_hN32 : N < 2 ^ 31) (hsz : N + 16 + e < 2 ^ 64)
    [WellFormedLayout (epilogue N)] (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData)
    (hinv : FrameInv N e R ra t s) :
    Eventually (step1 (epilogue N).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (N + 16 + e) R ra t st.data ∧ SameResults s st.data)
      ⟨s, (epilogue N).toExecutable.startAddr⟩ := by
  obtain ⟨hbp, hsp, -, hdf, h12, h13, h14, h15, hmem⟩ := hinv
  have hm_bx : s.dmem =⋆ Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
        Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R) := by
    ecancel
  have hm_bp : s.dmem =⋆ Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
        Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R) := by
    ecancel
  have hm_ra : s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
        Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R) := by
    ecancel
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hsp, show BitVec.ofNat 64 N + (t.regs.rsp.toBitVec - 16 - BitVec.ofNat 64 N) =
      t.regs.rsp.toBitVec - 16 by bv_omega]
    exact hm_bx
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hsp, show BitVec.ofNat 64 N + (t.regs.rsp.toBitVec - 16 - BitVec.ofNat 64 N) + 8#64 =
      t.regs.rsp.toBitVec - 8 by bv_omega]
    exact hm_bp
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hsp, show BitVec.ofNat 64 N + (t.regs.rsp.toBitVec - 16 - BitVec.ofNat 64 N) + 8#64 + 8#64 =
      t.regs.rsp.toBitVec by bv_omega]
    exact hm_ra
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  have hroundtrip (v : UInt64) :
      (⟨BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toBitVec.toInt))⟩ : UInt64) = v := by
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨hroundtrip _, hroundtrip _, h12, h13, h14, h15⟩, ?_⟩, rfl, rfl, rfl⟩
  · show Int64.ofBitVec _ = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
    rw [hsp]
    bv_omega
  · have h1 := Owned.intro hm_ra (Int.toBytes_length _ _)
    have h2 : s.dmem =⋆ Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        (Owned 8 t.regs.rsp.toBitVec ⋆ Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
          Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
          Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R) := by
      ecancel
    have h3 := Owned.intro h2 (Int.toBytes_length _ _)
    have h4 : s.dmem =⋆ Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
          Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R) := by
      ecancel
    have h5 := Owned.intro h4 (Int.toBytes_length _ _)
    show (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve (N + 16 + e) t.regs.rsp.toBitVec ⋆ R)) s.dmem
    rw [reserve_split N e _ (by omega)]
    ecancel

/-! ## Composition -/

/-- A procedure: prologue, body, epilogue. -/
@[expose] def frameFn (N : Nat) (body : _root_.Program) : _root_.Program := prologue N ++ (body ++ epilogue N)

/-- Any body that, run from a state satisfying the frame invariant (and with the arguments as on
entry), falls through to its end with the frame invariant re-established (with the rest of
memory now `R'`) and `Q`, makes `frameFn N body` a SysV procedure: `SysV.Call` to `SysV.Ret`,
with `Q` (a property of the results) holding on return. The body must be label-closed. `hbody` is
needed only under the layout `(l.drop (prologue N)).take body` that `l` induces on `body`. -/
theorem frame_correct (N e : Nat) (hN : N % 16 = 8) (hN32 : N < 2 ^ 31)
    (hsz : N + 16 + e < 2 ^ 64)
    (body : _root_.Program) (hlbl : body.usedLabels ⊆ Kraken.Program.labels body)
    [l : WellFormedLayout (frameFn N body)]
    (R R' : Mem 64 → Prop) (ra : Int64) (Q : MachineData → MachineData → Prop)
    (hQ : ∀ t s s', Q t s → SameResults s s' → Q t s')
    (hbody : ∀ t : MachineData,
      letI : WellFormedLayout body :=
        (WellFormedLayout.drop (p₂ := body ++ epilogue N) (l := l) (prologue N)).take body
      FragmentSpec body (fun s => FrameInv N e R ra t s ∧ SameArgs t s)
        (fun _ s => FrameInv N e R' ra t s ∧ Q t s))
    (t : MachineData) (hcall : SysV.Call (N + 16 + e) R ra t) :
    Eventually (step1 (frameFn N body).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (N + 16 + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (frameFn N body).toExecutable.startAddr⟩ := by
  have hpro := X86Asm.machine.run_left (p₁ := prologue N) (p₂ := body ++ epilogue N) (l := l)
    (Q := fun s => FrameInv N e R ra t s ∧ SameArgs t s) (s := t)
    (fun x hx => by
      change x ∈ (prologue N).usedLabels at hx; rw [show (prologue N).usedLabels = [] from rfl] at hx
      cases hx)
    (@prologue_spec N e hN hN32 hsz (l.take (prologue N)) R ra t hcall)
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs⟩
  dsimp only at hpc hinv hargs
  subst hpc
  -- The labels of `body ++ epilogue N` are those of `body`.
  have hlbl₂ : (body ++ epilogue N).usedLabels ⊆ Kraken.Program.labels (body ++ epilogue N) := by
    intro x hx
    simp only [_root_.Program.usedLabels, List.flatMap_append] at hx
    rw [show (epilogue N).flatMap Directive.usedLabels = [] from rfl, List.append_nil] at hx
    simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
    exact .inl (hlbl hx)
  have hlblE : (epilogue N).usedLabels ⊆ Kraken.Program.labels (epilogue N) :=
    fun x hx => by rw [show (epilogue N).usedLabels = [] from rfl] at hx; cases hx
  letI l₂ : WellFormedLayout (body ++ epilogue N) := l.drop (prologue N)
  -- The body, run inside `body ++ epilogue N`, then inside the whole procedure.
  have hb := X86Asm.machine.run_left (p₁ := body) (p₂ := epilogue N) (l := l₂) hlbl
    (Q := fun s' => FrameInv N e R' ra t s' ∧ Q t s') (s := s)
    (hbody t s ⟨hinv, hargs⟩)
  have hb' := Eventually.append_right (prologue N) (body ++ epilogue N) (layout := l) hlbl₂ _ _ hb
  have hstart := VerifiedAsm.Layout.addrOf_drop (prologue N) (body ++ epilogue N) (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at hstart
  refine eventually_trans _ _ _ _ (hstart ▸ hb') ?_
  rintro ⟨s', pc⟩ ⟨hpc, hinv', hq⟩
  dsimp only at hpc hinv' hq
  subst hpc
  -- The epilogue, run inside `body ++ epilogue N`, then inside the whole procedure.
  have he := Eventually.append_right body (epilogue N) (layout := l₂) hlblE _ _
    (@epilogue_spec N e hN32 hsz (l₂.drop body) R' ra t s' hinv')
  have he' := Eventually.append_right (prologue N) (body ++ epilogue N) (layout := l) hlbl₂ _ _ he
  have hstartE := VerifiedAsm.Layout.addrOf_drop body (epilogue N) (l := l₂.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at hstartE
  refine eventually_weaken _ _ _ _ ?_ (hstartE ▸ he')
  rintro st ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hQ _ _ _ hq h3⟩

/-! ## A representative body

`incBody` returns its argument plus one, going through `%rbx` (saved by the prologue) and the
first local slot. -/

def incBody : _root_.Program := ⸨prog|
  movq %rdi, %rbx
  movq %rbx, (%rsp)
  movq (%rsp), %rax
  addq $1, %rax
⸩

theorem incBody_spec (N e : Nat) (hN : N % 16 = 8) (hsz : N + 16 + e < 2 ^ 64)
    (R : Mem 64 → Prop) (ra : Int64) [WellFormedLayout incBody] (t : MachineData) :
    FragmentSpec incBody (fun s => FrameInv N e R ra t s ∧ SameArgs t s)
      (fun _ s => FrameInv N e R ra t s ∧ s.regs.rax.toBitVec = t.regs.rdi.toBitVec + 1) := by
  rintro s ⟨⟨hbp, hsp, hal, hdf, h12, h13, h14, h15, hmem⟩, hrdi, -⟩
  have hsplit : Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) =
      Owned 8 (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
        Owned (N - 8) (t.regs.rsp.toBitVec - 16 - .ofNat 64 N + 8) := by
    have := Owned.split 8 (N - 8) (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) (by omega)
    rwa [show 8 + (N - 8) = N by omega] at this
  rw [hsplit] at hmem
  have hmem1 : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        Owned (N - 8) (t.regs.rsp.toBitVec - 16 - .ofNat 64 N + 8) ⋆
        Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R) := by
    ecancel
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hmem1
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ s.regs.rdi.toBitVec.toInt
  change Eventually (step1 incBody.toExecutable) _ ⟨s, incBody.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hsp]
    exact hmem1
  case h_len => exact hbs
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hsp]
    exact hst
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  have hint := Owned.intro hst (Int.toBytes_length _ _)
  refine .done _ ⟨rfl, ⟨hbp, hsp, hal, hdf, h12, h13, h14, h15, ?_⟩, ?_⟩
  · have hint' : (RetCell ra t.regs.rsp.toBitVec ⋆ Slot t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        Slot t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        Owned N (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆
        Reserve e (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) ⋆ R)
          (Mem.storeInt s.dmem (t.regs.rsp.toBitVec - 16 - .ofNat 64 N) 8 s.regs.rdi.toBitVec.toInt) := by
      rw [hsplit]
      refine cast (congrFun ?_ _) hint
      ecancel
    refine cast (congrArg _ ?_) hint'
    simp (config := { zetaDelta := true })
    rw [hsp]
    rfl
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.ofInt_ofBytes_toBytes 64 8 rfl, hrdi]
    exact BitVec.add_comm _ _

/-- The whole procedure `frameFn N incBody` returns its argument plus one, as a SysV procedure
needing `N + 16 + e` bytes of stack. -/
theorem incFn_correct (N e : Nat) (hN : N % 16 = 8) (hN32 : N < 2 ^ 31)
    (hsz : N + 16 + e < 2 ^ 64)
    [l : WellFormedLayout (frameFn N incBody)] (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call (N + 16 + e) R ra t) :
    Eventually (step1 (frameFn N incBody).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (N + 16 + e) R ra t st.data ∧
        SysV.RetU64 st.data (t.regs.rdi.toBitVec + 1))
      ⟨t, (frameFn N incBody).toExecutable.startAddr⟩ :=
  frame_correct (l := l) N e hN hN32 hsz incBody (fun _ h => by cases h) R R ra
    (fun t s => s.regs.rax.toBitVec = t.regs.rdi.toBitVec + 1)
    (fun _ _ _ hq ⟨hax, _⟩ => by rw [← hq, hax])
    (fun t => @incBody_spec N e hN hsz R ra
      ((WellFormedLayout.drop (p₂ := incBody ++ epilogue N) (l := l) (prologue N)).take incBody) t) t hcall

/-- The smallest instance: 8 bytes of locals, a leaf (no reservation for callees). -/
example [WellFormedLayout (frameFn 8 incBody)] (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 24 R ra t) :
    Eventually (step1 (frameFn 8 incBody).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 24 R ra t st.data ∧
        SysV.RetU64 st.data (t.regs.rdi.toBitVec + 1))
      ⟨t, (frameFn 8 incBody).toExecutable.startAddr⟩ :=
  incFn_correct 8 0 rfl (by decide) (by decide) R ra t hcall

end X86Asm.Feasibility.Frame
