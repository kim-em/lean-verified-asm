/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Function
public import AArch64Asm.Effect
public import VerifiedAsm.Progressing

/-!
# The frame code as `Progressing` fragments

A function body with a retry loop is a `Progressing` fragment over the raw AArch64 machine
(`AArch64Asm.machine`, `AArch64Asm.effectMachine`), so the prologue and the epilogue it is
sequenced with are stated there too. Their `Verified` contracts (`enterVerified`,
`leaveVerified`) are over the aligned machine, whose step asks for `sp` aligned; over the raw
machine, the alignment is the invariant instead:

* `ofAligned`: a resolver-free `Verified (alignedMachine SymbolResolver.empty)` fragment whose
  postcondition gives `SpAligned` is a `Progressing machine` fragment with `inv := SpAligned`
  (by `aligned_run_all`, resolver independence and the end cut `Always.guardEnd`);
* `enterProgressing`, `leaveProgressing`: the prologue and the epilogue (without `ret`);
* `leaveRet`: the epilogue and its `ret`, in a unit, from `FrameInv` to `pc = ra` with
  `AfterLeave`, for every outer stop that holds there and not before. It is the epilogue lifted
  with its confinement (`Progressing.atConfined`), then the in-unit `ret` step, sequenced at the
  epilogue's end (`ProgressingAt.seq`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

variable [PACFunction] {G : Type}

/-- **An aligned fragment over the raw machine**: a resolver-free unlinked `Verified` fragment
over the aligned machine, whose postcondition gives `sp` aligned, with `inv := SpAligned`, the
default stop and no resolver requirement. The postcondition adds the end's pc. -/
def ofAligned (v : VerifiedAsm.Verified (alignedMachine SymbolResolver.empty) G)
    (hrf : ResolverFree machine v.prog)
    (hpost : ∀ l g s s', v.post l g s s' → SpAligned s') : Progressing machine G where
  toFragment := v.toFragment
  pre := v.pre
  inv _ _ _ st := SpAligned st.data
  post l g s st := st.pc = addrIn v.prog l v.prog.length ∧ v.post l g s st.data
  spec R _ l g := by
    letI := l
    refine ProgressingAt.ofAlways fun s₀ hs => ?_
    have h := aligned_run_all (v.spec l g s₀ hs) fun _ ⟨_, hp, _⟩ => hpost l g s₀ _ hp
    rw [← step1_of_free R hrf] at h
    have h0 : (⟨s₀, l.start⟩ : MachineState) = ⟨s₀, v.prog.toExecutable.addrOf 0⟩ := by
      rw [Kraken.Executable.addrOf_zero]; rfl
    rw [h0] at h
    exact Always.guardEnd (M := machine) R v.prog (Always.mono (fun _ h => h) (fun _ _ _ h => h)
      (fun _ _ ⟨hpc, hp, hag⟩ => ⟨hpc, ⟨hpc, hp⟩, hag⟩) h)

/-- **The prologue over the raw machine** (`lbl` its probe loop's label): `enterVerified`, with
`sp` aligned in every state. -/
def enterProgressing (c : CheckedFrameConfig) (lbl : Kraken.Label := defaultProbeLabel) :
    Progressing machine FrameGhost :=
  ofAligned (enterVerified c lbl) (resolverFree_of_resolverFreeB (enter_resolverFree c lbl))
    fun _ _ _ _ h => h.2.2

/-- **The epilogue over the raw machine** (without `ret`): `leaveVerified`, with `sp` aligned in
every state. -/
def leaveProgressing (c : CheckedFrameConfig) : Progressing machine FrameGhost :=
  ofAligned (leaveVerified c) (resolverFree_of_resolverFreeB (leave_resolverFree c))
    fun _ _ _ _ h => h.2.1

/-- The `ret`'s step, over the raw machine. -/
theorem ret_step1 (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retInstr) (s : MachineData) :
    @step1 _ R W.toExecutable ⟨s, W.toExecutable.addrOf k⟩
      (· = ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩) := by
  rw [Step.step1_at R hk]
  exact (interp_ret (P := (· = _))).symm ▸ rfl

omit [PACFunction] in
/-- `AfterLeave`'s `x30 = ra` is the `ret`'s target. -/
theorem ret_target {cfg : FrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : AfterLeave cfg e R ra t s) :
    Int64.ofBitVec (s.regs.getRegOrZr (xz .X30)) = ra := by
  have : s.regs.getRegOrZr (xz .X30) = ra.toBitVec := by
    simp only [xz, getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    exact h.2.2.1
  rw [this]
  rfl

/-- **The epilogue and its `ret` in a unit**, over the raw machine: the epilogue at index `i` of
`W` (at the layout `lv` it induces), its `ret` right after, linked against any resolver. From
`FrameInv`, every raw run, aligned in every state, stops first at `pc = ra` in `AfterLeave`,
with memory unchanged and only the epilogue's clobbers changed, for an outer stop `stop` that
holds there (`hstop`) and not at the epilogue's addresses (`hin`) or at the `ret` (`hret`). -/
theorem leaveRet (c : CheckedFrameConfig) (R : SymbolResolver) {W : Code} [WellFormedLayout W]
    {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) (g : FrameGhost)
    (stop : MachineState → Prop)
    (hin : ∀ st, @Kraken.Program.ContainsAddr _ _ (leave c).prog lv.toLayout st.pc → ¬ stop st)
    (hret : ∀ s, AfterLeave c.cfg g.e g.R g.ra g.entry s →
      ¬ stop ⟨s, W.toExecutable.addrOf (i + (leave c).prog.length)⟩)
    (hstop : ∀ s, AfterLeave c.cfg g.e g.R g.ra g.entry s → stop ⟨s, g.ra⟩) :
    ProgressingAt machine R W i (FrameInv c.cfg g.e g.R g.ra g.entry)
      (fun _ st => SpAligned st.data) stop
      (fun s st => st.pc = g.ra ∧ AfterLeave c.cfg g.e g.R g.ra g.entry st.data ∧
        SpAligned st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data) := by
  have h₁ := (leaveProgressing c).atConfined (by exact leave_closed (R := R) c) (R := R) trivial
    hsub g
  have hend : ∀ st, (leaveProgressing c).stop lv g st →
      st.pc = W.toExecutable.addrOf (i + (leave c).prog.length) := fun st h => by
    letI := lv.toLayout
    exact h.trans (hsub.addr _ (Nat.le_refl _))
  refine (ProgressingAt.seq h₁ (j := i + (leave c).prog.length) (S₂ := stop)
      (P₂ := fun s₀ s => AfterLeave c.cfg g.e g.R g.ra g.entry s ∧ SpAligned s ∧
        memory s = memory s₀ ∧ (leave c).clobbers.Agree s₀ s)
      (I₂ := fun _ _ st => SpAligned st.data)
      (Q₂ := fun _ s st => st = ⟨s, g.ra⟩)
      (fun s₀ _ s ⟨hal, hsp, _⟩ => Guarantee.ofAlways (fun _ _ h => h) ?_)
      hend (fun _ _ _ ⟨⟨_, hal, hsp, hm⟩, hag⟩ => ⟨hal, hsp, hm, hag⟩)
      (fun _ st _ ⟨_, hc⟩ hn => hin st (hc hn))).weaken (fun _ h => h)
    (fun _ st _ h => h.elim (·.1) fun ⟨_, _, _, h⟩ => h)
    (fun _ st _ _ ⟨m, _, ⟨⟨_, hal, hsp, hm⟩, hag⟩, h⟩ => by
      subst h
      exact ⟨rfl, hal, hsp, hm, hag⟩)
  refine .step _ (· = ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩)
    ⟨hsp, hret s hal, ret_step1 R hk s⟩ fun _ h => ?_
  subst h
  rw [ret_target hal]
  exact .done _ ⟨hsp, hstop s hal, rfl⟩

end AArch64Asm.Frame
