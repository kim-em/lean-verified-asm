/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Step
public import AArch64Asm.Clobbers
public import AArch64Asm.Guarded
public import AArch64Asm.Linked
public import VerifiedAsm.Guarded

/-!
# Results and terminal fragments (AArch64)

The vocabulary of the register-result blocks (the builtins, `Select`) and of the trapping ones,
shared by their contracts:

* `Result dst v s s'`: `dst` holds the `n`-bit value `v` (`n ≤ 64`, part of the contract)
  **zero-extended** to 64 bits, as every W write leaves a register (`setRegOrZr_low_reg`), and
  memory and `sp` are unchanged. A 16-bit result is zero-extended too: the AArch64 blocks clear
  bits 63:16 (`and #0xffff` or its equivalent). x86-64's `X86Asm.Builtin.Result` merges into the
  low bits (`mergeLow`) instead. `Result.of_setXReg` is the state a block's last write leaves;
  `Result.low` and `Result.toNat` read the value back.
* `AtBrk p st`: the state is at a `brk` of `p`, where the step is Kraken's breakpoint exception
  (`AtBrk.faults`) and no state follows (`AtBrk.stuck`), under every resolver.
* `Terminal G`: a fragment that does not fall through but ends at a `brk` (`AtBrk`), with
  `Verified.seqTerminal` (a `Verified` fragment, then a terminal one) and `Terminal.run_in` (a
  terminal fragment anywhere inside a larger program, such as the failing arm of a bounds check,
  runs to a `brk` of the fragment there, given both as the fragment's and as `W`'s).
  `Terminal.run_in_linked` is the same for the program linked against any resolver
  (`Step.Run`'s runs), given only that the terminal fragment is resolver-free. x86-64's `Terminal`
  ends at a `ud2` (`#UD`); Kraken's AArch64 `brk` is `.breakpoint`, which `Effects.All` rejects in
  the same way.

The blocks' clobbers (`Clobbers.Agree`) are stated beside `Result`, as on x86-64.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-! ## Results -/

/-- `dst` holds the `n`-bit `v` zero-extended to 64 bits, and memory and `sp` are unchanged. The
width is at most 64 (`n ≤ 64` is part of the contract), so the register holds all of `v`: a wider
value would be truncated by the `setWidth 64`. -/
def Result {n : Nat} (dst : XReg) (v : BitVec n) (s s' : MachineData) : Prop :=
  n ≤ 64 ∧ s'.regs.getXReg dst = UInt64.ofBitVec (v.setWidth 64) ∧ memory s' = memory s ∧
    s'.regs.SP = s.regs.SP

/-- The state a block's last write to `dst` leaves is a result. -/
theorem Result.of_setXReg {n : Nat} (dst : XReg) (v : BitVec n) (s : MachineData)
    (hn : n ≤ 64) : Result dst v s { s with regs := s.regs.setXReg dst (v.setWidth 64) } :=
  ⟨hn, getXReg_setXReg_self .., rfl, SP_setXReg ..⟩

/-- The result's low `n` bits are the value. -/
theorem Result.low {n : Nat} {dst : XReg} {v : BitVec n} {s s' : MachineData}
    (h : Result dst v s s') : (s'.regs.getXReg dst).toBitVec.setWidth n = v := by
  rw [h.2.1, UInt64.toBitVec_ofBitVec, setWidth_setWidth_low v h.1]

/-- The result's 64 bits, as a number, are the value: the bits above `n` are zero. -/
theorem Result.toNat {n : Nat} {dst : XReg} {v : BitVec n} {s s' : MachineData}
    (h : Result dst v s s') : (s'.regs.getXReg dst).toNat = v.toNat := by
  rw [h.2.1, ← UInt64.toNat_toBitVec, UInt64.toBitVec_ofBitVec, toNat_setWidth_64 v h.1]

/-! ## Terminal fragments -/

/-- The state is at a `brk` instruction of `p`. -/
def AtBrk (p : Kraken.AArch64.Program) [Kraken.Layout p] (st : MachineState) : Prop :=
  ∃ k imm, p[k]? = some (.instr ⟨.W64, .BRK imm⟩) ∧ st.pc = p.toExecutable.addrOf k

/-- A `brk` of a part is a `brk` of the whole program. -/
theorem AtBrk.sub {p W : Kraken.AArch64.Program} {_ : Kraken.Layout p} {_ : Kraken.Layout W}
    {i : Nat} (hsub : Sub p W i) {st : MachineState} (h : AtBrk p st) : AtBrk W st := by
  obtain ⟨k, imm, hk, hpc⟩ := h
  have hlt : k < p.length := by
    rcases Nat.lt_or_ge k p.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  exact ⟨i + k, imm, (hsub.get k hlt).trans hk, hpc.trans (hsub.addr k (Nat.le_of_lt hlt))⟩

variable [PACFunction]

/-- **At a `brk`, the step is the breakpoint exception**, whatever the program is linked
against. -/
theorem AtBrk.faults {p : Kraken.AArch64.Program} [WellFormedLayout p] {st : MachineState}
    (h : AtBrk p st) (R : SymbolResolver) (ret : MachineState → Effects) :
    ∃ imm span, @Executable.step _ R p.toExecutable st ret =
      .require_exec_access span (fun _ => .breakpoint imm) := by
  obtain ⟨k, imm, hk, hpc⟩ := h
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc
  subst hpc
  exact ⟨imm, Step.step_brk (R := R) hk d ret⟩

/-- At a `brk`, there is no next state, whatever the program is linked against. -/
theorem AtBrk.stuck {p : Kraken.AArch64.Program} [WellFormedLayout p] {st : MachineState}
    (h : AtBrk p st) (R : SymbolResolver) (mid : MachineState → Prop) :
    ¬ @step1 _ R p.toExecutable st mid := by
  obtain ⟨k, imm, hk, hpc⟩ := h
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc
  subst hpc
  exact Step.brk_stuck R hk d mid

/-- A fragment with a terminal contract: from `pre`, the run reaches a `brk` of the fragment, in
a state related to the initial one by `post` and the clobbers. -/
structure Terminal (G : Type) extends Fragment aarch64 Clobbers where
  pre : WellFormedLayout prog → G → MachineData → Prop
  post : WellFormedLayout prog → G → MachineData → MachineData → Prop
  closed : Kraken.AArch64.Program.usedLabels prog ⊆ Kraken.Program.labels prog
  spec : ∀ (l : WellFormedLayout prog) (g : G) (s : MachineData), pre l g s →
    Eventually (machine.step (@Kraken.Program.toExecutable _ _ prog l.toLayout))
      (fun st => @AtBrk prog l.toLayout st ∧ post l g s st.data ∧ clobbers.Agree s st.data)
      ⟨s, (@Kraken.Program.toExecutable _ _ prog l.toLayout).startAddr⟩

/-- **A terminal fragment inside a larger program.** If `t` is the part of `W` at index `i` (at
the layout `W` induces on it), then from `t`'s precondition, `W` run from `t`'s start reaches a
`brk` of `W`, where it stops (`AtBrk.stuck`). The `brk` is also given as one of `t`
(`AtBrk t.prog`, at `t`'s layout), so a caller can tell which trap it is, and its immediate, when
`W` has several. This is the form for a trapping arm reached by a branch (a bounds check's
`b.hs`, say). -/
theorem Terminal.run_in {G : Type} (t : Terminal G) {W : Kraken.AArch64.Program}
    [WellFormedLayout W] {lt : WellFormedLayout t.prog} {i : Nat} (hsub : Sub t.prog W i) (g : G)
    (s : MachineData) (hs : t.pre lt g s) :
    Eventually (machine.step W.toExecutable)
      (fun st => @AtBrk t.prog lt.toLayout st ∧ AtBrk W st ∧ t.post lt g s st.data ∧
        t.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0]
  refine eventually_weaken _ _ _ _ ?_
    (@Eventually.mono_of_zeroSizePrefix _ SymbolResolver.empty _ _ _ _ hsub.labels t.closed
      hsub.dirs _ _ (t.spec lt g s hs))
  rintro st ⟨hat, hp, ha⟩
  exact ⟨hat, hat.sub hsub, hp, ha⟩

/-- **A terminal fragment inside a larger program, linked against any resolver.** As
`Terminal.run_in`, for `W` linked against `R` (the runs of `Step.Run`, so the trapping arm can be
a continuation of `Step.b_cond`): only the terminal fragment need be resolver-free, not `W`,
which may hold GOT and other resolver-dependent references elsewhere. -/
theorem Terminal.run_in_linked {G : Type} (t : Terminal G) (R : SymbolResolver)
    (hrf : ResolverFree machine t.prog) {W : Kraken.AArch64.Program} [WellFormedLayout W]
    {lt : WellFormedLayout t.prog} {i : Nat} (hsub : Sub t.prog W i) (g : G) (s : MachineData)
    (hs : t.pre lt g s) :
    Eventually (@step1 _ R W.toExecutable)
      (fun st => @AtBrk t.prog lt.toLayout st ∧ AtBrk W st ∧ t.post lt g s st.data ∧
        t.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0]
  refine eventually_weaken _ _ _ _ ?_
    (Eventually.of_sub (M := machine) R hsub t.closed hrf (t.spec lt g s hs))
  rintro st ⟨hat, hp, ha⟩
  exact ⟨hat, hat.sub hsub, hp, ha⟩

/-- **A `Verified` fragment, then a terminal one.** -/
def Verified.seqTerminal {G : Type} (a : Verified G) (t : Terminal G)
    (h : ∀ (l : WellFormedLayout (a.prog ++ t.prog)) (g : G) (s s' : MachineData),
      a.pre (layoutLeft l) g s → a.post (layoutLeft l) g s s' → a.clobbers.Agree s s' →
        t.pre (layoutRight l) g s') : Terminal G where
  prog := a.prog ++ t.prog
  cfi := (a.toFragment ++ t.toFragment).cfi
  cfi_le := (a.toFragment ++ t.toFragment).cfi_le
  tlsdescCalls := (a.toFragment ++ t.toFragment).tlsdescCalls
  tlsdescCalls_lt := (a.toFragment ++ t.toFragment).tlsdescCalls_lt
  clobbers := a.clobbers ∪ t.clobbers
  pre l g s := a.pre (layoutLeft l) g s
  post l g s s'' := ∃ s', a.post (layoutLeft l) g s s' ∧ a.clobbers.Agree s s' ∧
    t.post (layoutRight l) g s' s''
  closed := Machine.closed_append (M := machine) a.closed t.closed
  spec l g s hs := by
    letI := l
    have hr := FragmentSpec.seq_exit (M := machine) (p₁ := a.prog) (p₂ := t.prog) a.closed
      t.closed (a.spec (layoutLeft l) g) hs
      (post := fun st => @AtBrk t.prog (layoutRight l).toLayout st ∧
        ∃ s', a.post (layoutLeft l) g s s' ∧ a.clobbers.Agree s s' ∧
          t.post (layoutRight l) g s' st.data ∧ t.clobbers.Agree s' st.data)
      fun s' ⟨hp, ha⟩ => eventually_weaken _ _ _ _
        (fun st ⟨hat, htp, hta⟩ => ⟨hat, s', hp, ha, htp, hta⟩)
        (t.spec (layoutRight l) g s' (h l g s s' hs hp ha))
    refine eventually_weaken _ _ _ _ ?_ hr
    rintro st ⟨hat, s', hp, ha, htp, hta⟩
    exact ⟨hat.sub (Sub.right a.prog t.prog), ⟨s', hp, ha, htp⟩, ha.trans hta⟩

end AArch64Asm
