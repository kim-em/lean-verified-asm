/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Bti
public import AArch64Asm.Jump.Table
public import AArch64Asm.Frame.Proof.Bti

/-!
# The bounds-checked dispatch lands on a compatible pad

Milestone 21, step 21.9. Kraken does not model `BTYPE` (gap L4), so `Jump.checked_runs` says
where the dispatch's `br` goes, not that the landing would not fault. `dispatch_lands_compatible`
adds the landing rule: an in-bounds index runs the bounds-checked dispatch
(`Jump.tableChecked`, `Jump.checkedDecl`) to the instruction after its case label, and when that
is `bti j` (`Jump.caseEntry .on`, what `Frame.PartsOk` and the BTI check require of every case)
it is compatible with the `BTYPE` the dispatch's `br` sets (`Bti.btypeOf`: `11`, or `01` through
`x16`/`x17`), so under BTI the `br` does not fault there.
-/

@[expose] public section

namespace AArch64Asm.Jump

open Kraken Kraken.AArch64 AArch64Asm.Frame VerifiedAsm

/-- The dispatch's `br` instruction. -/
def brInstr (tmp : XReg) : Instr := ⟨.W64, .BR (xz tmp)⟩

theorem brDir_eq (tmp : XReg) : brDir tmp = .instr (brInstr tmp) := rfl

theorem isBr_brInstr (tmp : XReg) : Bti.isBr (brInstr tmp) = true := by
  cases tmp <;> rfl

/-- The dispatch's `br` sets a `BTYPE` (`11`, or `01` through `x16`/`x17`). -/
theorem btypeOf_brInstr (tmp : XReg) : ∃ b, Bti.btypeOf (brInstr tmp) = some b := by
  rcases Bti.btypeOf_br (isBr_brInstr tmp) with h | h <;> exact ⟨_, h⟩

/-- **`bti j` lands the dispatch's `br`**, whatever its register. -/
theorem btiJ_compat_brInstr (tmp : XReg) {b : Btype} (hb : Bti.btypeOf (brInstr tmp) = some b) :
    Bti.compat Bti.btiJ b = true :=
  Bti.isJumpPad_compat Bti.isJumpPad_btiJ (isBr_brInstr tmp) hb

section

variable [PACFunction]

/-- **`Jump.tableCheckedPart`'s part** is a `dispatch` of exactly the declared dispatch
(`checkedDecl`), with no CFI and no marker (what `Frame.PartsOk` requires of it, with the
declaration registered). -/
theorem tableCheckedPart_ok {bti : Bti} {jt dflt : Kraken.Label} {cases : List Kraken.Label}
    {r : Regs} {p : Frame.FnPart} (h : tableCheckedPart bti jt dflt cases r = .ok p) :
    ∃ f, p = .dispatch f cases ∧ f.prog = (checkedDecl jt dflt cases r).dispatch ∧ f.cfi = [] ∧
      f.tlsdescCalls = [] := by
  unfold tableCheckedPart tableChecked? at h
  split at h
  · simp [Except.map] at h
  · simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The bounds-checked dispatch lands on a compatible pad.** Given the well-formed code `W`
holding the exact dispatch (`checkCode` then `code`) from index `k` (`hget`), fewer than `2^32`
cases (`hn`), the labels resolved (`Resolves`), the precondition of `checked_runs`
(`CheckedPre`), the index `i` the value of `r.idx` (`hidx`) and in bounds (`hi`), and `bti j`
right after the first definition of `cases[i]` (index `kc`; `hfirst`, `hpad`): the Kraken run
from the dispatch's first instruction reaches that `bti j` with memory unchanged, and,
separately, `bti j` is compatible with the `BTYPE` of the dispatch's `br`
(`Bti.btypeOf (brInstr r.tmp)`, `Bti.compat`). Kraken checks no landing pad; that the `br` then
lands without a Branch Target exception is this compatibility's hardware reading. -/
theorem dispatch_lands_compatible (R : SymbolResolver) (jt dflt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (hn : cases.length < 2 ^ 32) (W : Code)
    [WellFormedLayout W] (k : Nat)
    (hget : ∀ j < (checkCode r cases.length dflt ++ code jt r).length,
      W[k + j]? = (checkCode r cases.length dflt ++ code jt r)[j]?)
    (A : Kraken.Label → Int64) (hres : Resolves W (dflt :: jt :: cases) A) (Rm : Mem 64 → Prop)
    (s : MachineData) (hs : CheckedPre jt cases r A Rm s) {i : Nat}
    (hidx : (s.regs.getXReg r.idx).toNat = i) (hi : i < cases.length) {kc : Nat}
    (hfirst : W.findIdx? (·.isLabel cases[i]) = some kc)
    (hpad : W[kc + 1]? = some (.instr Bti.btiJ)) :
    Eventually (@step1 _ R W.toExecutable)
      (fun st => st.pc = W.toExecutable.addrOf (kc + 1) ∧ memory st.data = memory s)
      ⟨s, W.toExecutable.addrOf k⟩ ∧
    ∃ b, Bti.btypeOf (brInstr r.tmp) = some b ∧ Bti.compat Bti.btiJ b = true := by
  refine ⟨?_, ?_⟩
  · have hk : W[kc]? = some (.label cases[i]) := by
      obtain ⟨h, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfirst
      rw [List.getElem?_eq_getElem h]
      simpa using hp
    have hA : A cases[i] = W.toExecutable.addrOf (kc + 1) := by
      have h1 := hres cases[i] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.getElem_mem hi)))
      rw [Kraken.label?_eq_some_addrOf hfirst] at h1
      rw [← Option.some.inj h1]
      refine (Feasibility.JumpTable.addrOf_eq_of_zeroSize W (a := kc) (b := kc + 1) (by omega)
        fun j h1 h2 => ?_).symm
      obtain rfl : j = kc := by omega
      exact ⟨_, hk, rfl⟩
    have hrun := checked_runs R jt dflt cases r hn W k hget A hres Rm s hs
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hrun
    obtain ⟨⟨hpc, hm⟩, -⟩ := hst
    refine ⟨?_, hm⟩
    rw [hpc, hidx]
    simp only [hi, ↓reduceIte, getD_eq hi, hA]
  · obtain ⟨b, hb⟩ := btypeOf_brInstr r.tmp
    exact ⟨b, hb, btiJ_compat_brInstr r.tmp hb⟩

/-- **`dispatch_lands_compatible` for a registered table**, in code where every case of a
checked table is followed by `bti j` (`Frame.CaseEntries`: a function's own code,
`Frame.fnProg_caseEntries` and `Frame.fnProgSP_caseEntries`, joined by
`Frame.BtiGen.CaseEntries.append`): the run reaches the case's `bti j`, compatible with the
`br`'s `BTYPE`. -/
theorem dispatch_lands_compatible_entries (t : Target) (R : SymbolResolver)
    (jt dflt : Kraken.Label) (cases : List Kraken.Label) (r : Regs)
    (hd : checkedDecl jt dflt cases r ∈ t.jumpTables) (hn : cases.length < 2 ^ 32) (W : Code)
    [WellFormedLayout W] (hW : Frame.CaseEntries t W) (k : Nat)
    (hget : ∀ j < (checkCode r cases.length dflt ++ code jt r).length,
      W[k + j]? = (checkCode r cases.length dflt ++ code jt r)[j]?)
    (A : Kraken.Label → Int64) (hres : Resolves W (dflt :: jt :: cases) A) (Rm : Mem 64 → Prop)
    (s : MachineData) (hs : CheckedPre jt cases r A Rm s) {i : Nat}
    (hidx : (s.regs.getXReg r.idx).toNat = i) (hi : i < cases.length) {kc : Nat}
    (hfirst : W.findIdx? (·.isLabel cases[i]) = some kc) :
    Eventually (@step1 _ R W.toExecutable)
      (fun st => st.pc = W.toExecutable.addrOf (kc + 1) ∧ memory st.data = memory s)
      ⟨s, W.toExecutable.addrOf k⟩ ∧
    W[kc + 1]? = some (.instr Bti.btiJ) ∧
    ∃ b, Bti.btypeOf (brInstr r.tmp) = some b ∧ Bti.compat Bti.btiJ b = true := by
  have hk : W[kc]? = some (.label cases[i]) := by
    obtain ⟨h, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfirst
    rw [List.getElem?_eq_getElem h]
    simpa using hp
  have hc : cases[i] ∈ Bti.checkedCases t :=
    Bti.mem_checkedCases.mpr ⟨_, hd, rfl, List.getElem_mem hi⟩
  have hpad := hW kc cases[i] hk hc
  obtain ⟨h1, h2⟩ := dispatch_lands_compatible R jt dflt cases r hn W k hget A hres Rm s hs hidx
    hi hfirst hpad
  exact ⟨h1, hpad, h2⟩

end

end AArch64Asm.Jump
