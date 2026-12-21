/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.WideStep
public import AArch64Asm.Block.Spec

/-!
# Atomics on AArch64: the 16-byte blocks (milestone 20, step 20.18)

The contracts of the inline 16-byte atomic blocks (`AArch64Asm.Atomic.Code`'s `load16`,
`store16`, `exchange16`, `fetchOp16` and `compareExchange16`), one value per request and path:

* on a path without `lse`, the code is an exclusive retry loop (`ld{a}xp`/`st{l}xp`), and the
  value is a `Progressing` fragment with the rely `FinFail` (`load16P`, `store16P`,
  `exchange16P`, `fetchOp16P`, `compareExchange16P`);
* on `lse`, the code is a `casp`, alone or after an `ldp` guess, and the value is `Verified`
  under plain `step1` (`load16V`, `store16V`, `exchange16V`, `fetchOp16V`,
  `compareExchange16V`): in the sequential model the `ldp` guess is the object's value, so the
  `casp` matches and the back edge is never taken.

A request's pre- and postcondition are the same on both paths; only the clobbers differ.
**The precondition** is CodeStep's at `.W128`: `CellG.HoldsX` (the object at `A = a` untagged,
16-byte aligned, its bytes not UNKNOWN, and framed off from `F`) and, for the compare-exchange,
`CasG.Holds` (also the expected slot's cell at `E = e`, which needs no alignment: `ldp` and
`stp` do not check it) with the slot untagged (`SlotUntagged`: under Top Byte Ignore a tagged
slot could alias the object). Every row may write the object, the loads included, so the object's
storage must be readable and writable (the contracts' cells are), and the expected slot's too.
**The postconditions** (`Load16Post`, ..., `Cas16Post`) are CodeStep's narrow ones with register
pairs (`pval`) in place of zero-extended registers. The compare-exchange, strong and weak alike
(the weak request emits the strong sequence), publishes the strong `CasResult`, the flag in `res`
and the observed pair in `obs`.

**The invariants** of the `Progressing` values, at every state: for the load, memory is the
entry's and the state agrees with the entry outside the clobbers (`Load16Inv`: the passing
store-exclusive stores the value it loaded); for the store, exchange and fetch-op, `LoopInv` at
`.W128`; for the compare-exchange, `CasInv` at `.W128`.

Each value takes the request's `InlineSpec.Valid` on its path (the role registers distinct, from
which every distinctness the proofs need follows), its code and clobbers are the request's, and
the `*_eq_ok` theorems identify its fragment with the block `inlineBlock` returns.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## Postconditions and invariants -/

/-- **The expected slot is untagged**: its `n` bytes at `E` lie below `2 ^ 56`, without
wrapping. Kraken models no Top Byte Ignore, so cells framed apart at a tagged `E` and an untagged
object can be the same bytes on hardware (`E = 0x0100_0000_0000_2000` against `A = 0x2000`), and
the compare would see the object where the contract predicts the slot. The slot need not be
aligned. -/
def SlotUntagged (E : BitVec 64) (n : Nat) : Prop := E.toNat + n ≤ 2 ^ 56

instance (E : BitVec 64) (n : Nat) : Decidable (SlotUntagged E n) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- A 16-byte load: `dst` holds the object's value; memory is unchanged. -/
def Load16Post (g : CellG .W128) (dst : Pair) (s s' : MachineData) : Prop :=
  pval s' dst = g.v ∧ memory s' = memory s

/-- A 16-byte store: the object holds `src`'s value. -/
def Store16Post (g : CellG .W128) (a : XReg) (src : Pair) (s s' : MachineData) : Prop :=
  s'.dmem =⋆ Cell .W128 (xval s a) (pval s src) ⋆ g.F

/-- A 16-byte exchange: the object holds `src`'s value and `res` the old one. -/
def Exchange16Post (g : CellG .W128) (a : XReg) (src res : Pair) (s s' : MachineData) : Prop :=
  (s'.dmem =⋆ Cell .W128 (xval s a) (pval s src) ⋆ g.F) ∧ pval s' res = g.v

/-- A 16-byte fetch-op: the object holds `op` of the old value and `src`'s (`RmwOp.apply` at
128 bits), and `res` the old value. -/
def FetchOp16Post (op : RmwOp) (g : CellG .W128) (a : XReg) (src res : Pair)
    (s s' : MachineData) : Prop :=
  (s'.dmem =⋆ Cell .W128 (xval s a) (op.apply g.v (pval s src)) ⋆ g.F) ∧ pval s' res = g.v

/-- A 16-byte compare-exchange, strong and weak alike: `CasResult`, the flag in `res`, and the
observed pair in `obs`. -/
def Cas16Post (g : CasG .W128) (a e : XReg) (des obs : Pair) (res : XReg)
    (s s' : MachineData) : Prop :=
  ∃ ok : Bool,
    CasResult .W128 (xval s a) (xval s e) g.cur g.exp (pval s des) g.F ok s'.dmem ∧
    xval s' res = BitVec.ofNat 64 ok.toNat ∧ pval s' obs = g.cur

/-- The 16-byte load loop's invariant: memory is the entry's, and the state agrees with the
entry outside the clobbers. -/
def Load16Inv (c : Clobbers) (s₀ : MachineData) (t : MachineState) : Prop :=
  memory t.data = memory s₀ ∧ c.Agree s₀ t.data

/-- The 16-byte load loop's head: the base as at entry, memory the entry's, and `Agree`. -/
def Load16Head (c : Clobbers) (a : XReg) (s₀ s : MachineData) : Prop :=
  xval s a = xval s₀ a ∧ memory s = memory s₀ ∧ c.Agree s₀ s

/-- Two entries of a duplicate-free list at distinct indices differ (the role registers'
distinctness, from `InlineSpec.Valid`). -/
theorem ne_of_nodup {l : List XReg} (h : l.Nodup) {i j : Nat} {x y : XReg} (hi : l[i]? = some x)
    (hj : l[j]? = some y) (hij : i ≠ j) : x ≠ y := by
  rintro rfl
  have hi1 : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  exact hij ((List.Nodup.getElem?_inj hi1 h).mp (hi.trans hj.symm))

/-! ## The store-exclusive and the back edge -/

/-- The state after a passing pair store-exclusive of `x` at `A`, its status register `st`. -/
abbrev passD (s : MachineData) (A : BitVec 64) (x : BitVec 128) (st : XReg) : MachineData :=
  { s with
    excl := .openAccess
    dmem := Mem.storeInt s.dmem A 16 x.toInt
    regs := s.regs.setXReg st 0 }

/-- The state after a failing store-exclusive. -/
abbrev failD (s : MachineData) (st : XReg) : MachineData :=
  { s with excl := .openAccess, regs := s.regs.setXReg st 1 }

/-- **The pair store and the back edge**, `st{l}xp st, X, [a]; cbnz st, retry` at `K` and
`K + 1`, ending the program, with `retry` its first directive, for an invariant `J` of the data:
a pass reaches the end, where `J`, `Q` and `Agree` must hold of the passing state, and a failure
returns to a head (`H`) with less budget. -/
theorem pairTail (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    {K : Nat} {rel : Bool} {st a : XReg} {X : Pair} {retry : Kraken.Label} {c : Clobbers}
    {s₀ : MachineData} {J Q H : MachineData → Prop} {n : Nat} {s : MachineData}
    {A : BitVec 64} {v : BitVec 128} {F : DataMem → Prop}
    (hk1 : p[K]? = some (stxp rel st X a)) (hk2 : p[K + 1]? = some (cbnzW st retry))
    (hlen : p.length = K + 2) (hret : p[0]? = some (.label retry)) (hl : st ≠ X.lo)
    (hh : st ≠ X.hi) (hsa : st ≠ a) (hA : xval s a = A) (htag : tagged A = false)
    (hal : Aligned A 16) (hm : s.dmem =⋆ Cell .W128 A v ⋆ F) (hkn : Known s A 16)
    (hres : Reserved (baseOf a) 16 true s) (hJ : J s)
    (hpass : J (passD s A (pval s X) st) ∧ Q (passD s A (pval s X) st) ∧
      c.Agree s₀ (passD s A (pval s X) st))
    (hfail : J (failD s st) ∧ H (failD s st)) :
    Seg R p (atEnd (M := machine) p l) (fun t => J t.data)
      (LoopExit p c s₀ (fun t => Q t.data) (fun t => t.pc = p.toExecutable.addrOf 0 ∧ H t.data)
        n) (⟨s, p.toExecutable.addrOf K⟩, n) := by
  have hΦ : DownClosed (LoopExit p c s₀ (fun t => Q t.data)
      (fun t => t.pc = p.toExecutable.addrOf 0 ∧ H t.data) n) := LoopExit.downClosed
  refine SegStep.stxp16 hk1 hl hh hsa hA htag hal hm hkn hres hJ ?_ ?_
  · have e2 : passSt s (reg .W32 st) A 16 (pval s X) = passD s A (pval s X) st := by
      simp [passSt, reg, setRegOrZr_low_reg]
    rw [e2]
    obtain ⟨hJ2, hQ2, hag2⟩ := hpass
    refine segCond (k := K + 1) hk2 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) hJ2
      (fun h => absurd ?_ h) (fun _ => ?_)
    · simp only [xval, xval_setXReg_self]; rfl
    · refine .done _ ⟨hJ2, Or.inl ⟨?_, hQ2, hag2⟩⟩
      show _ = addrIn p l p.length
      rw [hlen]
  · intro k' hn
    have e3 : failSt s (reg .W32 st) = failD s st := by
      simp [failSt, reg, setRegOrZr_low_reg]
    rw [e3]
    obtain ⟨hJ3, hH3⟩ := hfail
    refine segCond (k := K + 1) hk2 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) hJ3
      (fun _ => ?_) (fun h => absurd ?_ h)
    · rw [label!_eq_addrOf hret]
      exact .done _ ⟨hJ3, Or.inr ⟨⟨rfl, hH3⟩, by omega⟩⟩
    · simp only [xval, xval_setXReg_self]; decide

/-! ## The 16-byte load -/

section Load

variable {o : Order} {a st : XReg} {dst : Pair} {retry : Kraken.Label} {c : Clobbers}

/-- **One iteration of the 16-byte load loop**, from its head with budget `n`. -/
theorem load16_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = load16Loop o a dst st retry) (hn : [a, dst.lo, dst.hi, st].Nodup)
    (hlo : dst.lo ∈ c.xregs) (hhi : dst.hi ∈ c.xregs) (hst : st ∈ c.xregs)
    (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) (x : MachineState)
    (hx : x.pc = p.toExecutable.addrOf 0 ∧ Load16Head c a s₀ x.data) :
    Seg R p (atEnd (M := machine) p l) (Load16Inv c s₀)
      (LoopExit p c s₀ (fun t => Load16Post g dst s₀ t.data)
        (fun t => t.pc = p.toExecutable.addrOf 0 ∧ Load16Head c a s₀ t.data) n) (x, n) := by
  subst hp
  obtain ⟨⟨htag, hal, hkn⟩, hm₀⟩ := hpre
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hmem, hag⟩ := hx
  dsimp only at hpc hA hmem hag
  subst hpc
  have h01 : a ≠ dst.lo := ne_of_nodup hn (i := 0) (j := 1) rfl rfl (by decide)
  have h02 : a ≠ dst.hi := ne_of_nodup hn (i := 0) (j := 2) rfl rfl (by decide)
  have h03 : a ≠ st := ne_of_nodup hn (i := 0) (j := 3) rfl rfl (by decide)
  have h12 : dst.lo ≠ dst.hi := ne_of_nodup hn (i := 1) (j := 2) rfl rfl (by decide)
  have h13 : dst.lo ≠ st := ne_of_nodup hn (i := 1) (j := 3) rfl rfl (by decide)
  have h23 : dst.hi ≠ st := ne_of_nodup hn (i := 2) (j := 3) rfl rfl (by decide)
  obtain ⟨hd, hu⟩ := memory_eq_iff.mp hmem
  have hm : s.dmem =⋆ Cell .W128 (xval s₀ a) g.v ⋆ g.F := hd ▸ hm₀
  refine SegStep.label (k := 0) rfl ?_
  refine segNext (k := 1) rfl (ldxp_instr ..) LoopExit.downClosed
    (fun _ _ _ => by rw [Interp.ldxp_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hm) h12, hA])
    ⟨hmem, hag⟩ ?_
  have hag1 := Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hexcl
    (.exclusiveAccess ⟨xval s₀ a, 16, true, true⟩)) hlo (lo g.v)) hhi (hi g.v)
  refine pairTail (K := 2) (J := fun d => memory d = memory s₀ ∧ c.Agree s₀ d)
    (Q := Load16Post g dst s₀) (H := Load16Head c a s₀) R rfl rfl rfl rfl h13.symm h23.symm h03.symm
    (by simpa [xval, h01, h02] using hA) htag hal hm (Known.of_unknownMem hu hkn)
    (by simp only [Reserved, eval_baseOf, tagChecked_baseOf]; simp [xval, h01, h02, hA])
    ⟨hmem, hag1⟩ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ ⟨⟨hmem, ?_⟩, ?_, hmem, ?_⟩
  -- The passing store-exclusive stores the loaded value back: memory is unchanged.
  all_goals first
    | (refine memory_eq_iff.mpr ⟨?_, hu⟩
       simp only [pval, xval, xval_setXReg_self, xval_setXReg_ne _ _ h12, pair_hi_lo]
       exact (cell_storeInt_self hm).trans hd)
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.dmem
        (Clobbers.Agree.excl hag1 hexcl .openAccess) _) hst 0
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.excl hag1 hexcl .openAccess) hst 1
    | simpa [xval, h01, h02, h03] using hA
    | (simp [pval, xval, h12, h13, h23]; done)

/-- **The 16-byte load loop's budgeted run.** -/
theorem load16Loop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program}
    [l : WellFormedLayout p] (hp : p = load16Loop o a dst st retry)
    (hn : [a, dst.lo, dst.hi, st].Nodup) (hlo : dst.lo ∈ c.xregs) (hhi : dst.hi ∈ c.xregs)
    (hst : st ∈ c.xregs) (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (Load16Inv c s₀)
      (fun y => atEnd (M := machine) p l y.1 ∧ Load16Post g dst s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) :=
  retry_eventually (I := Load16Inv c s₀)
    (Head := fun x => x.pc = p.toExecutable.addrOf 0 ∧ Load16Head c a s₀ x.data)
    (post := fun t => atEnd (M := machine) p l t ∧ Load16Post g dst s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => load16_body R hp hn hlo hhi hst hexcl hpre n x hx) n _
    ⟨rfl, rfl, rfl, Clobbers.Agree.refl _ _⟩

end Load

/-! ## The 16-byte store and exchange loops -/

section Swap

variable {o : Order} {a st t : XReg} {src res : Pair} {retry : Kraken.Label} {c : Clobbers}

/-- **One iteration of the 16-byte exchange loop**. -/
theorem swap16_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = swap16Loop o a src res st retry)
    (hn : [a, src.lo, src.hi, res.lo, res.hi, st].Nodup) (hlo : res.lo ∈ c.xregs)
    (hhi : res.hi ∈ c.xregs) (hst : st ∈ c.xregs) (hslo : src.lo ∉ c.xregs)
    (hshi : src.hi ∉ c.xregs) (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) 16) (n : Nat)
    (x : MachineState) (hx : CellAt p 0 .W128 c a s₀ g x) :
    Seg R p (atEnd (M := machine) p l) (LoopInv .W128 c a s₀ g)
      (LoopExit p c s₀ (fun t => Exchange16Post g a src res s₀ t.data)
        (CellAt p 0 .W128 c a s₀ g) n) (x, n) := by
  subst hp
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hkn hm hag
  subst hpc
  have h03 : a ≠ res.lo := ne_of_nodup hn (i := 0) (j := 3) rfl rfl (by decide)
  have h04 : a ≠ res.hi := ne_of_nodup hn (i := 0) (j := 4) rfl rfl (by decide)
  have h05 : a ≠ st := ne_of_nodup hn (i := 0) (j := 5) rfl rfl (by decide)
  have h13 : src.lo ≠ res.lo := ne_of_nodup hn (i := 1) (j := 3) rfl rfl (by decide)
  have h14 : src.lo ≠ res.hi := ne_of_nodup hn (i := 1) (j := 4) rfl rfl (by decide)
  have h15 : src.lo ≠ st := ne_of_nodup hn (i := 1) (j := 5) rfl rfl (by decide)
  have h23 : src.hi ≠ res.lo := ne_of_nodup hn (i := 2) (j := 3) rfl rfl (by decide)
  have h24 : src.hi ≠ res.hi := ne_of_nodup hn (i := 2) (j := 4) rfl rfl (by decide)
  have h25 : src.hi ≠ st := ne_of_nodup hn (i := 2) (j := 5) rfl rfl (by decide)
  have h34 : res.lo ≠ res.hi := ne_of_nodup hn (i := 3) (j := 4) rfl rfl (by decide)
  have h35 : res.lo ≠ st := ne_of_nodup hn (i := 3) (j := 5) rfl rfl (by decide)
  have h45 : res.hi ≠ st := ne_of_nodup hn (i := 4) (j := 5) rfl rfl (by decide)
  have hsl : (s.regs.getXReg src.lo).toBitVec = (s₀.regs.getXReg src.lo).toBitVec :=
    xval_of_agree hag hslo
  have hsh : (s.regs.getXReg src.hi).toBitVec = (s₀.regs.getXReg src.hi).toBitVec :=
    xval_of_agree hag hshi
  refine SegStep.label (k := 0) rfl ?_
  refine segNext (k := 1) rfl (ldxp_instr ..) LoopExit.downClosed
    (fun _ _ _ => by rw [Interp.ldxp_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hm) h34, hA])
    ⟨⟨_, hm⟩, hag⟩ ?_
  have hag1 := Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hexcl
    (.exclusiveAccess ⟨xval s₀ a, 16, true, true⟩)) hlo (lo g.v)) hhi (hi g.v)
  refine pairTail (K := 2) (J := fun d => ObjFrame .W128 (xval s₀ a) g.F d ∧ c.Agree s₀ d)
    (Q := Exchange16Post g a src res s₀) (H := CellHead .W128 c a s₀ g) R rfl rfl rfl rfl
    h15.symm h25.symm h05.symm (by simpa [xval, h03, h04] using hA) htag hal hm
    (Known.of_unknownMem rfl hkn)
    (by simp only [Reserved, eval_baseOf, tagChecked_baseOf]; simp [xval, h03, h04, hA])
    ⟨⟨_, hm⟩, hag1⟩ ⟨⟨⟨_, cell_store hm _⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    ⟨⟨⟨_, hm⟩, ?_⟩, ?_, Known.of_unknownMem rfl hkn, hm, ?_⟩
  all_goals first
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.dmem
        (Clobbers.Agree.excl hag1 hexcl .openAccess) _) hst 0
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.excl hag1 hexcl .openAccess) hst 1
    | simpa [xval, h03, h04, h05] using hA
    | (have := cell_store hm (pval { s with
          excl := .exclusiveAccess ⟨xval s₀ a, 16, true, true⟩
          regs := (s.regs.setXReg res.lo (lo g.v)).setXReg res.hi (hi g.v) } src)
       simp only [pval, xval, xval_setXReg_ne _ _ h13, xval_setXReg_ne _ _ h14,
         xval_setXReg_ne _ _ h23, xval_setXReg_ne _ _ h24, hsl, hsh] at this ⊢
       exact this)
    | (simp [pval, xval, h34, h35, h45]; done)

/-- **The 16-byte exchange loop's budgeted run.** -/
theorem swap16Loop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program}
    [l : WellFormedLayout p] (hp : p = swap16Loop o a src res st retry)
    (hn : [a, src.lo, src.hi, res.lo, res.hi, st].Nodup) (hlo : res.lo ∈ c.xregs)
    (hhi : res.hi ∈ c.xregs) (hst : st ∈ c.xregs) (hslo : src.lo ∉ c.xregs)
    (hshi : src.hi ∉ c.xregs) (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (LoopInv .W128 c a s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ Exchange16Post g a src res s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  exact retry_eventually (I := LoopInv .W128 c a s₀ g) (Head := CellAt p 0 .W128 c a s₀ g)
    (post := fun t => atEnd (M := machine) p l t ∧ Exchange16Post g a src res s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => swap16_body R hp hn hlo hhi hst hslo hshi hexcl htag hal n x hx) n _
    ⟨rfl, rfl, hkn, hm, Clobbers.Agree.refl _ _⟩

/-- **One iteration of the 16-byte store loop**: `ld{a}xp xzr, t, [a]` takes the reservation
(and the high half into `t`), then the store of `src`. -/
theorem store16_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = store16Loop o a src t st retry) (hn : [a, src.lo, src.hi, t, st].Nodup)
    (ht : t ∈ c.xregs) (hst : st ∈ c.xregs) (hslo : src.lo ∉ c.xregs)
    (hshi : src.hi ∉ c.xregs) (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) 16) (n : Nat)
    (x : MachineState) (hx : CellAt p 0 .W128 c a s₀ g x) :
    Seg R p (atEnd (M := machine) p l) (LoopInv .W128 c a s₀ g)
      (LoopExit p c s₀ (fun t => Store16Post g a src s₀ t.data)
        (CellAt p 0 .W128 c a s₀ g) n) (x, n) := by
  subst hp
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hkn hm hag
  subst hpc
  have h03 : a ≠ t := ne_of_nodup hn (i := 0) (j := 3) rfl rfl (by decide)
  have h04 : a ≠ st := ne_of_nodup hn (i := 0) (j := 4) rfl rfl (by decide)
  have h13 : src.lo ≠ t := ne_of_nodup hn (i := 1) (j := 3) rfl rfl (by decide)
  have h14 : src.lo ≠ st := ne_of_nodup hn (i := 1) (j := 4) rfl rfl (by decide)
  have h23 : src.hi ≠ t := ne_of_nodup hn (i := 2) (j := 3) rfl rfl (by decide)
  have h24 : src.hi ≠ st := ne_of_nodup hn (i := 2) (j := 4) rfl rfl (by decide)
  have hsl : (s.regs.getXReg src.lo).toBitVec = (s₀.regs.getXReg src.lo).toBitVec :=
    xval_of_agree hag hslo
  have hsh : (s.regs.getXReg src.hi).toBitVec = (s₀.regs.getXReg src.hi).toBitVec :=
    xval_of_agree hag hshi
  refine SegStep.label (k := 0) rfl ?_
  refine segNext (k := 1) rfl (ldxp_instr ..) LoopExit.downClosed
    (fun _ _ _ => by rw [Interp.ldxpZ_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hm), hA])
    ⟨⟨_, hm⟩, hag⟩ ?_
  have hag1 := Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hexcl
    (.exclusiveAccess ⟨xval s₀ a, 16, true, true⟩)) ht (hi g.v)
  refine pairTail (K := 2) (J := fun d => ObjFrame .W128 (xval s₀ a) g.F d ∧ c.Agree s₀ d)
    (Q := Store16Post g a src s₀) (H := CellHead .W128 c a s₀ g) R rfl rfl rfl rfl
    h14.symm h24.symm h04.symm (by simpa [xval, h03] using hA) htag hal hm
    (Known.of_unknownMem rfl hkn)
    (by simp only [Reserved, eval_baseOf, tagChecked_baseOf]; simp [xval, h03, hA])
    ⟨⟨_, hm⟩, hag1⟩ ⟨⟨⟨_, cell_store hm _⟩, ?_⟩, ?_, ?_⟩
    ⟨⟨⟨_, hm⟩, ?_⟩, ?_, Known.of_unknownMem rfl hkn, hm, ?_⟩
  all_goals first
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.dmem
        (Clobbers.Agree.excl hag1 hexcl .openAccess) _) hst 0
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.excl hag1 hexcl .openAccess) hst 1
    | simpa [xval, h03, h04] using hA
    | (have := cell_store hm (pval { s with
          excl := .exclusiveAccess ⟨xval s₀ a, 16, true, true⟩
          regs := s.regs.setXReg t (hi g.v) } src)
       simp only [pval, xval, xval_setXReg_ne _ _ h13, xval_setXReg_ne _ _ h23, hsl, hsh]
         at this ⊢
       exact this)

/-- **The 16-byte store loop's budgeted run.** -/
theorem store16Loop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program}
    [l : WellFormedLayout p] (hp : p = store16Loop o a src t st retry)
    (hn : [a, src.lo, src.hi, t, st].Nodup) (ht : t ∈ c.xregs) (hst : st ∈ c.xregs)
    (hslo : src.lo ∉ c.xregs) (hshi : src.hi ∉ c.xregs) (hexcl : c.excl = true)
    {s₀ : MachineData} {g : CellG .W128} (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (LoopInv .W128 c a s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ Store16Post g a src s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  exact retry_eventually (I := LoopInv .W128 c a s₀ g) (Head := CellAt p 0 .W128 c a s₀ g)
    (post := fun t => atEnd (M := machine) p l t ∧ Store16Post g a src s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => store16_body R hp hn ht hst hslo hshi hexcl htag hal n x hx) n _
    ⟨rfl, rfl, hkn, hm, Clobbers.Agree.refl _ _⟩

end Swap

/-! ## The 16-byte fetch-op loop -/

/-- `op16`'s writes keep `Agree` under clobbers naming `tmp`, and the flags when it sets them. -/
theorem _root_.AArch64Asm.Clobbers.Agree.op16 {c : Clobbers} {s₀ s : MachineData} {op : RmwOp}
    {tmp res src : Pair} {rg : Reg64s} (h : c.Agree s₀ s) (hl : tmp.lo ∈ c.xregs)
    (hh : tmp.hi ∈ c.xregs) (hz : op = .add ∨ op = .sub → c.nzcv = true)
    (ho : PairOut tmp rg s.regs) :
    c.Agree s₀ { s with regs := rg, status := op16Flags op s res src } := by
  have h' : c.Agree s₀ { s with status := op16Flags op s res src } := by
    cases op
    · exact h.status (hz (.inl rfl)) _
    · exact h.status (hz (.inr rfl)) _
    all_goals exact h
  exact h'.pairOut hl hh ho

section Rmw

variable {op : RmwOp} {o : Order} {a st : XReg} {src res tmp : Pair} {retry : Kraken.Label}
  {c : Clobbers}

/-- **One iteration of the 16-byte fetch-op loop**: `ld{a}xp res`, `op16` (the invariant at each
of its intermediate states), then the store of `tmp` and the back edge. -/
theorem rmw16_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = rmw16Loop op o a src res tmp st retry)
    (hn : [a, src.lo, src.hi, res.lo, res.hi, tmp.lo, tmp.hi, st].Nodup)
    (hlo : res.lo ∈ c.xregs) (hhi : res.hi ∈ c.xregs) (htlo : tmp.lo ∈ c.xregs)
    (hthi : tmp.hi ∈ c.xregs) (hst : st ∈ c.xregs) (hslo : src.lo ∉ c.xregs)
    (hshi : src.hi ∉ c.xregs) (hz : op = .add ∨ op = .sub → c.nzcv = true)
    (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) 16) (n : Nat)
    (x : MachineState) (hx : CellAt p 0 .W128 c a s₀ g x) :
    Seg R p (atEnd (M := machine) p l) (LoopInv .W128 c a s₀ g)
      (LoopExit p c s₀ (fun t => FetchOp16Post op g a src res s₀ t.data)
        (CellAt p 0 .W128 c a s₀ g) n) (x, n) := by
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hkn hm hag
  subst hpc
  have h03 : a ≠ res.lo := ne_of_nodup hn (i := 0) (j := 3) rfl rfl (by decide)
  have h04 : a ≠ res.hi := ne_of_nodup hn (i := 0) (j := 4) rfl rfl (by decide)
  have h05 : a ≠ tmp.lo := ne_of_nodup hn (i := 0) (j := 5) rfl rfl (by decide)
  have h06 : a ≠ tmp.hi := ne_of_nodup hn (i := 0) (j := 6) rfl rfl (by decide)
  have h07 : a ≠ st := ne_of_nodup hn (i := 0) (j := 7) rfl rfl (by decide)
  have h13 : src.lo ≠ res.lo := ne_of_nodup hn (i := 1) (j := 3) rfl rfl (by decide)
  have h14 : src.lo ≠ res.hi := ne_of_nodup hn (i := 1) (j := 4) rfl rfl (by decide)
  have h23 : src.hi ≠ res.lo := ne_of_nodup hn (i := 2) (j := 3) rfl rfl (by decide)
  have h24 : src.hi ≠ res.hi := ne_of_nodup hn (i := 2) (j := 4) rfl rfl (by decide)
  have h25 : src.hi ≠ tmp.lo := ne_of_nodup hn (i := 2) (j := 5) rfl rfl (by decide)
  have h34 : res.lo ≠ res.hi := ne_of_nodup hn (i := 3) (j := 4) rfl rfl (by decide)
  have h35 : res.lo ≠ tmp.lo := ne_of_nodup hn (i := 3) (j := 5) rfl rfl (by decide)
  have h36 : res.lo ≠ tmp.hi := ne_of_nodup hn (i := 3) (j := 6) rfl rfl (by decide)
  have h37 : res.lo ≠ st := ne_of_nodup hn (i := 3) (j := 7) rfl rfl (by decide)
  have h45 : res.hi ≠ tmp.lo := ne_of_nodup hn (i := 4) (j := 5) rfl rfl (by decide)
  have h46 : res.hi ≠ tmp.hi := ne_of_nodup hn (i := 4) (j := 6) rfl rfl (by decide)
  have h47 : res.hi ≠ st := ne_of_nodup hn (i := 4) (j := 7) rfl rfl (by decide)
  have h56 : tmp.lo ≠ tmp.hi := ne_of_nodup hn (i := 5) (j := 6) rfl rfl (by decide)
  have h57 : tmp.lo ≠ st := ne_of_nodup hn (i := 5) (j := 7) rfl rfl (by decide)
  have h67 : tmp.hi ≠ st := ne_of_nodup hn (i := 6) (j := 7) rfl rfl (by decide)
  have hr : Op16Regs tmp res src := ⟨h56, h45.symm, h25.symm⟩
  have hsl : (s.regs.getXReg src.lo).toBitVec = (s₀.regs.getXReg src.lo).toBitVec :=
    xval_of_agree hag hslo
  have hsh : (s.regs.getXReg src.hi).toBitVec = (s₀.regs.getXReg src.hi).toBitVec :=
    xval_of_agree hag hshi
  have hget : ∀ i (h : i < (op16 op tmp res src).length),
      p[2 + i]? = some (op16 op tmp res src)[i] := by
    intro i h; subst hp
    rw [Nat.add_comm]
    simp only [rmw16Loop, List.cons_append, List.nil_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  have hk1 : p[2 + (op16 op tmp res src).length]? = some (stxp (rel o) st tmp a) := by
    subst hp
    rw [show 2 + (op16 op tmp res src).length = (op16 op tmp res src).length + 1 + 1 by omega]
    simp only [rmw16Loop, List.cons_append, List.nil_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  have hk2 : p[2 + (op16 op tmp res src).length + 1]? = some (cbnzW st retry) := by
    subst hp
    rw [show 2 + (op16 op tmp res src).length + 1 =
      (op16 op tmp res src).length + 1 + 1 + 1 by omega]
    simp only [rmw16Loop, List.cons_append, List.nil_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]; simp
  have hlen : p.length = 2 + (op16 op tmp res src).length + 2 := by
    subst hp; simp [rmw16Loop]; omega
  refine SegStep.label (k := 0) (by subst hp; rfl) ?_
  refine segNext (k := 1) (by subst hp; rfl) (ldxp_instr ..) LoopExit.downClosed
    (fun _ _ _ => by rw [Interp.ldxp_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hm) h34, hA])
    ⟨⟨_, hm⟩, hag⟩ ?_
  have hag1 := Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hexcl
    (.exclusiveAccess ⟨xval s₀ a, 16, true, true⟩)) hlo (lo g.v)) hhi (hi g.v)
  refine SegStep.op16 (k := 2) hr LoopExit.downClosed hget ⟨⟨_, hm⟩, hag1⟩
    (fun _ _ _ rg ho => ⟨⟨_, hm⟩, hag1.op16 htlo hthi hz ho⟩) fun rg ho hv => ?_
  have hag2 := hag1.op16 (res := res) (src := src) htlo hthi hz ho
  have hrg : ∀ r, r ≠ tmp.lo → r ≠ tmp.hi →
      (rg.getXReg r).toBitVec = (((s.regs.setXReg res.lo (lo g.v)).setXReg res.hi
        (hi g.v)).getXReg r).toBitVec := fun r h1 h2 => by rw [ho.1 r h1 h2]
  have hA2 : (rg.getXReg a).toBitVec = xval s₀ a := by
    rw [hrg a h05 h06]; simpa [xval, h03, h04] using hA
  have hval : pvalR rg tmp = op.apply g.v (pval s₀ src) := by
    rw [hv]
    simp only [pval, xval, xval_setXReg_self, xval_setXReg_ne _ _ h34,
      xval_setXReg_ne _ _ h13, xval_setXReg_ne _ _ h14, xval_setXReg_ne _ _ h23,
      xval_setXReg_ne _ _ h24, hsl, hsh, pair_hi_lo]
  refine pairTail (K := 2 + (op16 op tmp res src).length)
    (J := fun d => ObjFrame .W128 (xval s₀ a) g.F d ∧ c.Agree s₀ d)
    (Q := FetchOp16Post op g a src res s₀) (H := CellHead .W128 c a s₀ g) R hk1 hk2 hlen
    (by subst hp; rfl) h57.symm h67.symm h07.symm hA2 htag hal hm
    (Known.of_unknownMem rfl hkn)
    (store_sees_reservation (s := { s with
        excl := .exclusiveAccess ⟨xval s₀ a, 16, true, true⟩
        regs := (s.regs.setXReg res.lo (lo g.v)).setXReg res.hi (hi g.v) })
      (by simp only [Reserved, eval_baseOf, tagChecked_baseOf]; simp [xval, h03, h04, hA]) rfl
      (by simp only [baseOf, getRegOrSp_low_reg]; rw [ho.1 a h05 h06]))
    ⟨⟨_, hm⟩, hag2⟩ ⟨⟨⟨_, cell_store hm _⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    ⟨⟨⟨_, hm⟩, ?_⟩, ?_, Known.of_unknownMem rfl hkn, hm, ?_⟩
  case refine_2 =>
    show (Cell .W128 (xval s₀ a) _ ⋆ g.F) (Mem.storeInt s.dmem (xval s₀ a) 16 (pvalR rg tmp).toInt)
    rw [hval]; exact cell_store hm _
  all_goals first
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.dmem
        (Clobbers.Agree.excl hag2 hexcl .openAccess) _) hst 0
    | exact Clobbers.Agree.setXReg (Clobbers.Agree.excl hag2 hexcl .openAccess) hst 1
    | (simp only [xval]; rw [xval_setXReg_ne _ _ h07]; exact hA2)
    | (simp only [pval, xval, xval_setXReg_ne _ _ h37, xval_setXReg_ne _ _ h47]
       rw [hrg _ h35 h36, hrg _ h45 h46]
       simp [h34])

/-- **The 16-byte fetch-op loop's budgeted run.** -/
theorem rmw16Loop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program}
    [l : WellFormedLayout p] (hp : p = rmw16Loop op o a src res tmp st retry)
    (hn : [a, src.lo, src.hi, res.lo, res.hi, tmp.lo, tmp.hi, st].Nodup)
    (hlo : res.lo ∈ c.xregs) (hhi : res.hi ∈ c.xregs) (htlo : tmp.lo ∈ c.xregs)
    (hthi : tmp.hi ∈ c.xregs) (hst : st ∈ c.xregs) (hslo : src.lo ∉ c.xregs)
    (hshi : src.hi ∉ c.xregs) (hz : op = .add ∨ op = .sub → c.nzcv = true)
    (hexcl : c.excl = true) {s₀ : MachineData} {g : CellG .W128}
    (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (LoopInv .W128 c a s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ FetchOp16Post op g a src res s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  exact retry_eventually (I := LoopInv .W128 c a s₀ g) (Head := CellAt p 0 .W128 c a s₀ g)
    (post := fun t => atEnd (M := machine) p l t ∧ FetchOp16Post op g a src res s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => rmw16_body R hp hn hlo hhi htlo hthi hst hslo hshi hz hexcl htag hal n x hx)
    n _ ⟨rfl, rfl, hkn, hm, Clobbers.Agree.refl _ _⟩

end Rmw

/-! ## The 16-byte compare-exchange loop -/

set_option hygiene false in
/-- Two role registers differ: rewrite one into the other in the roles' `Nodup`, `hn`. -/
local macro "distinct" : tactic =>
  `(tactic| (intro he; rw [he] at hn; simp [List.nodup_cons] at hn))

section Seg

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [l : WellFormedLayout p] {k : Nat}
  {I : MachineState → Prop} {Φ : MachineState × Nat → Prop} {s : MachineData} {n : Nat}

/-- `cmpP x y` under a budget: the flags `cmpPFlags`, with the invariant after its first
instruction. -/
theorem segCmp16 {x y : Pair} (hk0 : p[k]? = some (Interp.cmpLo x y))
    (hk1 : p[k + 1]? = some (Interp.ccmpHi x y)) (hΦ : DownClosed Φ)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (hmid : I ⟨{ s with
      status := StatusFlags.subs (xval s x.lo - xval s y.lo) (xval s x.lo) (xval s y.lo) },
      p.toExecutable.addrOf (k + 1)⟩)
    (h : Seg R p (atEnd (M := machine) p l) I Φ
      (⟨{ s with status := cmpPFlags s x y }, p.toExecutable.addrOf (k + 2)⟩, n)) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cmpLo_eq) hI ?_
  refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.ccmpHi_eq) hmid ?_
  rw [← Interp.cmpP_status] at h
  exact h

/-- The two `csel d, a, b, eq` of a pair under a budget: `d` gets `a` when Z is set, else `b`,
with the invariant after the first. -/
theorem segCsel16 {d x y : Pair} (hk0 : p[k]? = some (Interp.cselEq d.lo x.lo y.lo))
    (hk1 : p[k + 1]? = some (Interp.cselEq d.hi x.hi y.hi)) (hΦ : DownClosed Φ)
    (hdx : d.lo ≠ x.hi) (hdy : d.lo ≠ y.hi) (hdd : d.lo ≠ d.hi)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (hmid : ∀ rg : Reg64s, PairOut d rg s.regs →
      I ⟨{ s with regs := rg }, p.toExecutable.addrOf (k + 1)⟩)
    (h : ∀ rg : Reg64s, PairOut d rg s.regs →
      pvalR rg d = (if s.status.z then pval s x else pval s y) →
      Seg R p (atEnd (M := machine) p l) I Φ
        (⟨{ s with regs := rg }, p.toExecutable.addrOf (k + 2)⟩, n)) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cselEq_eq) hI ?_
  refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cselEq_eq)
    (hmid _ ((PairOut.refl _ _).setLo _)) ?_
  refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
  by_cases hz : s.status.z <;>
    simp [pvalR, pval, xval, hz, xval_setXReg_ne _ _ hdx.symm, xval_setXReg_ne _ _ hdy.symm,
      xval_setXReg_ne _ _ hdd]

end Seg

section Cas

variable {sOrd : Order} {a e st res : XReg} {des exp obs new : Pair}
  {retry done : Kraken.Label} {c : Clobbers}

/-- What the 16-byte compare-exchange loop needs of its clobbers: it writes `exp`, `obs`, `new`,
`st`, `res`, the flags and the monitor, never `des`. -/
structure Cas16Clob (c : Clobbers) (des exp obs new : Pair) (st res : XReg) : Prop where
  explo : exp.lo ∈ c.xregs
  exphi : exp.hi ∈ c.xregs
  obslo : obs.lo ∈ c.xregs
  obshi : obs.hi ∈ c.xregs
  newlo : new.lo ∈ c.xregs
  newhi : new.hi ∈ c.xregs
  st : st ∈ c.xregs
  res : res ∈ c.xregs
  deslo : des.lo ∉ c.xregs
  deshi : des.hi ∉ c.xregs
  nzcv : c.nzcv = true
  excl : c.excl = true

/-- The 16-byte compare-exchange loop's head (`retry`, directive 1): the bases as at entry,
`exp` holding the expected value, the object's bytes not UNKNOWN, both cells, and `Agree`. -/
def Cas16Head (c : Clobbers) (a e : XReg) (exp : Pair) (s₀ : MachineData) (g : CasG .W128)
    (s : MachineData) : Prop :=
  xval s a = xval s₀ a ∧ xval s e = xval s₀ e ∧ pval s exp = g.exp ∧
    Known s (xval s₀ a) 16 ∧
    (s.dmem =⋆ Cell .W128 (xval s₀ a) g.cur ⋆ Cell .W128 (xval s₀ e) g.exp ⋆ g.F) ∧
    c.Agree s₀ s

/-- **One iteration of the 16-byte compare-exchange loop**, from its head: the end with
`Cas16Post` (equal: `b.eq` to `done`; unequal: `stp obs, [e]`), or the head again with less
budget when the store-exclusive fails, on the equal and the unequal path alike. -/
theorem cas16_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = cas16Loop sOrd a e des exp obs new st res retry done)
    (hn : [a, e, des.lo, des.hi, exp.lo, exp.hi, obs.lo, obs.hi, new.lo, new.hi, st, res].Nodup)
    (hc : Cas16Clob c des exp obs new st res) {s₀ : MachineData} {g : CasG .W128}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) 16) (n : Nat)
    (x : MachineState) (hx : x.pc = p.toExecutable.addrOf 1 ∧ Cas16Head c a e exp s₀ g x.data) :
    Seg R p (atEnd (M := machine) p l) (CasInv .W128 c a e s₀ g)
      (LoopExit p c s₀ (fun t => Cas16Post g a e des obs res s₀ t.data)
        (fun t => t.pc = p.toExecutable.addrOf 1 ∧ Cas16Head c a e exp s₀ g t.data) n)
      (x, n) := by
  subst hp
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hE, hx, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hE hx hkn hm hag
  subst hpc
  have hΦ : DownClosed (LoopExit (cas16Loop sOrd a e des exp obs new st res retry done) c s₀
      (fun t => Cas16Post g a e des obs res s₀ t.data) (fun t => t.pc =
        (cas16Loop sOrd a e des exp obs new st res retry done).toExecutable.addrOf 1 ∧
        Cas16Head c a e exp s₀ g t.data) n) := LoopExit.downClosed
  have hmA : s.dmem =⋆ Cell .W128 (xval s₀ a) g.cur ⋆ (Cell .W128 (xval s₀ e) g.exp ⋆ g.F) := by
    rw [← sep_assoc]; exact hm
  have hol : obs.lo ≠ obs.hi := by distinct
  refine SegStep.label (k := 1) rfl ?_
  -- `ld{a}xp obs, [a]`: `obs` gets `cur`, the monitor the pair reservation.
  refine segNext (k := 2) rfl (ldxp_instr ..) hΦ (fun _ _ _ => by
      rw [Interp.ldxp_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hmA) hol, hA])
    ⟨⟨_, _, hm⟩, hag⟩ ?_
  let s1 : MachineData := { s with
    excl := .exclusiveAccess ⟨xval s₀ a, 16, true, true⟩
    regs := (s.regs.setXReg obs.lo (lo g.cur)).setXReg obs.hi (hi g.cur) }
  have hag1 : c.Agree s₀ s1 := Clobbers.Agree.setXReg (Clobbers.Agree.setXReg
    (Clobbers.Agree.excl hag hc.excl (.exclusiveAccess ⟨xval s₀ a, 16, true, true⟩))
    hc.obslo (lo g.cur)) hc.obshi (hi g.cur)
  have hs1 : ∀ r, r ≠ obs.lo → r ≠ obs.hi → xval s1 r = xval s r := fun r h1 h2 => by
    simp only [s1, xval, xval_setXReg_ne _ _ h1, xval_setXReg_ne _ _ h2]
  have hobs1 : pval s1 obs = g.cur := pvalR_set_pair _ _ hol _
  have hexp1 : pval s1 exp = g.exp := by
    rw [← hx]; simp only [pval]
    rw [hs1 _ (by distinct) (by distinct), hs1 _ (by distinct) (by distinct)]
  have hdes1 : pval s1 des = pval s₀ des := by
    simp only [pval]
    rw [hs1 _ (by distinct) (by distinct), hs1 _ (by distinct) (by distinct),
      xval_of_agree hag hc.deslo, xval_of_agree hag hc.deshi]
  have hres1 : Reserved (baseOf a) 16 true s1 := by
    simp only [Reserved, eval_baseOf, tagChecked_baseOf, hs1 a (by distinct) (by distinct), hA]
    rfl
  -- `cmp`/`ccmp`: Z exactly when `cur = exp`.
  refine segCmp16 (k := 3) rfl rfl hΦ ⟨⟨_, _, hm⟩, hag1⟩ ⟨⟨_, _, hm⟩, hag1.status hc.nzcv _⟩ ?_
  let s2 : MachineData := { s1 with status := cmpPFlags s1 obs exp }
  have hag2 : c.Agree s₀ s2 := hag1.status hc.nzcv _
  have hz : s2.status.z = decide (g.cur = g.exp) := by
    show (cmpPFlags s1 obs exp).z = _
    rw [cmpPFlags_z, hobs1, hexp1]
  -- `csel`: `new` gets `des` when equal, else `cur`.
  refine segCsel16 (k := 5) rfl rfl hΦ (by distinct) (by distinct) (by distinct)
    ⟨⟨_, _, hm⟩, hag2⟩ (fun rg ho => ⟨⟨_, _, hm⟩, hag2.pairOut hc.newlo hc.newhi ho⟩)
    fun rg ho hv => ?_
  let s3 : MachineData := { s2 with regs := rg }
  have hag3 : c.Agree s₀ s3 := hag2.pairOut hc.newlo hc.newhi ho
  have hx3 : ∀ r, r ≠ new.lo → r ≠ new.hi → r ≠ obs.lo → r ≠ obs.hi → xval s3 r = xval s r :=
    fun r h1 h2 h3 h4 => by
      show (rg.getXReg r).toBitVec = _
      rw [ho.1 r h1 h2]; exact hs1 r h3 h4
  have hobs3 : pval s3 obs = g.cur := by
    rw [← hobs1]; simp only [pval]
    show pair (rg.getXReg obs.hi).toBitVec (rg.getXReg obs.lo).toBitVec = _
    rw [ho.1 _ (by distinct) (by distinct), ho.1 _ (by distinct) (by distinct)]
  have hnew : pval s3 new = if g.cur = g.exp then pval s₀ des else g.cur := by
    have hz' : (if s2.status.z then pval s2 des else pval s2 obs) =
        if g.cur = g.exp then pval s₀ des else g.cur := by
      rw [hz]
      by_cases h : g.cur = g.exp
      · simp only [h, decide_true, ite_true]; exact hdes1
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact hobs1
    exact hv.trans hz'
  have hA3 : xval s3 a = xval s₀ a := by
    rw [hx3 a (by distinct) (by distinct) (by distinct) (by distinct)]; exact hA
  have hE3 : xval s3 e = xval s₀ e := by
    rw [hx3 e (by distinct) (by distinct) (by distinct) (by distinct)]; exact hE
  have hexp3 : pval s3 exp = g.exp := by
    rw [← hx]; simp only [pval]
    rw [hx3 _ (by distinct) (by distinct) (by distinct) (by distinct),
      hx3 _ (by distinct) (by distinct) (by distinct) (by distinct)]
  -- `st{l}xp st, new, [a]`.
  refine SegStep.stxp16 (k := 7) rfl (by distinct) (by distinct) (by distinct) hA3 htag hal hmA
    hkn (store_sees_reservation hres1 rfl (by
      simp only [baseOf, getRegOrSp_low_reg]
      rw [show rg.getXReg a = s1.regs.getXReg a from ho.1 a (by distinct) (by distinct)]))
    ⟨⟨_, _, hm⟩, hag3⟩ ?_ ?_
  · -- It passed: `st = 0`, the `cbnz` falls through; `cset res, eq`; `b.eq done`.
    have e2 : passSt s3 (reg .W32 st) (xval s₀ a) 16 (pval s3 new) =
        passD s3 (xval s₀ a) (pval s3 new) st := by
      simp [passSt, reg, setRegOrZr_low_reg]
    rw [e2]
    let s4 := passD s3 (xval s₀ a) (pval s3 new) st
    have hm4 : s4.dmem =⋆ Cell .W128 (xval s₀ a) (pval s3 new) ⋆ Cell .W128 (xval s₀ e) g.exp ⋆
        g.F := by
      have := cell_store hmA (pval s3 new)
      rw [← sep_assoc] at this; exact this
    have hag4 : c.Agree s₀ s4 := Clobbers.Agree.setXReg (Clobbers.Agree.dmem
      (Clobbers.Agree.excl hag3 hc.excl .openAccess) _) hc.st 0
    refine segCond (k := 8) rfl ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) ⟨⟨_, _, hm4⟩, hag4⟩
      (fun h => absurd ?_ h) (fun _ => ?_)
    · simp only [xval, xval_setXReg_self]; rfl
    refine segNext (k := 9) rfl ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.csetEq_eq)
      ⟨⟨_, _, hm4⟩, hag4⟩ ?_
    let s5 : MachineData :=
      { s4 with regs := s4.regs.setXReg res (BitVec.ofNat 64 s4.status.z.toNat) }
    have hag5 : c.Agree s₀ s5 := hag4.setXReg hc.res _
    have hx5 : ∀ r, r ≠ res → r ≠ st → xval s5 r = xval s3 r := fun r h1 h2 => by
      simp only [s5, s4, xval, xval_setXReg_ne _ _ h1, xval_setXReg_ne _ _ h2]
    have hobs5 : pval s5 obs = g.cur := by
      rw [← hobs3]; simp only [pval]
      rw [hx5 _ (by distinct) (by distinct), hx5 _ (by distinct) (by distinct)]
    have hres5 : xval s5 res = BitVec.ofNat 64 (decide (g.cur = g.exp)).toNat := by
      simp only [s5, xval, xval_setXReg_self]
      rw [show s4.status = s2.status from rfl, hz]
    refine segCond (k := 10) rfl ⟨_, rfl⟩ hΦ
      (fun _ _ _ => by rw [Interp.bcond_eq, label!_eq_addrOf (j := 12) rfl])
      ⟨⟨_, _, hm4⟩, hag5⟩ (fun heq => ?_) (fun hne => ?_)
    · -- Equal: the object holds `des`, the slot keeps `exp`.
      have hce : g.cur = g.exp := by
        have h2 : CondCode.EQ.interp s2.status = true := heq
        simp only [CondCode.interp] at h2
        rw [hz] at h2; simpa using h2
      refine SegStep.label (k := 12) rfl ?_
      refine .done _ ⟨⟨⟨_, _, hm4⟩, hag5⟩, Or.inl ⟨rfl, ⟨true, ?_, ?_, hobs5⟩, hag5⟩⟩
      · simp only [CasResult, hce, ite_true, true_and]
        rw [hnew] at hm4; simpa only [hce, ite_true] using hm4
      · refine hres5.trans ?_; simp [hce]
    · -- Unequal: `stp obs, [e]` puts `cur` in the slot.
      have hce : g.cur ≠ g.exp := by
        intro h
        have h2 : CondCode.EQ.interp s2.status = false := by simpa using hne
        simp only [CondCode.interp] at h2
        rw [hz] at h2; simp [h] at h2
      have hnew' : pval s3 new = g.cur := by rw [hnew]; simp [hce]
      have hE5 : xval s5 e = xval s₀ e := by
        rw [hx5 e (by distinct) (by distinct)]; exact hE3
      have hmE : s5.dmem =⋆
          Cell .W128 (xval s₀ e) g.exp ⋆ (Cell .W128 (xval s₀ a) g.cur ⋆ g.F) := by
        show (Cell .W128 (xval s₀ e) g.exp ⋆ (Cell .W128 (xval s₀ a) g.cur ⋆ g.F))
          (Mem.storeInt s.dmem (xval s₀ a) 16 (pval s3 new).toInt)
        rw [hnew', show Mem.storeInt s.dmem (xval s₀ a) 16 g.cur.toInt = s.dmem
          from cell_storeInt_self hmA, sep_comm_l, ← sep_assoc]
        exact hm
      have hmE' : s5.dmem =⋆
          Cell .W128 (xval s5 e) g.exp ⋆ (Cell .W128 (xval s₀ a) g.cur ⋆ g.F) := by
        rw [hE5]; exact hmE
      refine segNext (k := 11) rfl ⟨_, rfl⟩ hΦ
        (fun _ _ _ => by rw [Interp.stpP_eq hmE', hE5]) ⟨⟨_, _, hm4⟩, hag5⟩ ?_
      have hm6 := stp_cell hmE (xval s5 obs.lo) (xval s5 obs.hi)
      rw [show pair (xval s5 obs.hi) (xval s5 obs.lo) = g.cur from hobs5, sep_comm_l,
        ← sep_assoc] at hm6
      have hag6 : c.Agree s₀ { s5 with
          dmem := Mem.storeInt (Mem.storeInt s5.dmem (xval s₀ e) 8 (xval s5 obs.lo).toInt)
            (xval s₀ e + BitVec.ofNat 64 8) 8 (xval s5 obs.hi).toInt } := hag5.dmem _
      refine SegStep.label (k := 12) rfl ?_
      refine .done _ ⟨⟨⟨_, _, hm6⟩, hag6⟩, Or.inl ⟨rfl, ⟨false, ?_, ?_, hobs5⟩, hag6⟩⟩
      · simp only [CasResult, Ne.symm hce, ite_false, true_and]; exact hm6
      · refine hres5.trans ?_; simp [hce]
  · -- It failed: `st = 1`, so the `cbnz` jumps back to `retry` with less budget.
    intro k' hn'
    have e3 : failSt s3 (reg .W32 st) = failD s3 st := by
      simp [failSt, reg, setRegOrZr_low_reg]
    rw [e3]
    have hag4 : c.Agree s₀ (failD s3 st) :=
      Clobbers.Agree.setXReg (Clobbers.Agree.excl hag3 hc.excl .openAccess) hc.st 1
    have hx4 : ∀ r, r ≠ st → xval (failD s3 st) r = xval s3 r := fun r h => by
      simp only [xval, xval_setXReg_ne _ _ h]
    refine segCond (k := 8) rfl ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) ⟨⟨_, _, hm⟩, hag4⟩
      (fun _ => ?_) (fun h => absurd ?_ h)
    · rw [label!_eq_addrOf (j := 1) rfl]
      refine .done _ ⟨⟨⟨_, _, hm⟩, hag4⟩, Or.inr ⟨⟨rfl, ?_, ?_, ?_, hkn, hm, hag4⟩, by omega⟩⟩
      · rw [hx4 a (by distinct)]; exact hA3
      · rw [hx4 e (by distinct)]; exact hE3
      · rw [← hexp3]; simp only [pval]
        rw [hx4 _ (by distinct), hx4 _ (by distinct)]
    · simp only [xval, xval_setXReg_self]; decide

/-- **The 16-byte compare-exchange loop's budgeted run**: `ldp exp, [e]`, then the loop from its
head. -/
theorem cas16Loop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program}
    [l : WellFormedLayout p] (hp : p = cas16Loop sOrd a e des exp obs new st res retry done)
    (hn : [a, e, des.lo, des.hi, exp.lo, exp.hi, obs.lo, obs.hi, new.lo, new.hi, st, res].Nodup)
    (hc : Cas16Clob c des exp obs new st res) {s₀ : MachineData} {g : CasG .W128}
    (hpre : g.Holds (xval s₀ a) (xval s₀ e) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (CasInv .W128 c a e s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ Cas16Post g a e des obs res s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  have hmE : s₀.dmem =⋆ Cell .W128 (xval s₀ e) g.exp ⋆ (Cell .W128 (xval s₀ a) g.cur ⋆ g.F) := by
    rw [sep_comm_l, ← sep_assoc]; exact hm
  have hk : p[0]? = some (ldpP exp e) := by subst hp; rfl
  refine segNext (k := 0) hk ⟨_, rfl⟩
    (DownClosed.of_state fun t : MachineState => atEnd (M := machine) p l t ∧
      Cas16Post g a e des obs res s₀ t.data ∧ c.Agree s₀ t.data)
    (fun _ _ _ => Interp.ldpP_eq hmE) ⟨⟨_, _, hm⟩, Clobbers.Agree.refl _ _⟩ ?_
  have hag1 := Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.refl c s₀)
    hc.explo (lo g.exp)) hc.exphi (hi g.exp)
  exact retry_eventually (I := CasInv .W128 c a e s₀ g)
    (Head := fun x => x.pc = p.toExecutable.addrOf 1 ∧ Cas16Head c a e exp s₀ g x.data)
    (post := fun t => atEnd (M := machine) p l t ∧ Cas16Post g a e des obs res s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => cas16_body R hp hn hc htag hal n x hx) n _
    ⟨rfl, by simp only [xval]; rw [xval_setXReg_ne _ _ (by distinct),
        xval_setXReg_ne _ _ (by distinct)],
      by simp only [xval]; rw [xval_setXReg_ne _ _ (by distinct),
        xval_setXReg_ne _ _ (by distinct)],
      pvalR_set_pair _ _ (by distinct) _, hkn, hm, hag1⟩

end Cas

/-! ## The `lse` blocks: plain runs -/

section Lse

open AArch64Asm.Step (Run)

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop} {s₀ s : MachineData} {c : Clobbers}

/-- **The `ldp` guess and its copy**, `ldp res, [a]; retry:; mov cpy, res` at directives 0–3:
`res` and `cpy` both hold the object's value, nothing else changes. -/
theorem caspHead {res cpy : Pair} {a : XReg} {retry : Kraken.Label} {v : BitVec 128}
    {F : DataMem → Prop} (hk0 : p[0]? = some (ldpP res a)) (hk1 : p[1]? = some (.label retry))
    (hk2 : p[2]? = some (Atomic.movR .W64 cpy.lo res.lo))
    (hk3 : p[3]? = some (Atomic.movR .W64 cpy.hi res.hi)) (hrr : res.lo ≠ res.hi)
    (hc1 : cpy.lo ≠ res.lo) (hc2 : cpy.lo ≠ res.hi) (hc3 : cpy.hi ≠ res.lo)
    (hc4 : cpy.hi ≠ res.hi) (hcc : cpy.lo ≠ cpy.hi) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (hag : c.Agree s₀ s) (hrl : res.lo ∈ c.xregs) (hrh : res.hi ∈ c.xregs)
    (hcl : cpy.lo ∈ c.xregs) (hch : cpy.hi ∈ c.xregs)
    (h : ∀ s2 : MachineData, s2.dmem = s.dmem →
      (∀ r, r ≠ res.lo → r ≠ res.hi → r ≠ cpy.lo → r ≠ cpy.hi → xval s2 r = xval s r) →
      pval s2 res = v → pval s2 cpy = v → c.Agree s₀ s2 →
      Run R p post ⟨s2, p.toExecutable.addrOf 4⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  refine Step.ldp16 hk0 hm ?_
  refine AArch64Asm.Step.label (k := 1) hk1 ?_
  refine Step.mov16 (k := 2) hk2 hk3 hc2 ?_
  refine h _ rfl (fun r h1 h2 h3 h4 => ?_) ?_ ?_ ?_
  · simp only [xval, xval_setXReg_ne _ _ h1, xval_setXReg_ne _ _ h2, xval_setXReg_ne _ _ h3,
      xval_setXReg_ne _ _ h4]
  · simp only [pval, xval, xval_setXReg_ne _ _ hc3.symm, xval_setXReg_ne _ _ hc4.symm,
      xval_setXReg_ne _ _ hc1.symm, xval_setXReg_ne _ _ hc2.symm, xval_setXReg_self,
      xval_setXReg_ne _ _ hrr, pair_hi_lo]
  · simp only [pval, xval, xval_setXReg_self, xval_setXReg_ne _ _ hcc, xval_setXReg_ne _ _ hrr,
      pair_hi_lo]
  · exact Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.setXReg
      (Clobbers.Agree.setXReg hag hrl _) hrh _) hcl _) hch _

/-- **The `casp` of a current guess, and the loop's exit**, `casp res, X, [a]; cmp/ccmp res,
cpy; b.ne retry` at `K`–`K + 3`: when `res` and `cpy` hold the object's value, the `casp`
stores `X`, the compare sets Z, and the `b.ne` falls through. -/
theorem caspTail {K j : Nat} {o : AtomicOrder} {res cpy X : Pair} {a : XReg}
    {retry : Kraken.Label} {v : BitVec 128} {F : DataMem → Prop}
    (hk : p[K]? = some (caspIns o res X a)) (hk1 : p[K + 1]? = some (Interp.cmpLo res cpy))
    (hk2 : p[K + 2]? = some (Interp.ccmpHi res cpy))
    (hk3 : p[K + 3]? = some (bcond .NE retry)) (hj : p[j]? = some (.label retry))
    (hrr : res.lo ≠ res.hi) (hc1 : cpy.lo ≠ res.lo) (hc2 : cpy.lo ≠ res.hi)
    (hc3 : cpy.hi ≠ res.lo) (hc4 : cpy.hi ≠ res.hi) (hal : Aligned (xval s a) 16)
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hres : pval s res = v) (hcpy : pval s cpy = v)
    (hag : c.Agree s₀ s) (hrl : res.lo ∈ c.xregs) (hrh : res.hi ∈ c.xregs) (hnz : c.nzcv = true)
    (h : ∀ s3 : MachineData, s3.dmem = Mem.storeInt s.dmem (xval s a) 16 (pval s X).toInt →
      pval s3 res = v → (∀ r, r ≠ res.lo → r ≠ res.hi → xval s3 r = xval s r) →
      c.Agree s₀ s3 → Run R p post ⟨s3, p.toExecutable.addrOf (K + 4)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf K⟩ := by
  refine Step.casp16 hk hal hm (fun _ => ?_) (fun hne => absurd hres.symm hne)
  refine Step.cmp16 hk1 hk2 ?_
  have hres2 : pval { s with
      dmem := Mem.storeInt s.dmem (xval s a) 16 (pval s X).toInt
      regs := (s.regs.setXReg res.lo (lo v)).setXReg res.hi (hi v) } res = v :=
    pvalR_set_pair _ _ hrr _
  have hcpy2 : pval { s with
      dmem := Mem.storeInt s.dmem (xval s a) 16 (pval s X).toInt
      regs := (s.regs.setXReg res.lo (lo v)).setXReg res.hi (hi v) } cpy = v := by
    rw [← hcpy]
    simp only [pval, xval, xval_setXReg_ne _ _ hc3, xval_setXReg_ne _ _ hc4,
      xval_setXReg_ne _ _ hc1, xval_setXReg_ne _ _ hc2]
  refine Step.bcond (j := j) hk3 hj (fun hz => absurd hz ?_) (fun _ => ?_)
  · simp only [CondCode.interp, cmpPFlags_z, hres2, hcpy2, decide_true, Bool.not_true]
    decide
  · refine h _ rfl hres2 (fun r h1 h2 => ?_) ?_
    · simp only [xval, xval_setXReg_ne _ _ h1, xval_setXReg_ne _ _ h2]
    · exact Clobbers.Agree.status (Clobbers.Agree.setXReg (Clobbers.Agree.setXReg
        (Clobbers.Agree.dmem hag _) hrl _) hrh _) hnz _

/-- **The LSE 16-byte load**, `casp{a} dst, dst, [a]`: on a match it stores the value already
there; either way `dst` gets the object's value. -/
theorem load16Casp_spec (o : Order) (a : XReg) (dst : Pair) (c : Clobbers)
    (hlo : dst.lo ∈ c.xregs) (hhi : dst.hi ∈ c.xregs) (h12 : dst.lo ≠ dst.hi) (g : CellG .W128)
    [WellFormedLayout (load16Casp o a dst)] :
    Kraken.FragmentSpec step1 (load16Casp o a dst) (fun s => g.HoldsX (xval s a) s)
      (fun s s' => Load16Post g dst s s' ∧ c.Agree s s') :=
  Block.spec_of_run fun s ⟨⟨_, hal, _⟩, hm⟩ =>
    Step.casp16 (k := 0) rfl hal hm
      (fun heq => .done _ ⟨rfl, ⟨pvalR_set_pair _ _ h12 _, memory_eq_iff.mpr
          ⟨by rw [← heq]; exact cell_storeInt_self hm, rfl⟩⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.dmem
          (Clobbers.Agree.refl _ s) _) hlo _) hhi _⟩)
      (fun _ => .done _ ⟨rfl, ⟨pvalR_set_pair _ _ h12 _, rfl⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.refl _ s) hlo _) hhi _⟩)

/-- **The LSE 16-byte exchange** (and store), `swap16Casp`: one iteration of the `ldp`–`casp`
loop. The object holds `src`'s value, `res` the old one. -/
theorem swap16Casp_spec (o : Order) (a : XReg) (src res cpy : Pair) (retry : Kraken.Label)
    (c : Clobbers) (hn : [a, src.lo, src.hi, res.lo, res.hi, cpy.lo, cpy.hi].Nodup)
    (hrl : res.lo ∈ c.xregs) (hrh : res.hi ∈ c.xregs) (hcl : cpy.lo ∈ c.xregs)
    (hch : cpy.hi ∈ c.xregs) (hnz : c.nzcv = true) (g : CellG .W128)
    [WellFormedLayout (swap16Casp o a src res cpy retry)] :
    Kraken.FragmentSpec step1 (swap16Casp o a src res cpy retry)
      (fun s => g.HoldsX (xval s a) s)
      (fun s s' => Exchange16Post g a src res s s' ∧ c.Agree s s') := by
  apply Block.spec_of_run
  rintro s ⟨⟨_, hal, _⟩, hm⟩
  refine caspHead rfl rfl rfl rfl (by distinct) (by distinct) (by distinct) (by distinct)
    (by distinct) (by distinct) hm (Clobbers.Agree.refl _ s) hrl hrh hcl hch
    fun s2 hd2 hx2 hres2 hcpy2 hag2 => ?_
  have hA2 : xval s2 a = xval s a :=
    hx2 a (by distinct) (by distinct) (by distinct) (by distinct)
  have hsrc2 : pval s2 src = pval s src := by
    simp only [pval]
    rw [hx2 _ (by distinct) (by distinct) (by distinct) (by distinct),
      hx2 _ (by distinct) (by distinct) (by distinct) (by distinct)]
  refine caspTail (K := 4) (j := 1) rfl rfl rfl rfl rfl (by distinct) (by distinct)
    (by distinct) (by distinct) (by distinct) (hA2 ▸ hal) (by rw [hd2, hA2]; exact hm) hres2
    hcpy2 hag2 hrl hrh hnz fun s3 hd3 hres3 _ hag3 => .done _ ⟨rfl, ⟨?_, hres3⟩, hag3⟩
  rw [hd3, hd2, hA2, hsrc2]
  exact cell_store hm _

/-- **The LSE 16-byte fetch-op**, `rmw16Casp`: one iteration of the `ldp`–`casp` loop, with
`op16` between the copy and the `casp` (it keeps `cpy`, since it writes only `tmp`). -/
theorem rmw16Casp_spec (op : RmwOp) (o : Order) (a : XReg) (src res tmp cpy : Pair)
    (retry : Kraken.Label) (c : Clobbers)
    (hn : [a, src.lo, src.hi, res.lo, res.hi, tmp.lo, tmp.hi, cpy.lo, cpy.hi].Nodup)
    (hrl : res.lo ∈ c.xregs) (hrh : res.hi ∈ c.xregs) (htl : tmp.lo ∈ c.xregs)
    (hth : tmp.hi ∈ c.xregs) (hcl : cpy.lo ∈ c.xregs) (hch : cpy.hi ∈ c.xregs)
    (hnz : c.nzcv = true) (g : CellG .W128)
    [WellFormedLayout (rmw16Casp op o a src res tmp cpy retry)] :
    Kraken.FragmentSpec step1 (rmw16Casp op o a src res tmp cpy retry)
      (fun s => g.HoldsX (xval s a) s)
      (fun s s' => FetchOp16Post op g a src res s s' ∧ c.Agree s s') := by
  apply Block.spec_of_run
  rintro s ⟨⟨_, hal, _⟩, hm⟩
  have hget : ∀ i (h : i < (op16 op tmp res src).length),
      (rmw16Casp op o a src res tmp cpy retry)[4 + i]? = some (op16 op tmp res src)[i] := by
    intro i h
    rw [Nat.add_comm]
    simp only [rmw16Casp, movP, List.cons_append, List.nil_append, List.getElem?_cons_succ]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left h,
      List.getElem?_eq_getElem h]
  have hat : ∀ i (h : i < 4), (rmw16Casp op o a src res tmp cpy retry)[4 +
      (op16 op tmp res src).length + i]? =
      ([caspIns (lseOrder (acq o) (rel o)) res tmp a] ++ cmpP res cpy ++
        [bcond .NE retry])[i]? := by
    intro i _
    rw [show 4 + (op16 op tmp res src).length + i = (op16 op tmp res src).length + i + 1 + 1 + 1 + 1
      by omega]
    simp only [rmw16Casp, movP, List.cons_append, List.nil_append, List.getElem?_cons_succ]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  have hr : Op16Regs tmp res src := ⟨by distinct, by distinct, by distinct⟩
  refine caspHead rfl rfl rfl rfl (by distinct) (by distinct) (by distinct) (by distinct)
    (by distinct) (by distinct) hm (Clobbers.Agree.refl _ s) hrl hrh hcl hch
    fun s2 hd2 hx2 hres2 hcpy2 hag2 => ?_
  have hA2 : xval s2 a = xval s a :=
    hx2 a (by distinct) (by distinct) (by distinct) (by distinct)
  have hsrc2 : pval s2 src = pval s src := by
    simp only [pval]
    rw [hx2 _ (by distinct) (by distinct) (by distinct) (by distinct),
      hx2 _ (by distinct) (by distinct) (by distinct) (by distinct)]
  refine Step.op16 (k := 4) hr hget fun rg ho hv => ?_
  have hag3 : c.Agree s s2 → c.Agree s { s2 with regs := rg, status := op16Flags op s2 res src } :=
    fun h => h.op16 htl hth (fun _ => hnz) ho
  have hx3 : ∀ r, r ≠ tmp.lo → r ≠ tmp.hi →
      xval { s2 with regs := rg, status := op16Flags op s2 res src } r = xval s2 r :=
    fun r h1 h2 => by show (rg.getXReg r).toBitVec = _; rw [ho.1 r h1 h2]
  have hres3 : pval { s2 with regs := rg, status := op16Flags op s2 res src } res = g.v := by
    rw [← hres2]; simp only [pval]
    rw [hx3 _ (by distinct) (by distinct), hx3 _ (by distinct) (by distinct)]
  have hcpy3 : pval { s2 with regs := rg, status := op16Flags op s2 res src } cpy = g.v := by
    rw [← hcpy2]; simp only [pval]
    rw [hx3 _ (by distinct) (by distinct), hx3 _ (by distinct) (by distinct)]
  have hA3 : xval { s2 with regs := rg, status := op16Flags op s2 res src } a = xval s a := by
    rw [hx3 _ (by distinct) (by distinct), hA2]
  have htmp3 : pval { s2 with regs := rg, status := op16Flags op s2 res src } tmp =
      op.apply g.v (pval s src) := by
    show pvalR rg tmp = _
    rw [hv, hres2, hsrc2]
  refine caspTail (K := 4 + (op16 op tmp res src).length) (j := 1) (hat 0 (by omega))
    (hat 1 (by omega)) (hat 2 (by omega)) (hat 3 (by omega)) rfl (by distinct) (by distinct)
    (by distinct) (by distinct) (by distinct) (hA3 ▸ hal) (by rw [hA3]; exact hd2 ▸ hm) hres3
    hcpy3 (hag3 hag2) hrl hrh hnz fun s4 hd4 hres4 _ hag4 => ?_
  refine .done _ ⟨?_, ⟨?_, hres4⟩, hag4⟩
  · have hl : (rmw16Casp op o a src res tmp cpy retry).length =
        4 + (op16 op tmp res src).length + 4 := by
      simp [rmw16Casp, movP, cmpP]; omega
    show _ = (rmw16Casp op o a src res tmp cpy retry).toExecutable.addrOf _
    rw [hl]
  · rw [hd4, htmp3, hA3]
    exact hd2 ▸ cell_store hm _


/-- The state after a `casp` into `c` of the value `v`, with memory `m`. -/
abbrev obsD (s : MachineData) (m : DataMem) (c : Pair) (v : BitVec 128) : MachineData :=
  { s with
    dmem := m
    regs := (s.regs.setXReg c.lo (lo v)).setXReg c.hi (hi v) }

/-- **`ldp x, [b]; mov y, x`** at `k`–`k + 2`: `x` and `y` both hold the cell's value. -/
theorem ldpCopy {k : Nat} {x y : Pair} {b : XReg} {v : BitVec 128} {F : DataMem → Prop}
    (hk0 : p[k]? = some (ldpP x b)) (hk1 : p[k + 1]? = some (Atomic.movR .W64 y.lo x.lo))
    (hk2 : p[k + 2]? = some (Atomic.movR .W64 y.hi x.hi)) (hxx : x.lo ≠ x.hi)
    (hc1 : y.lo ≠ x.lo) (hc2 : y.lo ≠ x.hi) (hc3 : y.hi ≠ x.lo) (hc4 : y.hi ≠ x.hi)
    (hyy : y.lo ≠ y.hi) (hm : s.dmem =⋆ Cell .W128 (xval s b) v ⋆ F) (hag : c.Agree s₀ s)
    (hxl : x.lo ∈ c.xregs) (hxh : x.hi ∈ c.xregs) (hyl : y.lo ∈ c.xregs) (hyh : y.hi ∈ c.xregs)
    (h : ∀ s2 : MachineData, s2.dmem = s.dmem → s2.status = s.status →
      (∀ r, r ≠ x.lo → r ≠ x.hi → r ≠ y.lo → r ≠ y.hi → xval s2 r = xval s r) →
      pval s2 x = v → pval s2 y = v → c.Agree s₀ s2 →
      Run R p post ⟨s2, p.toExecutable.addrOf (k + 3)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.ldp16 hk0 hm ?_
  refine Step.mov16 (k := k + 1) hk1 hk2 hc2 ?_
  refine h _ rfl rfl (fun r h1 h2 h3 h4 => ?_) ?_ ?_ ?_
  · simp only [xval, xval_setXReg_ne _ _ h1, xval_setXReg_ne _ _ h2, xval_setXReg_ne _ _ h3,
      xval_setXReg_ne _ _ h4]
  · simp only [pval, xval, xval_setXReg_ne _ _ hc3.symm, xval_setXReg_ne _ _ hc4.symm,
      xval_setXReg_ne _ _ hc1.symm, xval_setXReg_ne _ _ hc2.symm, xval_setXReg_self,
      xval_setXReg_ne _ _ hxx, pair_hi_lo]
  · simp only [pval, xval, xval_setXReg_self, xval_setXReg_ne _ _ hyy, xval_setXReg_ne _ _ hxx,
      pair_hi_lo]
  · exact Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.setXReg
      (Clobbers.Agree.setXReg hag hxl _) hxh _) hyl _) hyh _

/-- **The LSE 16-byte compare-exchange**, `cas16Casp`: `ldp exp, [e]; mov obs, exp;
casp obs, des, [a]`, then the report as the loop makes it (`cset res, eq`; on a mismatch
`stp obs, [e]`). -/
theorem cas16Casp_spec (sOrd : Order) (a e : XReg) (des exp obs : Pair) (res : XReg)
    (done : Kraken.Label) (c : Clobbers)
    (hn : [a, e, des.lo, des.hi, exp.lo, exp.hi, obs.lo, obs.hi, res].Nodup)
    (hxl : exp.lo ∈ c.xregs) (hxh : exp.hi ∈ c.xregs) (hol : obs.lo ∈ c.xregs)
    (hoh : obs.hi ∈ c.xregs) (hres : res ∈ c.xregs) (hnz : c.nzcv = true) (g : CasG .W128)
    [WellFormedLayout (cas16Casp sOrd a e des exp obs res done)] :
    Kraken.FragmentSpec step1 (cas16Casp sOrd a e des exp obs res done)
      (fun s => g.Holds (xval s a) (xval s e) s)
      (fun s s' => Cas16Post g a e des obs res s s' ∧ c.Agree s s') := by
  apply Block.spec_of_run
  rintro s ⟨⟨_, hal, _⟩, hm⟩
  have hmE : s.dmem =⋆ Cell .W128 (xval s e) g.exp ⋆ (Cell .W128 (xval s a) g.cur ⋆ g.F) := by
    rw [sep_comm_l, ← sep_assoc]; exact hm
  have hmA : s.dmem =⋆ Cell .W128 (xval s a) g.cur ⋆ (Cell .W128 (xval s e) g.exp ⋆ g.F) := by
    rw [← sep_assoc]; exact hm
  refine ldpCopy (k := 0) rfl rfl rfl (by distinct) (by distinct) (by distinct) (by distinct)
    (by distinct) (by distinct) hmE (Clobbers.Agree.refl _ s) hxl hxh hol hoh
    fun s2 hd2 _ hx2 hexp2 hobs2 hag2 => ?_
  have hA2 : xval s2 a = xval s a := hx2 a (by distinct) (by distinct) (by distinct) (by distinct)
  have hE2 : xval s2 e = xval s e := hx2 e (by distinct) (by distinct) (by distinct) (by distinct)
  have hdes2 : pval s2 des = pval s des := by
    simp only [pval]
    rw [hx2 _ (by distinct) (by distinct) (by distinct) (by distinct),
      hx2 _ (by distinct) (by distinct) (by distinct) (by distinct)]
  -- After the `casp` (either way), `obs` holds `cur`, `exp` still `exp`.
  have hobs3 : ∀ m, pval (obsD s2 m obs g.cur) obs = g.cur :=
    fun _ => pvalR_set_pair _ _ (by distinct) _
  have hexp3 : ∀ m, pval (obsD s2 m obs g.cur) exp = g.exp := fun _ => by
    rw [← hexp2]; simp only [pval, xval]
    rw [xval_setXReg_ne _ _ (by distinct), xval_setXReg_ne _ _ (by distinct),
      xval_setXReg_ne _ _ (by distinct), xval_setXReg_ne _ _ (by distinct)]
  have hobs4 : ∀ v, pvalR (((s2.regs.setXReg obs.lo (lo g.cur)).setXReg obs.hi
      (hi g.cur)).setXReg res v) obs = g.cur := fun v => by
    simp only [pvalR, xval_setXReg_ne _ _ (by distinct : obs.lo ≠ res),
      xval_setXReg_ne _ _ (by distinct : obs.hi ≠ res)]
    exact hobs3 s2.dmem
  have hE4 : ∀ v, ((((s2.regs.setXReg obs.lo (lo g.cur)).setXReg obs.hi
      (hi g.cur)).setXReg res v).getXReg e).toBitVec = xval s e := fun v => by
    rw [xval_setXReg_ne _ _ (by distinct), xval_setXReg_ne _ _ (by distinct),
      xval_setXReg_ne _ _ (by distinct)]
    exact hE2
  -- The tail from the `casp`'s result: `cmp/ccmp`, `cset`, `b.eq done`, and on a mismatch `stp`.
  have tail : ∀ m : DataMem,
      (g.exp = g.cur → (m =⋆ Cell .W128 (xval s a) (pval s des) ⋆ Cell .W128 (xval s e) g.exp ⋆
        g.F)) →
      (g.exp ≠ g.cur → (m =⋆ Cell .W128 (xval s e) g.exp ⋆ (Cell .W128 (xval s a) g.cur ⋆ g.F))) →
      Run (Executable.resolver (cas16Casp sOrd a e des exp obs res done).toExecutable)
        (cas16Casp sOrd a e des exp obs res done)
        (fun st => st.pc = (cas16Casp sOrd a e des exp obs res done).toExecutable.addrOf
          (cas16Casp sOrd a e des exp obs res done).length ∧
          Cas16Post g a e des obs res s st.data ∧ c.Agree s st.data)
        ⟨obsD s2 m obs g.cur, (cas16Casp sOrd a e des exp obs res done).toExecutable.addrOf 4⟩ := by
    intro m hmeq hmne
    have hag3 : c.Agree s (obsD s2 m obs g.cur) :=
      Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (hag2.dmem m) hol _) hoh _
    have hz : (cmpPFlags (obsD s2 m obs g.cur) obs exp).z = decide (g.cur = g.exp) := by
      rw [cmpPFlags_z, hobs3, hexp3]
    refine Step.cmp16 (k := 4) rfl rfl ?_
    refine Step.csetEq (k := 6) rfl ?_
    have hag4 := Clobbers.Agree.setXReg (hag3.status hnz (cmpPFlags (obsD s2 m obs g.cur) obs exp))
      hres (BitVec.ofNat 64 (cmpPFlags (obsD s2 m obs g.cur) obs exp).z.toNat)
    refine Step.bcond (k := 7) (j := 9) rfl rfl (fun hzt => ?_) (fun hzf => ?_)
    · have hce : g.cur = g.exp := by
        have h2 : (cmpPFlags (obsD s2 m obs g.cur) obs exp).z = true := hzt
        rw [hz] at h2; simpa using h2
      refine AArch64Asm.Step.label (k := 9) rfl (.done _ ⟨rfl, ⟨true, ?_, ?_, hobs4 _⟩, hag4⟩)
      · simp only [CasResult, hce.symm, ite_true, true_and]
        have h6 := hmeq hce.symm
        rwa [← hce] at h6
      · refine (xval_setXReg_self _ _ _).trans ?_
        rw [hz]; simp [hce]
    · have hce : g.cur ≠ g.exp := by
        intro h
        have h2 : (cmpPFlags (obsD s2 m obs g.cur) obs exp).z = false := by simpa using hzf
        rw [hz] at h2; simp [h] at h2
      refine Step.stp16 (k := 8) (v := g.exp) (F := Cell .W128 (xval s a) g.cur ⋆ g.F) rfl
        (by simp only [xval]; rw [hE4]; exact hmne (Ne.symm hce)) ?_
      have hm5 := stp_cell (hmne (Ne.symm hce)) (xval s2 obs.lo) (xval s2 obs.hi)
      refine AArch64Asm.Step.label (k := 9) rfl (.done _ ⟨rfl, ⟨false, ?_, ?_, hobs4 _⟩,
        hag4.dmem _⟩)
      · simp only [CasResult, Ne.symm hce, ite_false, true_and]
        simp only [xval]
        rw [hE4, xval_setXReg_ne _ _ (by distinct : obs.lo ≠ res),
          xval_setXReg_ne _ _ (by distinct : obs.hi ≠ res)]
        have h6 := stp_cell (hmne (Ne.symm hce)) (lo g.cur) (hi g.cur)
        rw [pair_hi_lo, sep_comm_l, ← sep_assoc] at h6
        simp only [xval_setXReg_self, xval_setXReg_ne _ _ (by distinct : obs.lo ≠ obs.hi)]
        exact h6
      · refine (xval_setXReg_self _ _ _).trans ?_
        rw [hz]; simp [hce]
  refine Step.casp16 (k := 3) rfl (hA2 ▸ hal) (by rw [hA2, hd2]; exact hmA) (fun heq => ?_)
    (fun hne => ?_)
  · -- The match stores `des`.
    have hce : g.cur = g.exp := heq.trans hobs2
    refine tail _ (fun _ => ?_) (fun h => absurd hce.symm h)
    have := cell_store hmA (pval s des)
    rw [← sep_assoc] at this
    rw [hd2, hA2, hdes2]; exact this
  · -- The mismatch writes nothing.
    have hce : g.cur ≠ g.exp := fun h => hne (h.trans hobs2.symm)
    exact tail _ (fun h => absurd h.symm hce) (fun _ => by rw [hd2]; exact hmE)

end Lse


/-! ## The contracts -/

set_option hygiene false in
/-- The role registers as a literal list, from the request's `InlineSpec.Valid`, `h`. -/
local macro "roles" hp:term : tactic =>
  `(tactic| (have hn := h.2.1; simp only [InlineSpec.atomicRegs, InlineSpec.roles,
    InlineSpec.inputs, InlineSpec.outputs, $hp:term, Pair.regs, ↓reduceIte, Bool.false_eq_true,
    List.cons_append, List.nil_append, List.append_assoc] at hn; exact hn))

set_option hygiene false in
/-- A clobber-set fact of the request on its path: membership, or (from the roles' `Nodup`,
`hn`) non-membership. -/
local macro "clob" hp:term : tactic =>
  `(tactic| (simp only [InlineSpec.clobbers, InlineSpec.outputs, InlineSpec.setsFlags,
    InlineSpec.exclusive, $hp:term, Pair.regs, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
    Bool.true_or, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons,
    List.not_mem_nil, or_false, not_or, or_true, true_or]; repeat' constructor) <;> distinct)

/-- **The 16-byte `atomic_load` on a path without `lse`** (`load16Loop`), as a `Progressing`
fragment with the rely `FinFail`: from `CellG.HoldsX`, every run keeps memory and agrees with
the entry outside the clobbers, and every run in which the invocation's store-exclusives fail
finitely often ends with `dst` holding the object's value, memory unchanged. -/
def load16P (p : Path) (hp : p.lse = false) (o : Order) (a : XReg) (dst : Pair) (st : XReg)
    (retry : Kraken.Label) (h : (InlineSpec.load16 o a dst st retry).Valid p) :
    Progressing machine (CellG .W128) :=
  Progressing.ofBudget
    { prog := (InlineSpec.load16 o a dst st retry).prog p
      clobbers := (InlineSpec.load16 o a dst st retry).clobbers p }
    (fun _ g s => g.HoldsX (xval s a) s)
    (fun _ _ s₀ t => Load16Inv ((InlineSpec.load16 o a dst st retry).clobbers p) s₀ t)
    (fun _ g s₀ t => Load16Post g dst s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, dst.lo, dst.hi, st].Nodup := by roles hp
      exact load16Loop_spec (o := o) (retry := retry) R (by simp [InlineSpec.prog, hp]) hn
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) hs n)

/-- **The 16-byte `atomic_load` on `lse`** (`load16Casp`): `dst` holds the object's value,
memory unchanged. -/
def load16V (p : Path) (hp : p.lse = true) (o : Order) (a : XReg) (dst : Pair) (st : XReg)
    (retry : Kraken.Label) (h : (InlineSpec.load16 o a dst st retry).Valid p) :
    Verified (CellG .W128) where
  prog := (InlineSpec.load16 o a dst st retry).prog p
  clobbers := (InlineSpec.load16 o a dst st retry).clobbers p
  pre _ g s := g.HoldsX (xval s a) s
  post _ g s s' := Load16Post g dst s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    have hn : [a, dst.lo, dst.hi].Nodup := by roles hp
    exact FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
      (load16Casp_spec o a dst _ (by clob hp) (by clob hp) (by distinct) g)

/-- **The 16-byte `atomic_store` on a path without `lse`** (`store16Loop`, `ld{a}xp xzr, t`
with `t = obs.hi`), as a `Progressing` fragment with the rely `FinFail`: the object holds
`src`'s value. -/
def store16P (p : Path) (hp : p.lse = false) (o : Order) (a : XReg) (src obs cpy : Pair)
    (st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.store16 o a src obs cpy st retry).Valid p) :
    Progressing machine (CellG .W128) :=
  Progressing.ofBudget
    { prog := (InlineSpec.store16 o a src obs cpy st retry).prog p
      clobbers := (InlineSpec.store16 o a src obs cpy st retry).clobbers p }
    (fun _ g s => g.HoldsX (xval s a) s)
    (fun _ g s₀ t =>
      LoopInv .W128 ((InlineSpec.store16 o a src obs cpy st retry).clobbers p) a s₀ g t)
    (fun _ g s₀ t => Store16Post g a src s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, src.lo, src.hi, obs.hi, st].Nodup := by roles hp
      exact store16Loop_spec (o := o) (retry := retry) R (by simp [InlineSpec.prog, hp]) hn
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp) hs n)

/-- **The 16-byte `atomic_store` on `lse`** (`swap16Casp` into `obs`, discarded): the object
holds `src`'s value. -/
def store16V (p : Path) (hp : p.lse = true) (o : Order) (a : XReg) (src obs cpy : Pair)
    (st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.store16 o a src obs cpy st retry).Valid p) : Verified (CellG .W128) where
  prog := (InlineSpec.store16 o a src obs cpy st retry).prog p
  clobbers := (InlineSpec.store16 o a src obs cpy st retry).clobbers p
  pre _ g s := g.HoldsX (xval s a) s
  post _ g s s' := Store16Post g a src s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    have hn : [a, src.lo, src.hi, obs.lo, obs.hi, cpy.lo, cpy.hi].Nodup := by roles hp
    exact FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
      (FragmentSpec.weaken machine (swap16Casp_spec o a src obs cpy retry _ hn (by clob hp)
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) g) (fun _ h => h)
        (fun _ _ _ h => ⟨h.1.1, h.2⟩))

/-- **The 16-byte `atomic_exchange` on a path without `lse`** (`swap16Loop`), as a
`Progressing` fragment with the rely `FinFail`: the object holds `src`'s value, `res` the old
one. -/
def exchange16P (p : Path) (hp : p.lse = false) (o : Order) (a : XReg) (src res cpy : Pair)
    (st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.exchange16 o a src res cpy st retry).Valid p) :
    Progressing machine (CellG .W128) :=
  Progressing.ofBudget
    { prog := (InlineSpec.exchange16 o a src res cpy st retry).prog p
      clobbers := (InlineSpec.exchange16 o a src res cpy st retry).clobbers p }
    (fun _ g s => g.HoldsX (xval s a) s)
    (fun _ g s₀ t =>
      LoopInv .W128 ((InlineSpec.exchange16 o a src res cpy st retry).clobbers p) a s₀ g t)
    (fun _ g s₀ t => Exchange16Post g a src res s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, src.lo, src.hi, res.lo, res.hi, st].Nodup := by roles hp
      exact swap16Loop_spec (o := o) (retry := retry) R (by simp [InlineSpec.prog, hp]) hn
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp) hs n)

/-- **The 16-byte `atomic_exchange` on `lse`** (`swap16Casp`): the object holds `src`'s value,
`res` the old one. -/
def exchange16V (p : Path) (hp : p.lse = true) (o : Order) (a : XReg) (src res cpy : Pair)
    (st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.exchange16 o a src res cpy st retry).Valid p) : Verified (CellG .W128) where
  prog := (InlineSpec.exchange16 o a src res cpy st retry).prog p
  clobbers := (InlineSpec.exchange16 o a src res cpy st retry).clobbers p
  pre _ g s := g.HoldsX (xval s a) s
  post _ g s s' := Exchange16Post g a src res s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    have hn : [a, src.lo, src.hi, res.lo, res.hi, cpy.lo, cpy.hi].Nodup := by roles hp
    exact FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
      (swap16Casp_spec o a src res cpy retry _ hn (by clob hp) (by clob hp) (by clob hp)
        (by clob hp) (by clob hp) g)

/-- **The 16-byte `atomic_fetch_op` on a path without `lse`** (`rmw16Loop`, every `RmwOp`), as
a `Progressing` fragment with the rely `FinFail`: the object holds `op v src` (128-bit
`RmwOp.apply`), `res` the old value `v`. -/
def fetchOp16P (p : Path) (hp : p.lse = false) (op : RmwOp) (o : Order) (a : XReg)
    (src res tmp cpy : Pair) (st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.fetchOp16 op o a src res tmp cpy st retry).Valid p) :
    Progressing machine (CellG .W128) :=
  Progressing.ofBudget
    { prog := (InlineSpec.fetchOp16 op o a src res tmp cpy st retry).prog p
      clobbers := (InlineSpec.fetchOp16 op o a src res tmp cpy st retry).clobbers p }
    (fun _ g s => g.HoldsX (xval s a) s)
    (fun _ g s₀ t =>
      LoopInv .W128 ((InlineSpec.fetchOp16 op o a src res tmp cpy st retry).clobbers p) a s₀ g t)
    (fun _ g s₀ t => FetchOp16Post op g a src res s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, src.lo, src.hi, res.lo, res.hi, tmp.lo, tmp.hi, st].Nodup := by roles hp
      exact rmw16Loop_spec (o := o) (retry := retry) R (by simp [InlineSpec.prog, hp]) hn
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp)
        (by clob hp)
        (by rintro (rfl | rfl) <;> simp [InlineSpec.clobbers, InlineSpec.setsFlags])
        (by clob hp) hs n)

/-- **The 16-byte `atomic_fetch_op` on `lse`** (`rmw16Casp`, every `RmwOp`, nand included): the
object holds `op v src`, `res` the old value `v`. -/
def fetchOp16V (p : Path) (hp : p.lse = true) (op : RmwOp) (o : Order) (a : XReg)
    (src res tmp cpy : Pair) (st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.fetchOp16 op o a src res tmp cpy st retry).Valid p) :
    Verified (CellG .W128) where
  prog := (InlineSpec.fetchOp16 op o a src res tmp cpy st retry).prog p
  clobbers := (InlineSpec.fetchOp16 op o a src res tmp cpy st retry).clobbers p
  pre _ g s := g.HoldsX (xval s a) s
  post _ g s s' := FetchOp16Post op g a src res s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    have hn : [a, src.lo, src.hi, res.lo, res.hi, tmp.lo, tmp.hi, cpy.lo, cpy.hi].Nodup := by
      roles hp
    exact FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
      (rmw16Casp_spec op o a src res tmp cpy retry _ hn (by clob hp) (by clob hp) (by clob hp)
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) g)

/-- **The 16-byte `atomic_compare_exchange` on a path without `lse`** (`cas16Loop`, strong and
weak: the weak request emits the strong sequence), as a `Progressing` fragment with the rely
`FinFail`: from `CasG.Holds` and `SlotUntagged`, every run keeps both cells framed, and every
run in which the invocation's store-exclusives fail finitely often ends with `CasResult` (on
success the object holds `des`'s value; otherwise the expected slot holds `cur`), the flag in
`res` and `cur` in `obs`. -/
def compareExchange16P (p : Path) (hp : p.lse = false) (weak : Bool) (sOrd fOrd : Order)
    (a e : XReg) (des exp obs new : Pair) (st res : XReg) (retry done : Kraken.Label)
    (h : (InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
      done).Valid p) :
    Progressing machine (CasG .W128) :=
  Progressing.ofBudget
    { prog := (InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
        done).prog p
      clobbers := (InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
        done).clobbers p }
    (fun _ g s => g.Holds (xval s a) (xval s e) s ∧ SlotUntagged (xval s e) 16)
    (fun _ g s₀ t => CasInv .W128 ((InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs
      new st res retry done).clobbers p) a e s₀ g t)
    (fun _ g s₀ t => Cas16Post g a e des obs res s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, e, des.lo, des.hi, exp.lo, exp.hi, obs.lo, obs.hi, new.lo, new.hi, st,
        res].Nodup := by roles hp
      exact cas16Loop_spec (sOrd := sOrd) (retry := retry) (done := done) R
        (by simp [InlineSpec.prog, hp]) hn
        ⟨by clob hp, by clob hp, by clob hp, by clob hp, by clob hp, by clob hp, by clob hp,
          by clob hp, by clob hp, by clob hp, by clob hp, by clob hp⟩ hs.1 n)

/-- **The 16-byte `atomic_compare_exchange` on `lse`** (`cas16Casp`, strong and weak): from
`CasG.Holds` and `SlotUntagged`, one `casp`, `CasResult`, the flag in `res` and `cur` in
`obs`. -/
def compareExchange16V (p : Path) (hp : p.lse = true) (weak : Bool) (sOrd fOrd : Order)
    (a e : XReg) (des exp obs new : Pair) (st res : XReg) (retry done : Kraken.Label)
    (h : (InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
      done).Valid p) :
    Verified (CasG .W128) where
  prog := (InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
    done).prog p
  clobbers := (InlineSpec.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
    done).clobbers p
  pre _ g s := g.Holds (xval s a) (xval s e) s ∧ SlotUntagged (xval s e) 16
  post _ g s s' := Cas16Post g a e des obs res s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    have hn : [a, e, des.lo, des.hi, exp.lo, exp.hi, obs.lo, obs.hi, res].Nodup := by roles hp
    exact FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
      (FragmentSpec.weaken machine (cas16Casp_spec sOrd a e des exp obs res done _ hn
        (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp) (by clob hp) g)
        (fun _ h => h.1) (fun _ _ _ h => h))

/-! ## The ties to the checked constructor

What `inlineBlock` accepts is what the contracts are about: the block's code and clobbers are the
contract's, and the block's validity is the contract's premise. -/

theorem load16V_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {o : Order} {a : XReg}
    {dst : Pair} {st : XReg} {retry : Kraken.Label}
    (hb : inlineBlock p (.load16 o a dst st retry) = .ok b) :
    ∃ h, (load16V p hp o a dst st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem load16P_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {o : Order} {a : XReg}
    {dst : Pair} {st : XReg} {retry : Kraken.Label}
    (hb : inlineBlock p (.load16 o a dst st retry) = .ok b) :
    ∃ h, (load16P p hp o a dst st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem store16V_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {o : Order} {a : XReg}
    {src obs cpy : Pair} {st : XReg}
    {retry : Kraken.Label}
    (hb : inlineBlock p (.store16 o a src obs cpy st retry) = .ok b) :
    ∃ h, (store16V p hp o a src obs cpy st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem store16P_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {o : Order} {a : XReg}
    {src obs cpy : Pair} {st : XReg}
    {retry : Kraken.Label}
    (hb : inlineBlock p (.store16 o a src obs cpy st retry) = .ok b) :
    ∃ h, (store16P p hp o a src obs cpy st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem exchange16V_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {o : Order} {a : XReg}
    {src res cpy : Pair} {st : XReg}
    {retry : Kraken.Label}
    (hb : inlineBlock p (.exchange16 o a src res cpy st retry) = .ok b) :
    ∃ h, (exchange16V p hp o a src res cpy st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem exchange16P_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {o : Order} {a : XReg}
    {src res cpy : Pair} {st : XReg}
    {retry : Kraken.Label}
    (hb : inlineBlock p (.exchange16 o a src res cpy st retry) = .ok b) :
    ∃ h, (exchange16P p hp o a src res cpy st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem fetchOp16V_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {op : RmwOp} {o : Order}
    {a : XReg} {src res tmp cpy : Pair}
    {st : XReg} {retry : Kraken.Label}
    (hb : inlineBlock p (.fetchOp16 op o a src res tmp cpy st retry) = .ok b) :
    ∃ h, (fetchOp16V p hp op o a src res tmp cpy st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem fetchOp16P_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {op : RmwOp} {o : Order}
    {a : XReg} {src res tmp cpy : Pair}
    {st : XReg} {retry : Kraken.Label}
    (hb : inlineBlock p (.fetchOp16 op o a src res tmp cpy st retry) = .ok b) :
    ∃ h, (fetchOp16P p hp op o a src res tmp cpy st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem compareExchange16V_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {weak : Bool}
    {sOrd fOrd : Order} {a e : XReg} {des exp obs new : Pair} {st res : XReg}
    {retry done : Kraken.Label}
    (hb : inlineBlock p (.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
      done) = .ok b) :
    ∃ h, (compareExchange16V p hp weak sOrd fOrd a e des exp obs new st res retry done
      h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem compareExchange16P_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {weak : Bool}
    {sOrd fOrd : Order} {a e : XReg} {des exp obs new : Pair} {st res : XReg}
    {retry done : Kraken.Label}
    (hb : inlineBlock p (.compareExchange16 weak sOrd fOrd a e des exp obs new st res retry
      done) = .ok b) :
    ∃ h, (compareExchange16P p hp weak sOrd fOrd a e des exp obs new st res retry done
      h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

end AArch64Asm.Atomic
