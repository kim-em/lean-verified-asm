/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.CodeStep
public import VerifiedAsm.Progressing

/-!
# Atomics on AArch64: the exclusive retry loops (milestone 20, step 20.17)

The contracts of the inline atomic blocks whose code is an exclusive retry loop
(`AArch64Asm.Atomic.Code`): each is a `Progressing` fragment, so it guarantees safety on every
run and termination under the rely `FinFail` (the invocation's store-exclusives fail finitely
often).

* `exchangeP`: `atomic_exchange` by `swapLoop`, on a path without `lse`;
* `fetchOpP`: `atomic_fetch_op` by `rmwLoop`, on a path without `lse`, and for NAND (which has
  no LSE form) on every path (`fetchOp_loop`);
* `compareExchangeP`: the strong `atomic_compare_exchange` by `casLoop`, on a path without
  `lse`, with `CasResult`, the flag in `res` and the observed value in `obs`.

Each takes the request's `InlineSpec.Valid` on its path: the role registers distinct, and the
labels too, without which a compare-exchange with `retry = fail` loops forever on a mismatch
without running a store-exclusive. Its code and clobbers are the request's (`InlineSpec.prog`,
`InlineSpec.clobbers`), and `exchangeP_eq_ok`, `fetchOpP_eq_ok` and `compareExchangeP_eq_ok`
identify its fragment with the block `inlineBlock` returns.

The pre- and postconditions are `AArch64Asm.Atomic.CodeStep`'s, shared with the contracts of
the same requests on the other paths. **The precondition** (`CellG.HoldsX`, `CasG.Holds`): the
object at `A = a` is untagged and naturally aligned, its bytes are not UNKNOWN (`ObjOk`), and
memory is the object's cell framed off from `F` (for the compare-exchange, also the expected
slot's cell at `E = e`). The compare-exchange also requires the slot's span untagged, though not
aligned (`SlotUntagged`): under Top Byte Ignore a tagged slot address can name the object's
bytes, which the model keeps apart. **The invariant**, at every state: the object (and the slot)
hold some values, framed off from `F`, and the state agrees with the entry outside the clobbers
(`LoopInv`, `CasInv`). A caller that puts its own resources in `F`
and keeps its live registers out of the clobbers keeps them through every prefix of the run.
**The postcondition** (`ExchangePost`, `FetchOpPost`, `CasPost`): the object holds the new
value (`src`'s low bits, `op v src`, or `CasResult`), and `res` the old value (the flag, for the
compare-exchange), zero-extended to the full register.

**The proofs.** Each loop's body (`swap_body`, `rmw_body`, `cas_body`) runs one iteration from
the head with budget `n`, by the `SegStep` rules: it ends with the postcondition, or comes back
to the head with less budget, since the only back edge is a failed store-exclusive, which
`SegStep.storeExclusive` charges. `retry_eventually` closes the loop (`swapLoop_spec`,
`rmwLoop_spec`, `casLoop_spec`), and `Progressing.ofBudget` makes the contract. The head's state
is private to the proof: the object holds its entry value, the base register its entry address,
and the reservation the load-exclusive takes is still the store-exclusive's
(`store_sees_reservation`). The proofs are generic over the width (`Width.mem`, `xval`, `low`)
and the orders.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## Budgeted steps with the program's end as the stop -/

section Seg

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [l : WellFormedLayout p] {k : Nat}
  {I : MachineState → Prop} {Φ : MachineState × Nat → Prop} {s : MachineData} {n : Nat}

/-- An instruction is not at the program's end. -/
theorem not_atEnd {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i)
    (s : MachineData) : ¬ atEnd (M := machine) p l ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨i, rfl⟩ := hi
  exact addrOf_ne_end hk (size_pos_of_instr hk)

/-- `SegStep.dnext` with the program's end as the stop. -/
theorem segNext {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i)
    (hΦ : DownClosed Φ) {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels R d s (Step.range p k) next jmp).All P =
        (next s').All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (h : Seg R p (atEnd (M := machine) p l) I Φ (⟨s', p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  SegStep.dnext hk hi hΦ hd hI (not_atEnd hk hi s) h

/-- `SegStep.djump`, likewise. -/
theorem segJump {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i)
    (hΦ : DownClosed Φ) {s' : MachineData} {a : Int64}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels R d s (Step.range p k) next jmp).All P =
        (jmp a s').All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (h : Seg R p (atEnd (M := machine) p l) I Φ (⟨s', a⟩, n)) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  SegStep.djump hk hi hΦ hd hI (not_atEnd hk hi s) h

/-- `SegStep.dcond`, likewise. -/
theorem segCond {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i)
    (hΦ : DownClosed Φ) {c : Prop} [Decidable c] {t : Int64}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels R d s (Step.range p k) next jmp).All P =
        if c then (jmp t s).All P else (next s).All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (htaken : c → Seg R p (atEnd (M := machine) p l) I Φ (⟨s, t⟩, n))
    (hnot : ¬ c →
      Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  SegStep.dcond hk hi hΦ hd hI (not_atEnd hk hi s) htaken hnot

/-- `SegStep.stxW`, likewise, with the base's value named `A`. -/
theorem segStxW {w : Width} {rel : Bool} {st x a : XReg} {A : BitVec 64} {v : BitVec w.mem.bits}
    {F : DataMem → Prop} (hk : p[k]? = some (stxW w rel st x a)) (hsx : st ≠ x) (hsa : st ≠ a)
    (hA : xval s a = A) (htag : tagged A = false) (hal : Aligned A w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem A v ⋆ F) (hkn : Known s A w.mem.bytes)
    (hres : Reserved (baseOf a) w.mem.bytes false s) (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p (atEnd (M := machine) p l) I Φ
      (⟨passSt s (reg .W32 st) A w.mem.bytes (low w (xval s x)),
        p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p (atEnd (M := machine) p l) I Φ
        (⟨failSt s (reg .W32 st), p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  subst hA
  exact SegStep.stxW hk htag hal hm hkn hres hsx hsa hI (not_atEnd hk (stxW_instr ..) s) hpass
    hfail

end Seg

/-! ## Contracts' vocabulary -/

/-- The frame invariant: the object holds some value, framed off from `F`. -/
def ObjFrame (w : Width) (A : BitVec 64) (F : DataMem → Prop) (s : MachineData) : Prop :=
  ∃ v : BitVec w.mem.bits, s.dmem =⋆ Cell w.mem A v ⋆ F

theorem xval_of_agree {c : Clobbers} {s₀ s : MachineData} {r : XReg} (h : c.Agree s₀ s)
    (hr : r ∉ c.xregs) : xval s r = xval s₀ r := by
  simp only [xval, h.1 r hr]

/-- `xval` after a write to another register. -/
theorem xval_set_ne (s : MachineData) {r r' : XReg} (v : BitVec 64) (h : r' ≠ r) :
    xval { s with regs := s.regs.setXReg r v } r' = xval s r' :=
  xval_setXReg_ne _ _ h

/-! ## The exchange loop -/

section Swap

variable {w : Width} {o : Order} {a src res st : XReg} {retry : Kraken.Label} {c : Clobbers}

/-- The exchange loop's registers: pairwise distinct. -/
structure SwapRegs (a src res st : XReg) : Prop where
  a_src : a ≠ src
  a_res : a ≠ res
  a_st : a ≠ st
  src_res : src ≠ res
  src_st : src ≠ st
  res_st : res ≠ st

/-- What the exchange loop needs of its clobbers: it writes `res`, `st` and the monitor, and
never `src`. -/
structure SwapClob (c : Clobbers) (src res st : XReg) : Prop where
  res : res ∈ c.xregs
  st : st ∈ c.xregs
  src : src ∉ c.xregs
  excl : c.excl = true

/-- The invariant at every state: the object holds some value, framed off from `F`, and the
state agrees with the entry outside the clobbers. -/
def LoopInv (w : Width) (c : Clobbers) (a : XReg) (s₀ : MachineData) (g : CellG w.mem)
    (st : MachineState) : Prop :=
  ObjFrame w (xval s₀ a) g.F st.data ∧ c.Agree s₀ st.data

/-- The loop head's state: the base holds `A`, the object its entry value, its bytes are not
UNKNOWN, and the state agrees with the entry outside the clobbers. -/
def CellHead (w : Width) (c : Clobbers) (a : XReg) (s₀ : MachineData) (g : CellG w.mem)
    (s : MachineData) : Prop :=
  xval s a = xval s₀ a ∧ Known s (xval s₀ a) w.mem.bytes ∧
    (s.dmem =⋆ Cell w.mem (xval s₀ a) g.v ⋆ g.F) ∧ c.Agree s₀ s

/-- The loop's final predicate over a budgeted run from a head with budget `n`: the end with
`Q` and the clobber guarantee, or the head again with less budget. -/
def LoopExit (p : Kraken.AArch64.Program) [l : WellFormedLayout p] (w : Width) (c : Clobbers)
    (a : XReg) (s₀ : MachineData) (g : CellG w.mem) (Q : MachineState → Prop) (n : Nat)
    (y : MachineState × Nat) : Prop :=
  (atEnd (M := machine) p l y.1 ∧ Q y.1 ∧ c.Agree s₀ y.1.data) ∨
    ((y.1.pc = p.toExecutable.addrOf 0 ∧ CellHead w c a s₀ g y.1.data) ∧ y.2 < n)

theorem LoopExit.downClosed {p : Kraken.AArch64.Program} [l : WellFormedLayout p] {w : Width}
    {c : Clobbers} {a : XReg} {s₀ : MachineData} {g : CellG w.mem} {Q : MachineState → Prop}
    {n : Nat} : DownClosed (LoopExit p w c a s₀ g Q n) :=
  (DownClosed.of_state fun t : MachineState => atEnd (M := machine) p l t ∧ Q t ∧
      c.Agree s₀ t.data).or
    ((DownClosed.of_state fun t : MachineState =>
      t.pc = p.toExecutable.addrOf 0 ∧ CellHead w c a s₀ g t.data).and (DownClosed.lt n))

/-- **The store and the back edge**, `st{l}xr st, x, [a]; cbnz st, retry` at `K` and `K + 1`,
ending the program, with `retry` its first directive: from a reserved state whose object holds
its entry value, a pass reaches the end, where `Q` must hold of the passing state, and a failure
returns to the head with less budget. -/
theorem storeTail (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    {K : Nat} {w : Width} {rel : Bool} {st x a : XReg} {retry : Kraken.Label} {c : Clobbers}
    {s₀ : MachineData} {g : CellG w.mem} {Q : MachineState → Prop} {n : Nat} {s : MachineData}
    (hk1 : p[K]? = some (stxW w rel st x a)) (hk2 : p[K + 1]? = some (cbnzW st retry))
    (hlen : p.length = K + 2) (hret : p[0]? = some (.label retry)) (hsx : st ≠ x) (hsa : st ≠ a)
    (hst : st ∈ c.xregs) (hexcl : c.excl = true) (htag : tagged (xval s₀ a) = false)
    (hal : Aligned (xval s₀ a) w.mem.bytes) (hA : xval s a = xval s₀ a)
    (hm : s.dmem =⋆ Cell w.mem (xval s₀ a) g.v ⋆ g.F) (hkn : Known s (xval s₀ a) w.mem.bytes)
    (hres : Reserved (baseOf a) w.mem.bytes false s) (hag : c.Agree s₀ s)
    (hQ : (Mem.storeInt s.dmem (xval s₀ a) w.mem.bytes (low w (xval s x)).toInt =⋆
        Cell w.mem (xval s₀ a) (low w (xval s x)) ⋆ g.F) →
      Q ⟨{ s with excl := .openAccess,
                  dmem := Mem.storeInt s.dmem (xval s₀ a) w.mem.bytes (low w (xval s x)).toInt,
                  regs := s.regs.setXReg st 0 }, p.toExecutable.addrOf (K + 2)⟩) :
    Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g) (LoopExit p w c a s₀ g Q n)
      (⟨s, p.toExecutable.addrOf K⟩, n) := by
  have hΦ : DownClosed (LoopExit p w c a s₀ g Q n) := LoopExit.downClosed
  refine segStxW hk1 hsx hsa hA htag hal hm hkn hres ⟨⟨_, hm⟩, hag⟩ ?_ ?_
  · -- The store-exclusive passed: `st = 0`, so the `cbnz` falls through to the end.
    have e2 : passSt s (reg .W32 st) (xval s₀ a) w.mem.bytes (low w (xval s x)) =
        { s with excl := .openAccess,
                 dmem := Mem.storeInt s.dmem (xval s₀ a) w.mem.bytes (low w (xval s x)).toInt,
                 regs := s.regs.setXReg st 0 } := by
      simp [passSt, reg, setRegOrZr_low_reg]
    rw [e2]
    have hm2 : Mem.storeInt s.dmem (xval s₀ a) w.mem.bytes (low w (xval s x)).toInt =⋆
        Cell w.mem (xval s₀ a) (low w (xval s x)) ⋆ g.F := cell_store hm (low w (xval s x))
    have hag2 := Clobbers.Agree.setXReg (Clobbers.Agree.dmem
      (Clobbers.Agree.excl hag hexcl .openAccess)
      (Mem.storeInt s.dmem (xval s₀ a) w.mem.bytes (low w (xval s x)).toInt)) hst 0
    refine segCond (k := K + 1) hk2 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) ⟨⟨_, hm2⟩, hag2⟩
      (fun h => absurd ?_ h) (fun _ => ?_)
    · simp only [xval, xval_setXReg_self]; rfl
    · refine .done _ ⟨⟨⟨_, hm2⟩, hag2⟩, Or.inl ⟨?_, hQ hm2, hag2⟩⟩
      show _ = addrIn p l p.length
      rw [hlen]
  · -- It failed: `st = 1`, so the `cbnz` jumps back to the head with less budget.
    intro k' hn
    have e3 : failSt s (reg .W32 st) =
        { s with excl := .openAccess, regs := s.regs.setXReg st 1 } := by
      simp [failSt, reg, setRegOrZr_low_reg]
    rw [e3]
    have hag3 := Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hexcl .openAccess) hst 1
    refine segCond (k := K + 1) hk2 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq)
      ⟨⟨_, hm⟩, hag3⟩ (fun _ => ?_) (fun h => absurd ?_ h)
    · rw [label!_eq_addrOf hret]
      refine .done _ ⟨⟨⟨_, hm⟩, hag3⟩, Or.inr ⟨⟨rfl, ?_, hkn, hm, hag3⟩, by omega⟩⟩
      simp only [xval]
      rw [xval_setXReg_ne _ _ hsa.symm]; exact hA
    · simp only [xval, xval_setXReg_self]; decide

/-- The load-exclusive at the head: `res` gets the entry value, and the monitor the
reservation. -/
theorem loadHead (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    {w : Width} {acq : Bool} {res a : XReg} {c : Clobbers} {s₀ : MachineData} {g : CellG w.mem}
    {Φ : MachineState × Nat → Prop} {n : Nat} {s : MachineData}
    (hk : p[1]? = some (ldxW w acq res a)) (hΦ : DownClosed Φ) (hra : res ≠ a)
    (hres : res ∈ c.xregs) (hexcl : c.excl = true) (htag : tagged (xval s₀ a) = false)
    (hal : Aligned (xval s₀ a) w.mem.bytes) (hA : xval s a = xval s₀ a)
    (hm : s.dmem =⋆ Cell w.mem (xval s₀ a) g.v ⋆ g.F) (hag : c.Agree s₀ s)
    (h : ∀ s1 : MachineData, xval s1 a = xval s₀ a → s1.dmem = s.dmem →
      s1.unknownMem = s.unknownMem → Reserved (baseOf a) w.mem.bytes false s1 →
      c.Agree s₀ s1 → xval s1 res = g.v.setWidth 64 → (∀ r, r ≠ res → xval s1 r = xval s r) →
      Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g) Φ
        (⟨s1, p.toExecutable.addrOf 2⟩, n)) :
    Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g) Φ
      (⟨s, p.toExecutable.addrOf 1⟩, n) := by
  refine segNext (k := 1) hk (ldxW_instr ..) hΦ
    (fun _ _ _ => by rw [Interp.ldxW_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hm), hA])
    ⟨⟨_, hm⟩, hag⟩ ?_
  have hA1 : xval { s with regs := s.regs.setXReg res (g.v.setWidth 64) } a = xval s₀ a := by
    rw [xval_set_ne _ _ hra.symm]; exact hA
  refine h _ hA1 rfl rfl (by simp only [Reserved, eval_baseOf, tagChecked_baseOf, hA1])
    (Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hexcl
      (.exclusiveAccess ⟨xval s₀ a, w.mem.bytes, false, true⟩)) hres (g.v.setWidth 64))
    (by simp only [xval, xval_setXReg_self])
    (fun r hr => xval_set_ne _ _ hr)

/-- **One iteration of the exchange loop**, from its head with budget `n`: the end with the
postcondition, or the head again with less budget. -/
theorem swap_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = swapLoop w o a src res st retry) (hr : SwapRegs a src res st)
    (hc : SwapClob c src res st) {s₀ : MachineData} {g : CellG w.mem}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) w.mem.bytes) (n : Nat)
    (x : MachineState) (hx : x.pc = p.toExecutable.addrOf 0 ∧ CellHead w c a s₀ g x.data) :
    Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g)
      (LoopExit p w c a s₀ g (fun t => ExchangePost w g a src res s₀ t.data) n) (x, n) := by
  subst hp
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hkn hm hag
  subst hpc
  refine SegStep.label (k := 0) rfl ?_
  refine loadHead R rfl LoopExit.downClosed hr.a_res.symm hc.res hc.excl htag hal hA hm hag
    fun s1 hA1 hd1 hu1 hres1 hag1 hv1 hk1 => ?_
  have hsrc : xval s1 src = xval s₀ src := by
    rw [hk1 _ hr.src_res]; exact xval_of_agree hag hc.src
  refine storeTail R (K := 2) rfl rfl rfl rfl hr.src_st.symm hr.a_st.symm hc.st hc.excl htag hal
    hA1 (hd1 ▸ hm) (Known.of_unknownMem hu1 hkn) hres1 hag1 fun hm2 => ⟨?_, ?_⟩
  · rw [hsrc] at hm2 ⊢; exact hm2
  · simp only [xval]; rw [xval_setXReg_ne _ _ hr.res_st]; exact hv1

/-- **The exchange loop's budgeted run**: from the entry with any budget, the run reaches the
end with the postcondition and the clobber guarantee, keeping the invariant at every state. -/
theorem swapLoop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = swapLoop w o a src res st retry) (hr : SwapRegs a src res st)
    (hc : SwapClob c src res st) {s₀ : MachineData} {g : CellG w.mem}
    (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ ExchangePost w g a src res s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  exact retry_eventually (I := LoopInv w c a s₀ g)
    (Head := fun x => x.pc = p.toExecutable.addrOf 0 ∧ CellHead w c a s₀ g x.data)
    (post := fun t => atEnd (M := machine) p l t ∧ ExchangePost w g a src res s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => swap_body R hp hr hc htag hal n x hx) n ⟨s₀, p.toExecutable.addrOf 0⟩
    ⟨rfl, rfl, hkn, hm, Clobbers.Agree.refl _ _⟩

theorem SwapRegs.of_nodup (h : [a, src, res, st].Nodup) : SwapRegs a src res st := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Swap

/-! ## The exchange contract -/

/-- **`atomic_exchange` by the exclusive loop** (`swapLoop`, on a path without `lse`), as a
`Progressing` fragment with the rely `FinFail`: from `CellG.HoldsX` (an untagged, naturally
aligned object at `A = a` holding `v`, its bytes not UNKNOWN), every run keeps the frame
invariant, and every run in which the invocation's store-exclusives fail finitely often ends
with `ExchangePost` (the object holding `src`'s low bits and `res` holding `v`,
zero-extended). -/
def exchangeP (p : Path) (hp : p.lse = false) (w : Width) (o : Order) (a src res st : XReg)
    (retry : Kraken.Label) (h : (InlineSpec.exchange w o a src res st retry).Valid p) :
    Progressing machine (CellG w.mem) :=
  Progressing.ofBudget
    { prog := (InlineSpec.exchange w o a src res st retry).prog p
      clobbers := (InlineSpec.exchange w o a src res st retry).clobbers p }
    (fun _ g s => g.HoldsX (xval s a) s)
    (fun _ g s₀ t => LoopInv w ((InlineSpec.exchange w o a src res st retry).clobbers p) a s₀ g t)
    (fun _ g s₀ t => ExchangePost w g a src res s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, src, res, st].Nodup := by
        have h2 := h.2.1
        simp only [InlineSpec.atomicRegs, InlineSpec.roles, InlineSpec.inputs,
          InlineSpec.outputs, hp] at h2
        exact h2
      have hr := SwapRegs.of_nodup hn
      refine swapLoop_spec (o := o) (retry := retry) R (by simp [InlineSpec.prog, hp]) hr ?_ hs n
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [InlineSpec.clobbers, InlineSpec.outputs, InlineSpec.exclusive, hp, hr.src_res,
          hr.src_st])

/-! ## The read-modify-write loop -/

section Rmw

variable {w : Width} {op : RmwOp} {o : Order} {a src res tmp st : XReg} {retry : Kraken.Label}
  {c : Clobbers}

/-- The read-modify-write loop's registers: pairwise distinct. -/
structure RmwRegs (a src res tmp st : XReg) : Prop where
  a_src : a ≠ src
  a_res : a ≠ res
  a_tmp : a ≠ tmp
  a_st : a ≠ st
  src_res : src ≠ res
  src_tmp : src ≠ tmp
  src_st : src ≠ st
  res_tmp : res ≠ tmp
  res_st : res ≠ st
  tmp_st : tmp ≠ st

theorem RmwRegs.of_nodup (h : [a, src, res, tmp, st].Nodup) : RmwRegs a src res tmp st := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- What the loop needs of its clobbers: it writes `res`, `tmp`, `st` and the monitor, never
`src`. -/
structure RmwClob (c : Clobbers) (src res tmp st : XReg) : Prop where
  res : res ∈ c.xregs
  tmp : tmp ∈ c.xregs
  st : st ∈ c.xregs
  src : src ∉ c.xregs
  excl : c.excl = true

/-- **One iteration of the read-modify-write loop**: `ld{a}xr res, [a]`, `opIns` (nand's two
instructions with the invariant at its middle state), then the store and the back edge. -/
theorem rmw_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = rmwLoop w op o a src res tmp st retry) (hr : RmwRegs a src res tmp st)
    (hc : RmwClob c src res tmp st) {s₀ : MachineData} {g : CellG w.mem}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) w.mem.bytes) (n : Nat)
    (x : MachineState) (hx : x.pc = p.toExecutable.addrOf 0 ∧ CellHead w c a s₀ g x.data) :
    Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g)
      (LoopExit p w c a s₀ g (fun t => FetchOpPost w op g a src res s₀ t.data) n) (x, n) := by
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hkn hm hag
  subst hpc
  have hget : ∀ i (h : i < (opIns w op tmp res src).length),
      p[2 + i]? = some (opIns w op tmp res src)[i] := by
    intro i h; subst hp
    rw [Nat.add_comm]
    simp only [rmwLoop, List.cons_append, List.nil_append,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  have hk1 : p[2 + (opIns w op tmp res src).length]? = some (stxW w (rel o) st tmp a) := by
    subst hp
    rw [show 2 + (opIns w op tmp res src).length = (opIns w op tmp res src).length + 1 + 1 by
      omega]
    simp only [rmwLoop, List.cons_append, List.nil_append,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  have hk2 : p[2 + (opIns w op tmp res src).length + 1]? = some (cbnzW st retry) := by
    subst hp
    rw [show 2 + (opIns w op tmp res src).length + 1 =
      (opIns w op tmp res src).length + 1 + 1 + 1 by omega]
    simp only [rmwLoop, List.cons_append, List.nil_append,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]; simp
  have hlen : p.length = 2 + (opIns w op tmp res src).length + 2 := by
    subst hp; simp [rmwLoop]; omega
  refine SegStep.label (k := 0) (by subst hp; rfl) ?_
  refine loadHead R (by subst hp; rfl) LoopExit.downClosed hr.a_res.symm hc.res hc.excl htag hal
    hA hm hag fun s1 hA1 hd1 hu1 hres1 hag1 hv1 hk1' => ?_
  have hsrc : xval s1 src = xval s₀ src := by
    rw [hk1' _ hr.src_res]; exact xval_of_agree hag hc.src
  have hm1 : s1.dmem =⋆ Cell w.mem (xval s₀ a) g.v ⋆ g.F := hd1 ▸ hm
  refine SegStep.opIns (k := 2) LoopExit.downClosed hget ⟨⟨_, hm1⟩, hag1⟩
    (not_atEnd (hget 0 (by simp [opIns_eq])) (by
      simp only [opIns_eq, List.getElem_cons_zero]; exact aluIns_instr ..) s1)
    (fun hn => ⟨⟨⟨_, hm1⟩, Clobbers.Agree.setXReg hag1 hc.tmp _⟩, not_atEnd
      (hget 1 (by subst hn; simp [opIns_eq])) (by subst hn; exact mvnR_instr ..) _⟩) ?_
  let t := opVal w op (xval s1 res) (xval s1 src)
  refine storeTail R hk1 hk2 hlen (by subst hp; rfl) hr.tmp_st.symm hr.a_st.symm hc.st hc.excl
    htag hal (by rw [xval_set_ne _ _ hr.a_tmp]; exact hA1) hm1 (Known.of_unknownMem hu1 hkn)
    (store_sees_reservation hres1 rfl (by
      simp only [baseOf, getRegOrSp_low_reg]; rw [xval_setXReg_ne _ _ hr.a_tmp]))
    (Clobbers.Agree.setXReg hag1 hc.tmp t) fun hm2 => ⟨?_, ?_⟩
  · have hval : low w (xval { s1 with regs := s1.regs.setXReg tmp t } tmp) =
        op.apply g.v (low w (xval s₀ src)) := by
      show low w ((s1.regs.setXReg tmp (opVal w op (xval s1 res) (xval s1 src))).getXReg
        tmp).toBitVec = _
      rw [xval_setXReg_self, low_opVal, hv1, low_setWidth, hsrc]
    rw [hval] at hm2 ⊢; exact hm2
  · simp only [xval]
    rw [xval_setXReg_ne _ _ hr.res_st, xval_setXReg_ne _ _ hr.res_tmp]; exact hv1

/-- **The read-modify-write loop's budgeted run.** -/
theorem rmwLoop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = rmwLoop w op o a src res tmp st retry) (hr : RmwRegs a src res tmp st)
    (hc : RmwClob c src res tmp st) {s₀ : MachineData} {g : CellG w.mem}
    (hpre : g.HoldsX (xval s₀ a) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (LoopInv w c a s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ FetchOpPost w op g a src res s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  exact retry_eventually (I := LoopInv w c a s₀ g)
    (Head := fun x => x.pc = p.toExecutable.addrOf 0 ∧ CellHead w c a s₀ g x.data)
    (post := fun t => atEnd (M := machine) p l t ∧ FetchOpPost w op g a src res s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => rmw_body R hp hr hc htag hal n x hx) n ⟨s₀, p.toExecutable.addrOf 0⟩
    ⟨rfl, rfl, hkn, hm, Clobbers.Agree.refl _ _⟩

end Rmw

/-! ## The strong compare-exchange loop -/

section Cas

variable {w : Width} {sOrd : Order} {a e des exp obs st res : XReg}
  {retry fail done : Kraken.Label} {c : Clobbers}

/-- The compare-exchange loop's registers: pairwise distinct. -/
structure CasRegs (a e des exp obs st res : XReg) : Prop where
  a_e : a ≠ e
  a_des : a ≠ des
  a_exp : a ≠ exp
  a_obs : a ≠ obs
  a_st : a ≠ st
  a_res : a ≠ res
  e_des : e ≠ des
  e_exp : e ≠ exp
  e_obs : e ≠ obs
  e_st : e ≠ st
  e_res : e ≠ res
  des_exp : des ≠ exp
  des_obs : des ≠ obs
  des_st : des ≠ st
  des_res : des ≠ res
  exp_obs : exp ≠ obs
  exp_st : exp ≠ st
  exp_res : exp ≠ res
  obs_st : obs ≠ st
  obs_res : obs ≠ res
  st_res : st ≠ res

theorem CasRegs.of_nodup (h : [a, e, des, exp, obs, st, res].Nodup) :
    CasRegs a e des exp obs st res := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8, h9, h10, h11⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h16, h17, h18⟩, ⟨h19, h20⟩, h21, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21⟩

/-- What the loop needs of its clobbers: it writes `exp`, `obs`, `st`, `res`, the flags and the
monitor, never `des`. -/
structure CasClob (c : Clobbers) (des exp obs st res : XReg) : Prop where
  exp : exp ∈ c.xregs
  obs : obs ∈ c.xregs
  st : st ∈ c.xregs
  res : res ∈ c.xregs
  des : des ∉ c.xregs
  nzcv : c.nzcv = true
  excl : c.excl = true

/-- The invariant at every state: the object and the expected slot hold some values, framed off
from `F`, and the state agrees with the entry outside the clobbers. -/
def CasInv (w : Width) (c : Clobbers) (a e : XReg) (s₀ : MachineData) (g : CasG w.mem)
    (t : MachineState) : Prop :=
  (∃ v x : BitVec w.mem.bits,
    t.data.dmem =⋆ Cell w.mem (xval s₀ a) v ⋆ Cell w.mem (xval s₀ e) x ⋆ g.F) ∧
    c.Agree s₀ t.data

/-- The loop head's state. -/
def CasHead (w : Width) (c : Clobbers) (a e exp : XReg) (s₀ : MachineData) (g : CasG w.mem)
    (s : MachineData) : Prop :=
  xval s a = xval s₀ a ∧ xval s e = xval s₀ e ∧ xval s exp = g.exp.setWidth 64 ∧
    Known s (xval s₀ a) w.mem.bytes ∧
    (s.dmem =⋆ Cell w.mem (xval s₀ a) g.cur ⋆ Cell w.mem (xval s₀ e) g.exp ⋆ g.F) ∧
    c.Agree s₀ s

/-- The final predicate of one iteration. -/
def CasExit (p : Kraken.AArch64.Program) [l : WellFormedLayout p] (w : Width) (c : Clobbers)
    (a e des exp obs res : XReg) (s₀ : MachineData) (g : CasG w.mem) (n : Nat)
    (y : MachineState × Nat) : Prop :=
  (atEnd (M := machine) p l y.1 ∧ CasPost w g a e des obs res s₀ y.1.data ∧ c.Agree s₀ y.1.data) ∨
    ((y.1.pc = p.toExecutable.addrOf 1 ∧ CasHead w c a e exp s₀ g y.1.data) ∧ y.2 < n)

theorem CasExit.downClosed {p : Kraken.AArch64.Program} [l : WellFormedLayout p] {w : Width}
    {c : Clobbers} {a e des exp obs res : XReg} {s₀ : MachineData} {g : CasG w.mem} {n : Nat} :
    DownClosed (CasExit p w c a e des exp obs res s₀ g n) :=
  (DownClosed.of_state fun t : MachineState => atEnd (M := machine) p l t ∧
      CasPost w g a e des obs res s₀ t.data ∧ c.Agree s₀ t.data).or
    ((DownClosed.of_state fun t : MachineState =>
      t.pc = p.toExecutable.addrOf 1 ∧ CasHead w c a e exp s₀ g t.data).and (DownClosed.lt n))

/-- **One iteration of the strong compare-exchange loop**, from the head (`retry`, directive 1):
the compare-mismatch exit, the success exit, or the head again with less budget. -/
theorem cas_body (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = casLoop w false sOrd a e des exp obs st res retry fail done)
    (hr : CasRegs a e des exp obs st res) (hc : CasClob c des exp obs st res)
    {s₀ : MachineData} {g : CasG w.mem}
    (htag : tagged (xval s₀ a) = false) (hal : Aligned (xval s₀ a) w.mem.bytes) (n : Nat)
    (x : MachineState) (hx : x.pc = p.toExecutable.addrOf 1 ∧ CasHead w c a e exp s₀ g x.data) :
    Seg R p (atEnd (M := machine) p l) (CasInv w c a e s₀ g)
      (CasExit p w c a e des exp obs res s₀ g n) (x, n) := by
  subst hp
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hE, hx, hkn, hm, hag⟩ := hx
  dsimp only at hpc hA hE hx hkn hm hag
  subst hpc
  have hΦ : DownClosed (CasExit (casLoop w false sOrd a e des exp obs st res retry fail done) w c
      a e des exp obs res s₀ g n) := CasExit.downClosed
  refine SegStep.label (k := 1) rfl ?_
  -- `ld{a}xr obs, [a]`: `obs` gets `cur`, the monitor the reservation.
  have hmA : s.dmem =⋆ Cell w.mem (xval s₀ a) g.cur ⋆ (Cell w.mem (xval s₀ e) g.exp ⋆ g.F) := by
    rw [← Std.ExtHashMap.sep_assoc]; exact hm
  refine segNext (k := 2) rfl (ldxW_instr ..) hΦ (fun _ _ _ => by
      rw [Interp.ldxW_eq (hA ▸ htag) (hA ▸ hal) (hA ▸ hmA), hA])
    ⟨⟨_, _, hm⟩, hag⟩ ?_
  let s1 : MachineData := { s with
    excl := .exclusiveAccess ⟨xval s₀ a, w.mem.bytes, false, true⟩
    regs := s.regs.setXReg obs (g.cur.setWidth 64) }
  have hag1 : c.Agree s₀ s1 := Clobbers.Agree.setXReg (Clobbers.Agree.excl hag hc.excl
    (.exclusiveAccess ⟨xval s₀ a, w.mem.bytes, false, true⟩)) hc.obs (g.cur.setWidth 64)
  have hx1 : ∀ r, r ≠ obs → xval s1 r = xval s r := fun r hr => by
    simp only [s1, xval]; rw [xval_setXReg_ne _ _ hr]
  have hobs1 : xval s1 obs = g.cur.setWidth 64 := by simp only [s1, xval, xval_setXReg_self]
  have hres1 : Reserved (baseOf a) w.mem.bytes false s1 := by
    simp only [Reserved, eval_baseOf, hx1 a hr.a_obs, hA]; rfl
  -- `cmp obs, exp`: Z exactly when `cur = exp`.
  refine segNext (k := 3) rfl (cmpW_instr ..) hΦ
    (s' := { s1 with status := cmpFlags w s1 obs exp })
    (fun _ _ _ => Interp.cmpW_eq) ⟨⟨_, _, hm⟩, hag1⟩ ?_
  let s2 : MachineData := { s1 with status := cmpFlags w s1 obs exp }
  have hag2 : c.Agree s₀ s2 := Clobbers.Agree.status hag1 hc.nzcv (cmpFlags w s1 obs exp)
  have hz : s2.status.z = decide (g.cur = g.exp) :=
    cmpFlags_z_eq hobs1 (by rw [hx1 _ hr.exp_obs]; exact hx)
  refine segCond (k := 4) rfl ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bcondNE_eq) ⟨⟨_, _, hm⟩, hag2⟩
    (fun hne => ?_) (fun heq => ?_)
  · -- The compare failed: `fail`, then `str obs, [e]; mov res, #0`, and the end.
    have hne' : g.cur ≠ g.exp := by
      intro h; rw [hz, h] at hne; simp at hne
    rw [label!_eq_addrOf (j := 9) rfl]
    refine SegStep.label (k := 9) rfl ?_
    have hmE : s2.dmem =⋆ Cell w.mem (xval s₀ e) g.exp ⋆ (Cell w.mem (xval s₀ a) g.cur ⋆ g.F) := by
      rw [Std.ExtHashMap.sep_comm_l, ← Std.ExtHashMap.sep_assoc]; exact hm
    have hE2 : xval s2 e = xval s₀ e := by rw [hx1 _ hr.e_obs]; exact hE
    refine segNext (k := 10) rfl (strW_instr ..) hΦ
      (fun _ _ _ => by rw [Interp.strW_eq (hE2 ▸ hmE), hE2])
      ⟨⟨_, _, hm⟩, hag2⟩ ?_
    have hm3 : Mem.storeInt s2.dmem (xval s₀ e) w.mem.bytes (low w (xval s2 obs)).toInt =⋆
        Cell w.mem (xval s₀ a) g.cur ⋆ Cell w.mem (xval s₀ e) g.cur ⋆ g.F := by
      have := cell_store hmE g.cur
      rw [Std.ExtHashMap.sep_comm_l, ← Std.ExtHashMap.sep_assoc] at this
      rw [show xval s2 obs = g.cur.setWidth 64 from hobs1, low_setWidth]; exact this
    let s3 : MachineData := { s2 with
      dmem := Mem.storeInt s2.dmem (xval s₀ e) w.mem.bytes (low w (xval s2 obs)).toInt }
    have hag3 : c.Agree s₀ s3 := Clobbers.Agree.dmem hag2 _
    refine segNext (k := 11) rfl ⟨_, rfl⟩ hΦ
      (s' := { s3 with regs := s3.regs.setXReg res (BitVec.ofNat 64 0) })
      (fun _ _ _ => Interp.movImm_eq_of_lt (by decide)) ⟨⟨_, _, hm3⟩, hag3⟩ ?_
    have hag4 := Clobbers.Agree.setXReg hag3 hc.res (BitVec.ofNat 64 0)
    refine SegStep.label (k := 12) rfl ?_
    refine .done _ ⟨⟨⟨_, _, hm3⟩, hag4⟩, Or.inl ⟨rfl, ⟨false, ?_, ?_, ?_⟩, hag4⟩⟩
    · simp only [CasResult, Ne.symm hne', ite_false, true_and]; exact hm3
    · simp only [xval, xval_setXReg_self]; rfl
    · simp only [xval]; rw [xval_setXReg_ne _ _ hr.obs_res]; exact hobs1
  · -- Equal: the store-exclusive.
    have heq' : g.cur = g.exp := by
      rw [hz] at heq; simpa using heq
    have hA2 : xval s2 a = xval s₀ a := by rw [hx1 _ hr.a_obs]; exact hA
    have hres2 : Reserved (baseOf a) w.mem.bytes false s2 := store_sees_reservation hres1 rfl rfl
    have hdes : xval s2 des = xval s₀ des := by
      rw [hx1 _ hr.des_obs]; exact xval_of_agree hag hc.des
    refine segStxW (k := 5) (x := des) rfl hr.des_st.symm hr.a_st.symm hA2 htag hal hmA hkn
      hres2 ⟨⟨_, _, hm⟩, hag2⟩ ?_ ?_
    · -- It passed: `st = 0`, then `mov res, #1; b done`.
      have e2 : passSt s2 (reg .W32 st) (xval s₀ a) w.mem.bytes (low w (xval s2 des)) =
          { s2 with
            excl := .openAccess
            dmem := Mem.storeInt s2.dmem (xval s₀ a) w.mem.bytes (low w (xval s₀ des)).toInt
            regs := s2.regs.setXReg st 0 } := by
        simp [passSt, reg, setRegOrZr_low_reg, hdes]
      rw [e2]
      have hm3 : Mem.storeInt s2.dmem (xval s₀ a) w.mem.bytes (low w (xval s₀ des)).toInt =⋆
          Cell w.mem (xval s₀ a) (low w (xval s₀ des)) ⋆ Cell w.mem (xval s₀ e) g.exp ⋆ g.F := by
        have := cell_store hmA (low w (xval s₀ des))
        rw [← Std.ExtHashMap.sep_assoc] at this; exact this
      let s3 : MachineData := { s2 with
        excl := .openAccess
        dmem := Mem.storeInt s2.dmem (xval s₀ a) w.mem.bytes (low w (xval s₀ des)).toInt
        regs := s2.regs.setXReg st 0 }
      have hag3 : c.Agree s₀ s3 := Clobbers.Agree.setXReg (Clobbers.Agree.dmem
        (Clobbers.Agree.excl hag2 hc.excl .openAccess) _) hc.st 0
      refine segCond (k := 6) rfl ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) ⟨⟨_, _, hm3⟩, hag3⟩
        (fun h => absurd ?_ h) (fun _ => ?_)
      · simp only [xval, xval_setXReg_self]; rfl
      refine segNext (k := 7) rfl ⟨_, rfl⟩ hΦ
        (s' := { s3 with regs := s3.regs.setXReg res (BitVec.ofNat 64 1) })
        (fun _ _ _ => Interp.movImm_eq_of_lt (by decide)) ⟨⟨_, _, hm3⟩, hag3⟩ ?_
      have hag4 := Clobbers.Agree.setXReg hag3 hc.res (BitVec.ofNat 64 1)
      refine segJump (k := 8) rfl ⟨_, rfl⟩ hΦ
        (fun _ _ _ => by rw [Interp.bAlways_eq, label!_eq_addrOf (j := 12) rfl])
        ⟨⟨_, _, hm3⟩, hag4⟩ ?_
      refine SegStep.label (k := 12) rfl ?_
      refine .done _ ⟨⟨⟨_, _, hm3⟩, hag4⟩, Or.inl ⟨rfl, ⟨true, ?_, ?_, ?_⟩, hag4⟩⟩
      · simp only [CasResult, heq'.symm, ite_true, true_and]; rw [heq']; exact hm3
      · simp only [xval, xval_setXReg_self]; rfl
      · simp only [s3, xval]
        rw [xval_setXReg_ne _ _ hr.obs_res, xval_setXReg_ne _ _ hr.obs_st]; exact hobs1
    · -- It failed: `st = 1`, so the `cbnz` jumps back to `retry` with less budget.
      intro k' hn
      have e3 : failSt s2 (reg .W32 st) =
          { s2 with excl := .openAccess, regs := s2.regs.setXReg st 1 } := by
        simp [failSt, reg, setRegOrZr_low_reg]
      rw [e3]
      have hag3 := Clobbers.Agree.setXReg (Clobbers.Agree.excl hag2 hc.excl .openAccess) hc.st 1
      refine segCond (k := 6) rfl ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.cbnzW_eq) ⟨⟨_, _, hm⟩, hag3⟩
        (fun _ => ?_) (fun h => absurd ?_ h)
      · simp only [Bool.false_eq_true, ite_false]; rw [label!_eq_addrOf (j := 1) rfl]
        refine .done _ ⟨⟨⟨_, _, hm⟩, hag3⟩, Or.inr ⟨⟨rfl, ?_, ?_, ?_, hkn, hm, hag3⟩, by omega⟩⟩
        · simp only [xval]; rw [xval_setXReg_ne _ _ hr.a_st]; exact hA2
        · simp only [xval]; rw [xval_setXReg_ne _ _ hr.e_st]
          rw [show (s2.regs.getXReg e).toBitVec = xval s2 e from rfl, hx1 _ hr.e_obs]; exact hE
        · simp only [xval]; rw [xval_setXReg_ne _ _ hr.exp_st]
          rw [show (s2.regs.getXReg exp).toBitVec = xval s2 exp from rfl, hx1 _ hr.exp_obs]
          exact hx
      · simp only [xval, xval_setXReg_self]; decide

/-- **The strong compare-exchange loop's budgeted run**: `ldr exp, [e]`, then the loop from its
head. -/
theorem casLoop_spec (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    (hp : p = casLoop w false sOrd a e des exp obs st res retry fail done)
    (hr : CasRegs a e des exp obs st res) (hc : CasClob c des exp obs st res)
    {s₀ : MachineData} {g : CasG w.mem}
    (hpre : g.Holds (xval s₀ a) (xval s₀ e) s₀) (n : Nat) :
    Seg R p (atEnd (M := machine) p l) (CasInv w c a e s₀ g)
      (fun y => atEnd (M := machine) p l y.1 ∧ CasPost w g a e des obs res s₀ y.1.data ∧
        c.Agree s₀ y.1.data) (⟨s₀, p.toExecutable.addrOf 0⟩, n) := by
  obtain ⟨⟨htag, hal, hkn⟩, hm⟩ := hpre
  have hmE : s₀.dmem =⋆ Cell w.mem (xval s₀ e) g.exp ⋆ (Cell w.mem (xval s₀ a) g.cur ⋆ g.F) := by
    rw [Std.ExtHashMap.sep_comm_l, ← Std.ExtHashMap.sep_assoc]; exact hm
  have hk : p[0]? = some (ldrW w exp e) := by subst hp; rfl
  refine segNext (k := 0) hk (ldrW_instr ..)
    (DownClosed.of_state fun t : MachineState => atEnd (M := machine) p l t ∧
      CasPost w g a e des obs res s₀ t.data ∧ c.Agree s₀ t.data)
    (fun _ _ _ => Interp.ldrW_eq hmE) ⟨⟨_, _, hm⟩, Clobbers.Agree.refl _ _⟩ ?_
  exact retry_eventually (I := CasInv w c a e s₀ g)
    (Head := fun x => x.pc = p.toExecutable.addrOf 1 ∧ CasHead w c a e exp s₀ g x.data)
    (post := fun t => atEnd (M := machine) p l t ∧ CasPost w g a e des obs res s₀ t.data ∧
      c.Agree s₀ t.data)
    (fun n x hx => cas_body R hp hr hc htag hal n x hx) n _
    ⟨rfl, by simp only [xval]; rw [xval_setXReg_ne _ _ hr.a_exp],
      by simp only [xval]; rw [xval_setXReg_ne _ _ hr.e_exp], by simp only [xval,
      xval_setXReg_self], hkn, hm, Clobbers.Agree.setXReg (Clobbers.Agree.refl _ _) hc.exp _⟩

end Cas

/-! ## The compare-exchange contract -/

/-- **The expected slot's span is untagged**: its `w` bytes lie below `2 ^ 56`, without
wrapping. Its alignment is left open. The model keeps cells at distinct 64-bit addresses apart,
but under Top Byte Ignore a tagged slot address names the bytes of the untagged address below
it, which may be the object's: so, as for libatomic's buffers (`LibSpec.BuffersOk`), the
separation `CasG.Holds` states holds on the hardware only for an untagged slot. -/
def SlotUntagged (w : Width) (E : BitVec 64) : Prop := E.toNat + w.bytes ≤ 2 ^ 56

instance (w : Width) (E : BitVec 64) : Decidable (SlotUntagged w E) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- **Strong `atomic_compare_exchange` by the exclusive loop** (`casLoop`, on a path without
`lse`), as a `Progressing` fragment with the rely `FinFail`: from an untagged, naturally aligned
object at `A = a` holding `cur`, its bytes not UNKNOWN, and the expected slot at `E = e` holding
`exp`, its span untagged (`SlotUntagged`; it need not be aligned), every run keeps the frame
invariant, and every run in which the invocation's store-exclusives fail finitely often ends
with `CasResult` (on success the object holds `des`'s low bits; otherwise the slot holds `cur`),
the flag in `res` and `cur` in `obs`, zero-extended. -/
def compareExchangeP (p : Path) (hp : p.lse = false) (w : Width) (sOrd fOrd : Order)
    (a e des exp obs st res : XReg) (retry fail done : Kraken.Label)
    (h : (InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
      done).Valid p) :
    Progressing machine (CasG w.mem) :=
  Progressing.ofBudget
    { prog := (InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
        done).prog p
      clobbers := (InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
        done).clobbers p }
    (fun _ g s => g.Holds (xval s a) (xval s e) s ∧ SlotUntagged w (xval s e))
    (fun _ g s₀ t => CasInv w ((InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st
      res retry fail done).clobbers p) a e s₀ g t)
    (fun _ g s₀ t => CasPost w g a e des obs res s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      have hn : [a, e, des, exp, obs, st, res].Nodup := by
        have h2 := h.2.1
        simp only [InlineSpec.atomicRegs, InlineSpec.roles, InlineSpec.inputs,
          InlineSpec.outputs, hp] at h2
        exact h2
      have hr := CasRegs.of_nodup hn
      refine casLoop_spec (sOrd := sOrd) (retry := retry) (fail := fail) (done := done) R
        (by simp [InlineSpec.prog, hp]) hr ?_ hs.1 n
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [InlineSpec.clobbers, InlineSpec.outputs, InlineSpec.setsFlags,
          InlineSpec.exclusive, hp, hr.des_exp, hr.des_obs, hr.des_st, hr.des_res])

/-! ## The fetch-op contract -/

/-- `atomic_fetch_op` is the exclusive loop on a path without `lse`, and for NAND (which has no
LSE form) on every path. -/
theorem fetchOp_loop {p : Path} {op : RmwOp} (hp : p.lse = false ∨ op = .nand) (w : Width)
    (o : Order) (a src res tmp st : XReg) (retry : Kraken.Label) :
    (InlineSpec.fetchOp w op o a src res tmp st retry).prog p =
        rmwLoop w op o a src res tmp st retry ∧
      (InlineSpec.fetchOp w op o a src res tmp st retry).outputs p = [res, tmp, st] ∧
      (InlineSpec.fetchOp w op o a src res tmp st retry).exclusive p = true := by
  rcases hp with h | rfl
  · simp [InlineSpec.prog, InlineSpec.outputs, InlineSpec.exclusive, h]
  · cases p.lse <;> simp [InlineSpec.prog, InlineSpec.outputs, InlineSpec.exclusive, LseOp.of?]

/-- **`atomic_fetch_op` by the exclusive loop** (`rmwLoop`: on a path without `lse`, and for
NAND on every path), as a `Progressing` fragment with the rely `FinFail`: from an untagged,
naturally aligned object at `A = a` holding `v`, its bytes not UNKNOWN, every run keeps the
frame invariant, and every run in which the invocation's store-exclusives fail finitely often
ends with the object holding `op v src` (`RmwOp.apply`, at the access width) and `res` holding
`v`, zero-extended. -/
def fetchOpP (p : Path) (w : Width) (op : RmwOp) (hp : p.lse = false ∨ op = .nand) (o : Order)
    (a src res tmp st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.fetchOp w op o a src res tmp st retry).Valid p) :
    Progressing machine (CellG w.mem) :=
  Progressing.ofBudget
    { prog := (InlineSpec.fetchOp w op o a src res tmp st retry).prog p
      clobbers := (InlineSpec.fetchOp w op o a src res tmp st retry).clobbers p }
    (fun _ g s => g.HoldsX (xval s a) s)
    (fun _ g s₀ t => LoopInv w ((InlineSpec.fetchOp w op o a src res tmp st retry).clobbers p)
      a s₀ g t)
    (fun _ g s₀ t => FetchOpPost w op g a src res s₀ t.data)
    (h := fun R _ l g s₀ n hs => by
      obtain ⟨hprog, hout, hex⟩ := fetchOp_loop hp w o a src res tmp st retry
      have hn : [a, src, res, tmp, st].Nodup := by
        have h2 := h.2.1
        simp only [InlineSpec.atomicRegs, InlineSpec.roles, hout] at h2
        exact h2
      have hr := RmwRegs.of_nodup hn
      refine rmwLoop_spec (o := o) (retry := retry) R hprog hr ?_ hs n
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [InlineSpec.clobbers, hout, hex, hr.src_res, hr.src_tmp, hr.src_st])

/-! ## The ties to the checked constructor

What `inlineBlock` accepts is what the contracts are about: the block's code and clobbers are the
contract's, and the block's validity is the contract's premise. -/

theorem exchangeP_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {w : Width}
    {o : Order} {a src res st : XReg} {retry : Kraken.Label}
    (hb : inlineBlock p (.exchange w o a src res st retry) = .ok b) :
    ∃ h, (exchangeP p hp w o a src res st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

/-- On every path for NAND. -/
theorem fetchOpP_eq_ok {p : Path} {b : InlineBlock} {w : Width} {op : RmwOp}
    (hp : p.lse = false ∨ op = .nand) {o : Order} {a src res tmp st : XReg}
    {retry : Kraken.Label} (hb : inlineBlock p (.fetchOp w op o a src res tmp st retry) = .ok b) :
    ∃ h, (fetchOpP p w op hp o a src res tmp st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem compareExchangeP_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = false) {w : Width}
    {sOrd fOrd : Order} {a e des exp obs st res : XReg} {retry fail done : Kraken.Label}
    (hb : inlineBlock p (.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
      done) = .ok b) :
    ∃ h, (compareExchangeP p hp w sOrd fOrd a e des exp obs st res retry fail done h).toFragment =
      b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

end AArch64Asm.Atomic
