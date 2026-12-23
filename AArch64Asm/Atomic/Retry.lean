/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Step
public import AArch64Asm.Effect
public import VerifiedAsm.Budget
import all Kraken.Mem

/-!
# Atomics on AArch64: exclusive retry loops

The proof technique for the blocks whose code retries a store-exclusive, which are `Progressing`
(`VerifiedAsm.Progressing`) with the rely that the invocation's store-exclusives fail only finitely
often. Their premise is a guarded budgeted run for every initial budget
(`Progressing.ofBudget`): a run of the budgeted step (`VerifiedAsm.budget`, a `false` of the
label costs one), with an invariant at every state and no step from a stop.

* **Segments** (`Seg R p stop I Φ`): a guarded budgeted run of `p` whose final predicate `Φ` is
  over the state and the budget left, so that a loop body can end back at its head with less
  budget. The first-stop guard `stop` is separate from `Φ`. Steps:
  - `SegStep.next`/`SegStep.jump`, from an instruction's `Effects.All` equation (the `Interp.*`
    lemmas), at the same budget. The budget the step leaves is at most the one it starts with
    (`VerifiedAsm.AllB_of_All`), which a down-closed `Φ` absorbs (`Always.budget_anti`);
  - `SegStep.label`, a zero-size label;
  - **the labelled store-exclusive** (`SegStep.stxr` and the other seven forms), with the
    reservation premise: the passing branch at the same budget, and the failing branch at `k`
    when the budget is `k + 1`. Its budgeted step is
    `Interp.interpStoreExclusiveOverlaps_reserved_AllB`.
* **The retry rule** (`retry_eventually`): if each iteration from a loop head reaches the
  postcondition or a head with strictly less budget, every head reaches the postcondition. An
  iteration loops back only through a failed store-exclusive, the only step that lowers the
  budget, so the budget is the variant (Kraken's `tailrec_loop` with the budget as the ghost;
  here, strong induction on it).
* **The reservation across a window** (`store_sees_reservation`): `Reserved` transfers to a
  later state with the same monitor and the same base register value. The store-exclusive's own
  lemma supplies its other premises (the address supported, the bytes framed and `Known`, no
  register overlap). `ldxr_reserved` and `ldxp_reserved` are the load-exclusive's result states.
-/

open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## The retry rule -/

/-- **The retry rule over the invocation's budget.** If every iteration from a loop head ends at
the postcondition or back at a head with strictly less budget, every head reaches the
postcondition. -/
theorem retry_eventually {S : Type} {I : S → Prop} {T : S × Nat → ((S × Nat) → Prop) → Prop}
    {Head post : S → Prop}
    (hbody : ∀ n x, Head x →
      Always (fun y : S × Nat => I y.1) T (fun y => post y.1 ∨ (Head y.1 ∧ y.2 < n)) (x, n)) :
    ∀ n x, Head x → Always (fun y : S × Nat => I y.1) T (fun y => post y.1) (x, n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x hx
    refine Always.trans (hbody n x hx) ?_
    rintro ⟨y, m⟩ hI (hp | ⟨hh, hlt⟩)
    · exact Eventually.done _ ⟨hI, hp⟩
    · exact ih m hlt y hh

/-! ## Segments -/

/-- A guarded budgeted segment of `p` against `R`: `I` at every state, no step from a `stop`
state, ending where `Φ` holds of the state and the budget left. -/
abbrev Seg [PACFunction] (R : SymbolResolver) (p : Kraken.AArch64.Program) [Kraken.Layout p]
    (stop I : MachineState → Prop) (Φ : MachineState × Nat → Prop) (y : MachineState × Nat) :
    Prop :=
  Always (fun y : MachineState × Nat => I y.1)
    (fun y P => ¬ stop y.1 ∧
      budget machine R p.toExecutable y P) Φ y

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [l : WellFormedLayout p] {k : Nat}
  {stop I : MachineState → Prop} {Φ : MachineState × Nat → Prop} {s : MachineData} {n : Nat}

/-- An instruction has positive size. -/
theorem size_pos_of_instr {i : Instr} (hk : p[k]? = some (.instr i)) : 0 < l.size k := by
  simp only [Kraken.Layout.size, hk]
  exact l.instrSize_pos k

namespace SegStep

variable [PACFunction]

/-- **One step that falls through**, from the instruction's `Effects.All` equation. -/
theorem next {i : Instr} (hk : p[k]? = some (.instr i)) (hΦ : DownClosed Φ) {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) next jmp).All P =
        (next s').All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (h : Seg R p stop I Φ (⟨s', p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  Always.budget_at_all (M := machine) R hk (size_pos_of_instr hk) hΦ hI hns
    (Q := fun st => st = ⟨s', p.toExecutable.addrOf (k + 1)⟩) (Eq.mpr (hd _ _ _) rfl)
    (fun _ h' => h' ▸ h)

/-- **One step that jumps** to `a`. -/
theorem jump {i : Instr} (hk : p[k]? = some (.instr i)) (hΦ : DownClosed Φ) {s' : MachineData}
    {a : Int64}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) next jmp).All P =
        (jmp a s').All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (h : Seg R p stop I Φ (⟨s', a⟩, n)) : Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  Always.budget_at_all (M := machine) R hk (size_pos_of_instr hk) hΦ hI hns
    (Q := fun st => st = ⟨s', a⟩) (Eq.mpr (hd _ _ _) rfl) (fun _ h' => h' ▸ h)

/-- **A label** takes no step: it has the address of the next directive. -/
theorem label {lb : Kraken.Label} (hk : p[k]? = some (.label lb))
    (h : Seg R p stop I Φ (⟨s, p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  have hlt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  have hz : l.size k = 0 := by simp only [Kraken.Layout.size, hk]
  rwa [addrOf_succ_of_size_zero hlt hz] at h

/-- A conditional step (`b.cond`, `cbz`, `cbnz`), from its `Effects.All` equation: the step
continues at `t` when `c` holds and at the next directive otherwise. -/
theorem cond {i : Instr} (hk : p[k]? = some (.instr i)) (hΦ : DownClosed Φ) {c : Prop}
    [Decidable c] {t : Int64}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) next jmp).All P =
        if c then (jmp t s).All P else (next s).All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (htaken : c → Seg R p stop I Φ (⟨s, t⟩, n))
    (hnot : ¬ c → Seg R p stop I Φ (⟨s, p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  by_cases hc : c
  · exact jump hk hΦ (s' := s) (a := t) (fun nx jp P => by rw [hd]; simp only [hc, ↓reduceIte])
      hI hns (htaken hc)
  · exact next hk hΦ (s' := s) (fun nx jp P => by rw [hd]; simp only [hc, ↓reduceIte])
      hI hns (hnot hc)

end SegStep

/-! ## The labelled store-exclusive -/

namespace Interp

open AArch64Asm.Interp

section
variable {mem : BaseAddrExpr} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}

/-- **A reserved store-exclusive under a budget**: the passing branch at the same budget, and,
when the budget is `k + 1`, the failing branch at `k`. The label comes after the address checks
and the monitor's exact match, and before the write requirement; the failing branch's access
choice gives two equal conjuncts. -/
theorem interpStoreExclusiveOverlaps_reserved_AllB {st : RegOrZr .W32} {dataOverlap : Bool}
    {bytes : Nat} {pair : Bool} {w : Nat} {v : BitVec w} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = bytes)
    (hkn : Known s A bytes) (hres : Reserved mem bytes pair s) (hov : dataOverlap = false)
    (hbase : st.isBase mem.base = false) (next : MachineData → Effects)
    {Q : MachineState × Nat → Prop} :
    AllB (mem.interpStoreExclusiveOverlaps s st dataOverlap bytes pair v next) n Q ↔
      AllB (next (passSt s st A bytes v)) n Q ∧
        ∀ k, n = k + 1 → AllB (next (failSt s st)) k Q := by
  subst hA
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  have hmap' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmap
  have hk' : Known { s with excl := .openAccess } (mem.eval s)
      (Int.toBytes bytes v.toInt).length := by
    rw [Int.toBytes_length]; exact hkn
  simp only [BaseAddrExpr.interpStoreExclusiveOverlaps, hov, hbase, Bool.false_eq_true, ite_false]
  rw [BaseAddrExpr.interpStoreExclusive, BaseAddrExpr.checkSPAlignment_ok mem s _ (spOk hsp),
    MachineData.storeExclusiveAt]
  simp only [Reserved] at hres
  simp only [hres, hal, htag, hmap', Bool.not_true, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, write_of_known hk', MachineData.setRegOrZr, passSt, failSt, Mem.storeInt]
  cases n with
  | zero => simp
  | succ k => simp [Access.forall]

end

end Interp

namespace SegStep

open AArch64Asm.Interp

variable [PACFunction]

variable {mem : BaseAddrExpr} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}
  {st : RegOrZr .W32}

/-- The budgeted step of a reserved store-exclusive form `d` whose semantics is
`interpStoreExclusiveOverlaps`, after the execute check (`hd`, by `rfl`). -/
theorem storeExclusive {i : Instr} (hk : p[k]? = some (.instr i)) {dataOverlap : Bool}
    {bytes : Nat} {pair : Bool} {w : Nat} {v : BitVec w}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
      @Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) next jmp =
        .require_exec_access (Step.range p k)
          (fun _ => mem.interpStoreExclusiveOverlaps s st dataOverlap bytes pair v next))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (htag : tagged A = false) (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = bytes) (hkn : Known s A bytes) (hres : Reserved mem bytes pair s)
    (hov : dataOverlap = false) (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A bytes v, p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  Always.budget_at (M := machine) R hk (size_pos_of_instr hk) hI hns (by
    show AllB (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) _ _) n _
    rw [hd, AllB_require_exec_access]
    exact (Atomic.Interp.interpStoreExclusiveOverlaps_reserved_AllB hA hsp htag hal hm hl hkn hres
      hov hbase _).mpr ⟨hpass, hfail⟩)

/-- **`stxr` (and `stlxr`), reserved, under a budget.** -/
theorem stxr {w : RegWidth} {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STXR st src mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hkn : Known s A w.bytes) (hres : Reserved mem w.bytes false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A w.bytes (s.regs.getRegOrZr src),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stlxr {w : RegWidth} {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLXR st src mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hkn : Known s A w.bytes) (hres : Reserved mem w.bytes false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A w.bytes (s.regs.getRegOrZr src),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stxrb {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STXRB st src mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hkn : Known s A 1) (hres : Reserved mem 1 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A 1 ((s.regs.getRegOrZr src).take 8),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stxrh {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STXRH st src mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hkn : Known s A 2) (hres : Reserved mem 2 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A 2 ((s.regs.getRegOrZr src).take 16),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stlxrb {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLXRB st src mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hkn : Known s A 1) (hres : Reserved mem 1 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A 1 ((s.regs.getRegOrZr src).take 8),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stlxrh {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLXRH st src mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hkn : Known s A 2) (hres : Reserved mem 2 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A 2 ((s.regs.getRegOrZr src).take 16),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stxp {w : RegWidth} {src1 src2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STXP st src1 src2 mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hkn : Known s A w.pair.bytes)
    (hres : Reserved mem w.pair.bytes true s) (hov : (st.same src1 || st.same src2) = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A w.pair.bytes
      (s.regs.getRegOrZr src2 ++ s.regs.getRegOrZr src1), p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

theorem stlxp {w : RegWidth} {src1 src2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLXP st src1 src2 mem⟩)) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hkn : Known s A w.pair.bytes)
    (hres : Reserved mem w.pair.bytes true s) (hov : (st.same src1 || st.same src2) = false)
    (hbase : st.isBase mem.base = false)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s st A w.pair.bytes
      (s.regs.getRegOrZr src2 ++ s.regs.getRegOrZr src1), p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) :=
  storeExclusive hk (fun _ _ => rfl) hA hsp htag hal hm hl hkn hres hov hbase hI hns hpass hfail

end SegStep

/-! ## The reservation across a window -/

/-- A register write that is not to the base keeps the base's value. -/
theorem getRegOrSp_setRegOrZr_of_not_isBase {w : RegWidth} (regs : Reg64s) (r : RegOrZr w)
    (b : RegOrSp .W64) (v : w.type) (h : r.isBase b = false) :
    (regs.setRegOrZr r v).getRegOrSp b = regs.getRegOrSp b := by
  rcases r with ⟨r, w⟩
  rcases b with ⟨b, _⟩
  cases r with
  | XZR => cases w <;> simp
  | reg a =>
    cases b with
    | SP => cases w <;> simp [SP_setXReg]
    | reg c =>
      have hac : c ≠ a := by
        intro hca; subst hca; revert h; simp only [RegOrZr.isBase]; cases c <;> decide
      cases w <;> simp [getXReg_setXReg_ne _ _ hac]

/-- **The reservation survives a window** that keeps the monitor and the base register's value:
`Reserved` transfers. A store-exclusive's own lemma supplies its other premises. -/
theorem store_sees_reservation {mem : BaseAddrExpr} {bytes : Nat} {pair : Bool}
    {s s' : MachineData} (hres : Reserved mem bytes pair s) (hexcl : s'.excl = s.excl)
    (hbase : s'.regs.getRegOrSp mem.base = s.regs.getRegOrSp mem.base) :
    Reserved mem bytes pair s' := by
  simp only [Reserved, BaseAddrExpr.eval] at *
  rw [hexcl, hres, hbase]

/-- The load-exclusive's result state holds its reservation, when its destination is not the
base. -/
theorem ldxr_reserved {mem : BaseAddrExpr} {s : MachineData} {A : BitVec 64} {bytes : Nat}
    {pair : Bool} {w : RegWidth} {dst : RegOrZr w} {v : w.type} (hA : mem.eval s = A)
    (hdst : dst.isBase mem.base = false) :
    Reserved mem bytes pair
      { s with excl := .exclusiveAccess ⟨A, bytes, pair, mem.tagChecked⟩
               regs := s.regs.setRegOrZr dst v } := by
  simp only [Reserved, BaseAddrExpr.eval, getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hdst]
  rw [← hA]; rfl

/-- The pair load-exclusive's result state holds its reservation, when neither destination is
the base. -/
theorem ldxp_reserved {mem : BaseAddrExpr} {s : MachineData} {A : BitVec 64} {bytes : Nat}
    {w : RegWidth} {dst1 dst2 : RegOrZr w} {v1 v2 : w.type} (hA : mem.eval s = A)
    (hdst1 : dst1.isBase mem.base = false) (hdst2 : dst2.isBase mem.base = false) :
    Reserved mem bytes true
      { s with excl := .exclusiveAccess ⟨A, bytes, true, mem.tagChecked⟩
               regs := (s.regs.setRegOrZr dst1 v1).setRegOrZr dst2 v2 } := by
  simp only [Reserved, BaseAddrExpr.eval, getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hdst1,
    getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hdst2]
  rw [← hA]; rfl

end AArch64Asm.Atomic
