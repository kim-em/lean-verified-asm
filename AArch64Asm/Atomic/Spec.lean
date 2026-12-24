/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.CodeStep
public import AArch64Asm.Block.Spec

/-!
# Atomics on AArch64: the premise-free blocks' contracts

`Verified` contracts (plain `step1`, no rely) for the inline atomic blocks whose code has no
back edge: loads, stores and fences on every path; on `lse`, exchange (`swp`), every fetch-op but
nand (`ld<op>`), and the strong compare-exchange (`cas`); and the weak compare-exchange on every
path (the baseline `ldxr`/`stxr` code exits through `fail` when its store-exclusive fails). The
retrying blocks are `Progressing`, by step 20.17 (the retrying blocks).

Each value takes the request's fields, its path, the path premise, and `InlineSpec.Valid p` of the
request (the registers' distinctness comes from it); its code and clobbers are the request's
(`InlineSpec.prog`, `InlineSpec.clobbers`), so the `*_eq_ok` theorems identify its fragment with
the block `inlineBlock` returns. A request's precondition and postcondition do not depend on the
path (`CodeStep`'s predicates): only the clobbers do.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## Loads, stores and fences -/

section
variable [PACFunction] {R : SymbolResolver} {w : Width} {v : BitVec w.mem.bits}
  {F : DataMem → Prop} {s : MachineData} {q : Std.Rco Int64} {L : Kraken.Labels}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {P : MachineState → Prop}

/-- The load instruction `loadProg` selects, whichever it is. -/
theorem load_eq {p : Path} {o : Order} {a dst : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (if !acq o then ldrW w dst a
      else if p.rcpc && o != .seqCst then ldaprW w dst a else ldarW w dst a) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg dst (v.setWidth 64) }).All P := by
  split
  · exact Interp.ldrW_eq hm
  · split
    · exact Interp.ldaprW_eq hal hm
    · exact Interp.ldarW_eq hal hm

/-- The store instruction `storeProg` selects. -/
theorem store_eq {o : Order} {a src : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (if rel o then stlrW w src a else strW w src a) s q next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s src)).toInt }).All P := by
  split
  · exact Interp.stlrW_eq hal hm
  · exact Interp.strW_eq hm

end

section

variable [PACFunction]

/-- **`atomic_load`** (every order, every path): `dst` gets the object's value, memory is
unchanged. -/
def loadV (p : Path) (w : Width) (o : Order) (a dst : XReg)
    (_h : (InlineSpec.load w o a dst).Valid p) : Verified (CellG w.mem) where
  prog := (InlineSpec.load w o a dst).prog p
  clobbers := (InlineSpec.load w o a dst).clobbers p
  pre _ g s := g.Holds (xval s a) s
  post _ g s s' := LoadPost w g dst s s'
  closed := InlineSpec.closed p _
  spec _ g := Block.spec_of_run fun s ⟨_, hal, hm⟩ =>
    Step.next (k := 0) rfl (fun _ _ _ => load_eq hal hm)
      (.done _ ⟨rfl, ⟨by simp [xval], rfl⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.refl _ s)
          (by simp [InlineSpec.clobbers, InlineSpec.outputs]) _⟩)

/-- **`atomic_store`** (every order, every path): the object holds `src`'s low `w` bits. -/
def storeV (p : Path) (w : Width) (o : Order) (a src : XReg)
    (_h : (InlineSpec.store w o a src).Valid p) : Verified (CellG w.mem) where
  prog := (InlineSpec.store w o a src).prog p
  clobbers := (InlineSpec.store w o a src).clobbers p
  pre _ g s := g.Holds (xval s a) s
  post _ g s s' := StorePost w g a src s s'
  closed := InlineSpec.closed p _
  spec _ _ := Block.spec_of_run fun s ⟨_, hal, hm⟩ =>
    Step.next (k := 0) rfl (fun _ _ _ => store_eq hal hm)
      (.done _ ⟨rfl, cell_store hm _, Clobbers.Agree.dmem (Clobbers.Agree.refl _ s) _⟩)

/-- **`atomic_thread_fence`** (every order, every path): nothing changes. -/
def fenceV (p : Path) (o : Order) (_h : (InlineSpec.fence o).Valid p) : Verified Unit where
  prog := (InlineSpec.fence o).prog p
  clobbers := (InlineSpec.fence o).clobbers p
  pre _ _ _ := True
  post _ _ s s' := s' = s
  closed := InlineSpec.closed p _
  spec _ _ := by
    apply Block.spec_of_run
    intro s _
    cases o
    · exact .done _ ⟨rfl, rfl, Clobbers.Agree.refl _ s⟩
    all_goals
      exact Step.next (k := 0) rfl (fun _ _ _ => Interp.dmb _)
        (.done _ ⟨rfl, rfl, Clobbers.Agree.refl _ s⟩)

/-! ## Exchange and fetch-op on `lse` -/

end

/-- `low` of a negation at the register width. -/
theorem low_neg (w : Width) (x : BitVec 64) :
    low w ((-(x.setWidth w.reg.bits)).setWidth 64) = -low w x := by
  simp only [low, BitVec.setWidth_setWidth_of_le _ w.mem_bits_le,
    BitVec.setWidth_neg_of_le w.mem_bits_le_reg,
    BitVec.setWidth_setWidth_of_le _ w.mem_bits_le_reg]

/-- `low` of a complement at the register width. -/
theorem low_not (w : Width) (x : BitVec 64) :
    low w ((~~~(x.setWidth w.reg.bits)).setWidth 64) = ~~~low w x := by
  simp only [low, BitVec.setWidth_setWidth_of_le _ w.mem_bits_le,
    BitVec.setWidth_not w.mem_bits_le_reg,
    BitVec.setWidth_setWidth_of_le _ w.mem_bits_le_reg]

section

variable [PACFunction]

/-- **`swp`**: the object gets `src`'s low bits and `res` the old value. -/
theorem swp_spec (w : Width) (o : Order) (a src res : XReg) (c : Clobbers)
    (hres : res ∈ c.xregs) (g : CellG w.mem) [WellFormedLayout (swpProg w o a src res)] :
    Kraken.FragmentSpec machine.step (swpProg w o a src res) (fun s => g.HoldsX (xval s a) s)
      (fun s s' => ExchangePost w g a src res s s' ∧ c.Agree s s') :=
  Block.spec_of_run fun s ⟨⟨_, hal, _⟩, hm⟩ =>
    Step.lseW (k := 0) rfl hal hm
      (.done _ ⟨rfl, ⟨cell_store hm _, by simp [xval]⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.dmem (Clobbers.Agree.refl _ s) _) hres _⟩)

/-- **`ld<op>`** (`lseRmw`): the object gets `op v src` and `res` the old value `v`. The `sub`
and `and` forms prepare `-src` or `~src` in `tmp` first. -/
theorem lseRmw_spec (w : Width) (op : RmwOp) (l : LseOp) (hl : LseOp.of? op = some l)
    (o : Order) (a src res tmp : XReg) (c : Clobbers) (hres : res ∈ c.xregs)
    (htmp : l.prep = true → tmp ∈ c.xregs) (hta : l.prep = true → tmp ≠ a) (g : CellG w.mem)
    [WellFormedLayout (lseRmw w l o a src res tmp)] :
    Kraken.FragmentSpec machine.step (lseRmw w l o a src res tmp) (fun s => g.HoldsX (xval s a) s)
      (fun s s' => FetchOpPost w op g a src res s s' ∧ c.Agree s s') := by
  apply Block.spec_of_run
  rintro s ⟨⟨_, hal, _⟩, hm⟩
  cases op <;> simp only [LseOp.of?, Option.some.injEq, reduceCtorEq] at hl <;> subst hl
  · exact Step.lseW (k := 0) rfl hal hm
      (.done _ ⟨rfl, ⟨cell_store hm _, by simp [xval]⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.dmem (Clobbers.Agree.refl _ s) _) hres _⟩)
  · have hat : a ≠ tmp := Ne.symm (hta rfl)
    refine Step.negR (k := 0) rfl ?_
    refine Step.lseW (k := 1) rfl (by simpa [xval, hat] using hal) (by simpa [xval, hat] using hm)
      (.done _ ⟨rfl, ⟨?_, by simp [xval]⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.dmem
          (Clobbers.Agree.setXReg (Clobbers.Agree.refl _ s) (htmp rfl) _) _) hres _⟩)
    have hv := cell_store hm (g.v - low w (xval s src))
    simp only [xval, xval_setXReg_ne _ _ hat, AtomicOp.apply, xval_setXReg_self, low_neg,
      ← BitVec.sub_eq_add_neg]
    exact hv
  · have hat : a ≠ tmp := Ne.symm (hta rfl)
    refine Step.mvnR (k := 0) rfl ?_
    refine Step.lseW (k := 1) rfl (by simpa [xval, hat] using hal) (by simpa [xval, hat] using hm)
      (.done _ ⟨rfl, ⟨?_, by simp [xval]⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.dmem
          (Clobbers.Agree.setXReg (Clobbers.Agree.refl _ s) (htmp rfl) _) _) hres _⟩)
    have hv := cell_store hm (g.v &&& low w (xval s src))
    simp only [xval, xval_setXReg_ne _ _ hat, AtomicOp.apply, xval_setXReg_self, low_not,
      BitVec.not_not]
    exact hv
  · exact Step.lseW (k := 0) rfl hal hm
      (.done _ ⟨rfl, ⟨cell_store hm _, by simp [xval]⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.dmem (Clobbers.Agree.refl _ s) _) hres _⟩)
  · exact Step.lseW (k := 0) rfl hal hm
      (.done _ ⟨rfl, ⟨cell_store hm _, by simp [xval]⟩,
        Clobbers.Agree.setXReg (Clobbers.Agree.dmem (Clobbers.Agree.refl _ s) _) hres _⟩)

/-- **`atomic_exchange` on `lse`** (`swp`): the object holds `src`'s low bits, `res` the old
value. -/
def exchangeV (p : Path) (hp : p.lse = true) (w : Width) (o : Order) (a src res st : XReg)
    (retry : Kraken.Label) (_h : (InlineSpec.exchange w o a src res st retry).Valid p) :
    Verified (CellG w.mem) where
  prog := (InlineSpec.exchange w o a src res st retry).prog p
  clobbers := (InlineSpec.exchange w o a src res st retry).clobbers p
  pre _ g s := g.HoldsX (xval s a) s
  post _ g s s' := ExchangePost w g a src res s s'
  closed := InlineSpec.closed p _
  spec _ g := FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
    (swp_spec w o a src res _ (by simp [InlineSpec.clobbers, InlineSpec.outputs, hp]) g)

/-- **`atomic_fetch_op` on `lse`**, every operation but nand (`ld<op>`): the object holds
`op v src`, `res` the old value `v`. -/
def fetchOpV (p : Path) (hp : p.lse = true) (w : Width) (op : RmwOp) (hop : op ≠ .nand)
    (o : Order) (a src res tmp st : XReg) (retry : Kraken.Label)
    (h : (InlineSpec.fetchOp w op o a src res tmp st retry).Valid p) :
    Verified (CellG w.mem) where
  prog := (InlineSpec.fetchOp w op o a src res tmp st retry).prog p
  clobbers := (InlineSpec.fetchOp w op o a src res tmp st retry).clobbers p
  pre _ g s := g.HoldsX (xval s a) s
  post _ g s s' := FetchOpPost w op g a src res s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    obtain ⟨l, hl⟩ : ∃ l, LseOp.of? op = some l := by
      cases op <;> first | exact absurd rfl hop | exact ⟨_, rfl⟩
    have hn := h.2.1
    simp only [InlineSpec.atomicRegs, InlineSpec.roles, InlineSpec.inputs, InlineSpec.outputs,
      hp, hl] at hn
    refine FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp, hl])
      (lseRmw_spec w op l hl o a src res tmp _
        (by simp only [InlineSpec.clobbers, InlineSpec.outputs, hp, hl]; split <;> simp)
        (fun hpr => by simp [InlineSpec.clobbers, InlineSpec.outputs, hp, hl, hpr])
        (fun hpr hta => by subst hta; simp [hpr] at hn) g)

/-! ## Compare-exchange on `lse` -/

end

/-- A zero-extended `w`-bit value through a register-width move (`mov` at `w.reg`). -/
theorem wide_reg (w : Width) (v : BitVec w.mem.bits) :
    ((v.setWidth 64).setWidth w.reg.bits).setWidth 64 = v.setWidth 64 := by
  have h1 := w.mem_bits_le_reg
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < w.reg.bits
  · simp [h, hi]
  · simp only [h, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge v i (Nat.le_trans h1 (Nat.le_of_not_lt h))).symm

section

variable [PACFunction]

/-- **`casLse`**: `CasResult`, the flag in `res`, the observed value in `obs`. -/
theorem casLse_spec (w : Width) (sOrd : Order) (a e des exp obs res : XReg)
    (done : Kraken.Label) (c : Clobbers) (hexp : exp ∈ c.xregs) (hobs : obs ∈ c.xregs)
    (hres : res ∈ c.xregs) (hnz : c.nzcv = true) (hn : [a, e, des, exp, obs, res].Nodup)
    (g : CasG w.mem) [WellFormedLayout (casLse w sOrd a e des exp obs res done)] :
    Kraken.FragmentSpec machine.step (casLse w sOrd a e des exp obs res done)
      (fun s => g.Holds (xval s a) (xval s e) s)
      (fun s s' => CasPost w g a e des obs res s s' ∧ c.Agree s s') := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨hae, had, haexp, haobs, hares⟩, ⟨hed, heexp, heobs, heres⟩, ⟨hdexp, hdobs, hdres⟩,
    ⟨hexpobs, hexpres⟩, hobsres⟩ := hn
  apply Block.spec_of_run
  rintro s ⟨⟨_, hal, _⟩, _, hm⟩
  have hmE : s.dmem =⋆ Cell w.mem (xval s e) g.exp ⋆ (Cell w.mem (xval s a) g.cur ⋆ g.F) := by
    sep_ac hm
  have hmA : s.dmem =⋆ Cell w.mem (xval s a) g.cur ⋆ (Cell w.mem (xval s e) g.exp ⋆ g.F) := by
    sep_ac hm
  refine Step.ldrW (k := 0) rfl hmE ?_
  refine Step.movR (k := 1) rfl ?_
  refine Step.casW (k := 2) rfl (by simpa [xval, haexp, haobs] using hal)
    (by simpa [xval, haexp, haobs] using hmA) ?_ ?_
  · intro heq
    have hce : g.cur = g.exp := by simpa [xval, hexpobs, Ne.symm hexpobs, wide_reg,
      low_setWidth] using heq
    refine Step.cmpW (k := 3) rfl ?_
    refine Step.csetEq (k := 4) rfl ?_
    refine Step.bcond (k := 5) (j := 7) rfl rfl (fun _ => ?_) (fun hz' => ?_)
    · refine AArch64Asm.Step.label (k := 7) rfl (.done _ ⟨rfl, ⟨true, ?_, ?_, ?_⟩, ?_⟩)
      · simp only [CasResult, hce, ite_true, true_and]
        have hv := cell_store hmA (low w (xval s des))
        simp only [xval, getXReg_setXReg_ne _ _ haexp, getXReg_setXReg_ne _ _ haobs,
          getXReg_setXReg_ne _ _ hdexp, getXReg_setXReg_ne _ _ hdobs] at hv ⊢
        sep_ac hv
      · simp only [xval, xval_setXReg_self]
        rw [cmpFlags_z_eq (u := g.cur) (v := g.exp) ?_ ?_]
        · simp [hce]
        · simp [xval]
        · simp [xval, hexpobs]
      · simp [xval, hobsres.1]
      · exact Clobbers.Agree.setXReg (Clobbers.Agree.status (Clobbers.Agree.setXReg
          (Clobbers.Agree.dmem (Clobbers.Agree.setXReg (Clobbers.Agree.setXReg
            (Clobbers.Agree.refl _ s) hexp _) hobs _) _) hobs _) hnz _) hres _
    · simp only [CondCode.interp] at hz'
      rw [cmpFlags_z_eq (u := g.cur) (v := g.exp) ?_ ?_] at hz'
      · simp [hce] at hz'
      · simp [xval]
      · simp [xval, hexpobs]
  · intro hne
    have hce : g.exp ≠ g.cur := fun h => hne (by simpa [xval, hexpobs, Ne.symm hexpobs, wide_reg,
      low_setWidth] using h.symm)
    refine Step.cmpW (k := 3) rfl ?_
    refine Step.csetEq (k := 4) rfl ?_
    refine Step.bcond (k := 5) (j := 7) rfl rfl (fun hz' => ?_) (fun _ => ?_)
    · simp only [CondCode.interp] at hz'
      rw [cmpFlags_z_eq (u := g.cur) (v := g.exp) ?_ ?_] at hz'
      · simp [Ne.symm hce] at hz'
      · simp [xval]
      · simp [xval, hexpobs]
    refine Step.strW (k := 6) rfl (by simpa [xval, heexp, heobs, heres] using hmE) ?_
    refine AArch64Asm.Step.label (k := 7) rfl (.done _ ⟨rfl, ⟨false, ?_, ?_, ?_⟩, ?_⟩)
    · simp only [CasResult, hce, ite_false, true_and]
      have hv := cell_store hmE g.cur
      simp only [xval, getXReg_setXReg_ne _ _ heexp, getXReg_setXReg_ne _ _ heobs,
        getXReg_setXReg_ne _ _ heres, getXReg_setXReg_self, getXReg_setXReg_ne _ _ hobsres.1,
        UInt64.toBitVec_ofBitVec, low_setWidth] at hv ⊢
      sep_ac hv
    · simp only [xval, xval_setXReg_self]
      rw [cmpFlags_z_eq (u := g.cur) (v := g.exp) ?_ ?_]
      · simp [Ne.symm hce]
      · simp [xval]
      · simp [xval, hexpobs]
    · simp [xval, hobsres.1]
    · exact Clobbers.Agree.dmem (Clobbers.Agree.setXReg (Clobbers.Agree.status
        (Clobbers.Agree.setXReg (Clobbers.Agree.setXReg (Clobbers.Agree.setXReg
          (Clobbers.Agree.refl _ s) hexp _) hobs _) hobs _) hnz _) hres _) _


/-! ## The weak exclusive compare-exchange (baseline)

`casLoop` with `weak = true` has no back edge: a failed store-exclusive exits through `fail`
(`cbnz st, fail`), so it runs under plain `step1`, both of the store-exclusive's outcomes proved.

```
0 ldr exp, [e]   1 retry:   2 ld{a}xr obs, [a]   3 cmp obs, exp   4 b.ne fail
5 st{l}xr st, des, [a]   6 cbnz st, fail   7 mov res, #1   8 b done
9 fail:   10 str obs, [e]   11 mov res, #0   12 done:
```
-/


/-! ## `Agree` through the combined updates of the exclusive steps -/

end

theorem agree_ldx {c : Clobbers} {s t : MachineData} {r : XReg} (h : c.Agree s t)
    (hc : c.excl = true) (hr : r ∈ c.xregs) (m : Monitor) (v : BitVec 64) :
    c.Agree s { t with excl := m, regs := t.regs.setXReg r v } :=
  Clobbers.Agree.setXReg (Clobbers.Agree.excl h hc m) hr v

theorem agree_passSt {c : Clobbers} {s t : MachineData} {st : XReg} (h : c.Agree s t)
    (hc : c.excl = true) (hr : st ∈ c.xregs) (A : BitVec 64) (bytes : Nat) {n : Nat}
    (v : BitVec n) : c.Agree s (passSt t (reg .W32 st) A bytes v) := by
  simp only [passSt, reg, setRegOrZr_low_reg]
  exact Clobbers.Agree.setXReg
    (s' := { t with excl := .openAccess, dmem := Mem.storeInt t.dmem A bytes v.toInt })
    (Clobbers.Agree.dmem (Clobbers.Agree.excl h hc .openAccess) _) hr _

theorem agree_failSt {c : Clobbers} {s t : MachineData} {st : XReg} (h : c.Agree s t)
    (hc : c.excl = true) (hr : st ∈ c.xregs) : c.Agree s (failSt t (reg .W32 st)) := by
  simp only [failSt, reg, setRegOrZr_low_reg]
  exact Clobbers.Agree.setXReg (s' := { t with excl := .openAccess })
    (Clobbers.Agree.excl h hc .openAccess) hr _

section CasWeak
variable [PACFunction] {w : Width} {sOrd : Order} {a e des exp obs st res : XReg}
  {retry fail done : Kraken.Label}

/-- The exit through `fail` (a mismatch, or a failed store-exclusive): the expected slot gets
the observed value, `res` gets 0. -/
theorem casWeak_failTail {R : SymbolResolver}
    [WellFormedLayout (casLoop w true sOrd a e des exp obs st res retry fail done)]
    (c : Clobbers) (hres : res ∈ c.xregs) (hobsres : obs ≠ res)
    (g : CasG w.mem) (s t : MachineData) (he : xval t e = xval s e)
    (ho : xval t obs = g.cur.setWidth 64)
    (hm : t.dmem =⋆ Cell w.mem (xval s e) g.exp ⋆ (Cell w.mem (xval s a) g.cur ⋆ g.F))
    (hag : c.Agree s t) :
    AArch64Asm.Step.Run R (casLoop w true sOrd a e des exp obs st res retry fail done)
      (fun st' => st'.pc = (casLoop w true sOrd a e des exp obs st res retry fail
          done).toExecutable.addrOf 13 ∧
        CasWeakPost w g a e des obs res s st'.data ∧ c.Agree s st'.data)
      ⟨t, (casLoop w true sOrd a e des exp obs st res retry fail done).toExecutable.addrOf 9⟩ := by
  refine AArch64Asm.Step.label (k := 9) rfl ?_
  refine Step.strW (k := 10) rfl (he ▸ hm) ?_
  refine Step.movImm (k := 11) rfl ?_
  refine AArch64Asm.Step.label (k := 12) rfl (.done _ ⟨rfl, ⟨false, ?_, ?_, ?_⟩, ?_⟩)
  · have hv := cell_store hm g.cur
    have hm' : Mem.storeInt t.dmem (xval s e) w.mem.bytes g.cur.toInt =⋆
        Cell w.mem (xval s a) g.cur ⋆ Cell w.mem (xval s e) g.cur ⋆ g.F := by sep_ac hv
    simp only [he, ho, low_setWidth]
    by_cases hce : g.exp = g.cur
    · exact .inr ⟨hce, rfl, hm'⟩
    · exact .inl (by simp only [CasResult, hce, ite_false, true_and]; exact hm')
  · simp [xval]
  · simpa [xval, hobsres] using ho
  · exact Clobbers.Agree.setXReg (Clobbers.Agree.dmem hag _) hres _

/-- **The weak `casLoop`**: `CasResultWeak`, the flag in `res`, the observed value in `obs`. -/
theorem casWeakLoop_spec (w : Width) (sOrd : Order) (a e des exp obs st res : XReg)
    (retry fail done : Kraken.Label) (c : Clobbers) (hexp : exp ∈ c.xregs)
    (hobs : obs ∈ c.xregs) (hst : st ∈ c.xregs) (hres : res ∈ c.xregs) (hnz : c.nzcv = true)
    (hex : c.excl = true) (hn : [a, e, des, exp, obs, st, res].Nodup) (g : CasG w.mem)
    [WellFormedLayout (casLoop w true sOrd a e des exp obs st res retry fail done)] :
    Kraken.FragmentSpec machine.step (casLoop w true sOrd a e des exp obs st res retry fail done)
      (fun s => g.Holds (xval s a) (xval s e) s)
      (fun s s' => CasWeakPost w g a e des obs res s s' ∧ c.Agree s s') := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨hae, had, haexp, haobs, hast, hares⟩, ⟨hed, heexp, heobs, hest, heres⟩,
    ⟨hdexp, hdobs, hdst, hdres⟩, ⟨hexpobs, hexpst, hexpres⟩, ⟨hobsst, hobsres⟩, hstres⟩ := hn
  apply Block.spec_of_run
  rintro s ⟨⟨htag, hal, hkn⟩, _, hm⟩
  have hmE : s.dmem =⋆ Cell w.mem (xval s e) g.exp ⋆ (Cell w.mem (xval s a) g.cur ⋆ g.F) := by
    sep_ac hm
  have hmA : s.dmem =⋆ Cell w.mem (xval s a) g.cur ⋆ (Cell w.mem (xval s e) g.exp ⋆ g.F) := by
    sep_ac hm
  refine Step.ldrW (k := 0) rfl hmE ?_
  refine AArch64Asm.Step.label (k := 1) rfl ?_
  refine Step.ldxW (k := 2) rfl (by simpa [xval, haexp] using htag)
    (by simpa [xval, haexp] using hal) (by simpa [xval, haexp] using hmA) ?_
  refine Step.cmpW (k := 3) rfl ?_
  refine Step.bcond (k := 4) (j := 9) rfl rfl (fun hz => ?_) (fun hz => ?_)
  · -- mismatch
    refine casWeak_failTail c hres hobsres g s _ (by simp [xval, heexp, heobs])
      (by simp [xval]) hmE ?_
    exact Clobbers.Agree.status (agree_ldx (Clobbers.Agree.setXReg (Clobbers.Agree.refl _ s)
      hexp _) hex hobs _ _) hnz _
  · have hce : g.cur = g.exp := by
      simp only [CondCode.interp, Bool.not_eq_false'] at hz
      rw [cmpFlags_z_eq (u := g.cur) (v := g.exp) ?_ ?_] at hz
      · simpa using hz
      · simp [xval]
      · simp [xval, hexpobs]
    have hag := fun f => Clobbers.Agree.status (agree_ldx (Clobbers.Agree.setXReg
      (Clobbers.Agree.refl _ s) hexp (g.exp.setWidth 64)) hex hobs
      (.exclusiveAccess ⟨xval { s with regs := s.regs.setXReg exp (g.exp.setWidth 64) } a,
        w.mem.bytes, false, true⟩) (g.cur.setWidth 64)) hnz f
    refine Step.stxW (k := 5) rfl (by simpa [xval, haexp, haobs] using htag)
      (by simpa [xval, haexp, haobs] using hal) (by simpa [xval, haexp, haobs] using hmA)
      (by simpa [Known, xval, haexp, haobs] using hkn) (by simp [Reserved, xval, haexp, haobs])
      (Ne.symm hdst) (Ne.symm hast) ?_ ?_
    · refine Step.cbnzW (k := 6) (j := 9) rfl rfl (fun h => absurd h (by simp [xval, reg]))
        (fun _ => ?_)
      refine Step.movImm (k := 7) rfl ?_
      refine Step.bAlways (k := 8) (j := 12) rfl rfl ?_
      refine AArch64Asm.Step.label (k := 12) rfl (.done _ ⟨rfl, ⟨true, .inl ?_, ?_, ?_⟩, ?_⟩)
      · simp only [CasResult, hce, ite_true, true_and]
        have hv := cell_store hmA (low w (xval s des))
        simp only [xval, getXReg_setXReg_ne _ _ haexp,
          getXReg_setXReg_ne _ _ haobs, getXReg_setXReg_ne _ _ hdexp,
          getXReg_setXReg_ne _ _ hdobs] at hv ⊢
        sep_ac hv
      · simp [xval]
      · simp [xval, reg, hobsst, hobsres]
      · exact Clobbers.Agree.setXReg (agree_passSt (hag _) hex hst _ _ _) hres _
    · refine Step.cbnzW (k := 6) (j := 9) rfl rfl (fun _ => ?_)
        (fun h => absurd h (by simp [xval, reg]))
      exact casWeak_failTail c hres hobsres g s _ (by simp [xval, reg, heexp, heobs, hest])
        (by simp [xval, reg, hobsst]) hmE (agree_failSt (hag _) hex hst)

end CasWeak

/-! ## The compare-exchange contracts -/

section

variable [PACFunction]

/-- **The strong `atomic_compare_exchange` on `lse`** (`casLse`): `CasResult`, the flag in `res`,
the observed value in `obs`. On the baseline the strong request is step 20.17 (the retrying
blocks). -/
def casV (p : Path) (hp : p.lse = true) (w : Width) (sOrd fOrd : Order)
    (a e des exp obs st res : XReg) (retry fail done : Kraken.Label)
    (h : (InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
      done).Valid p) : Verified (CasG w.mem) where
  prog := (InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
    done).prog p
  clobbers := (InlineSpec.compareExchange w false sOrd fOrd a e des exp obs st res retry fail
    done).clobbers p
  pre _ g s := g.Holds (xval s a) (xval s e) s
  post _ g s s' := CasPost w g a e des obs res s s'
  closed := InlineSpec.closed p _
  spec _ g := FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hp])
    (casLse_spec w sOrd a e des exp obs res done _
      (by simp [InlineSpec.clobbers, InlineSpec.outputs, hp])
      (by simp [InlineSpec.clobbers, InlineSpec.outputs, hp])
      (by simp [InlineSpec.clobbers, InlineSpec.outputs, hp])
      (by simp [InlineSpec.clobbers, InlineSpec.setsFlags])
      (by simpa [InlineSpec.atomicRegs, InlineSpec.roles, InlineSpec.inputs,
        InlineSpec.outputs, hp] using h.2.1) g)

/-- **The weak `atomic_compare_exchange`**, on every path: `CasResultWeak`, the flag in `res`,
the observed value in `obs`. The baseline's `casLoop` exits through `fail` when its
store-exclusive fails; on `lse`, `casLse` never fails spuriously (`CasPost.weak`). -/
def casWeakV (p : Path) (w : Width) (sOrd fOrd : Order) (a e des exp obs st res : XReg)
    (retry fail done : Kraken.Label)
    (h : (InlineSpec.compareExchange w true sOrd fOrd a e des exp obs st res retry fail
      done).Valid p) : Verified (CasG w.mem) where
  prog := (InlineSpec.compareExchange w true sOrd fOrd a e des exp obs st res retry fail
    done).prog p
  clobbers := (InlineSpec.compareExchange w true sOrd fOrd a e des exp obs st res retry fail
    done).clobbers p
  pre _ g s := g.Holds (xval s a) (xval s e) s
  post _ g s s' := CasWeakPost w g a e des obs res s s'
  closed := InlineSpec.closed p _
  spec _ g := by
    have hn := h.2.1
    cases hl : p.lse
    · simp only [InlineSpec.atomicRegs, InlineSpec.roles, InlineSpec.inputs, InlineSpec.outputs,
        hl] at hn
      exact FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hl])
        (casWeakLoop_spec w sOrd a e des exp obs st res retry fail done _
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.setsFlags])
          (by simp [InlineSpec.clobbers, InlineSpec.exclusive, hl]) (by simpa using hn) g)
    · simp only [InlineSpec.atomicRegs, InlineSpec.roles, InlineSpec.inputs, InlineSpec.outputs,
        hl] at hn
      exact FragmentSpec.weaken machine (FragmentSpec.of_eq machine (by simp [InlineSpec.prog, hl])
        (casLse_spec w sOrd a e des exp obs res done _
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.outputs, hl])
          (by simp [InlineSpec.clobbers, InlineSpec.setsFlags]) (by simpa using hn) g))
        (fun _ h => h) (fun _ _ _ ⟨hq, ha⟩ => ⟨hq.weak, ha⟩)

/-! ## The blocks `inlineBlock` returns

Each contract's fragment is the block's: `inlineBlock p s = .ok b` gives `s.Valid p`, and the
contract's code and clobbers are `s.prog p` and `s.clobbers p`, which are `b`'s. -/

theorem loadV_eq_ok {p : Path} {b : InlineBlock} {w : Width} {o : Order} {a dst : XReg}
    (hb : inlineBlock p (.load w o a dst) = .ok b) :
    ∃ h, (loadV p w o a dst h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem storeV_eq_ok {p : Path} {b : InlineBlock} {w : Width} {o : Order} {a src : XReg}
    (hb : inlineBlock p (.store w o a src) = .ok b) :
    ∃ h, (storeV p w o a src h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem fenceV_eq_ok {p : Path} {b : InlineBlock} {o : Order}
    (hb : inlineBlock p (.fence o) = .ok b) :
    ∃ h, (fenceV p o h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem exchangeV_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {w : Width}
    {o : Order} {a src res st : XReg} {retry : Kraken.Label}
    (hb : inlineBlock p (.exchange w o a src res st retry) = .ok b) :
    ∃ h, (exchangeV p hp w o a src res st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem fetchOpV_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {w : Width}
    {op : RmwOp} (hop : op ≠ .nand) {o : Order} {a src res tmp st : XReg}
    {retry : Kraken.Label} (hb : inlineBlock p (.fetchOp w op o a src res tmp st retry) = .ok b) :
    ∃ h, (fetchOpV p hp w op hop o a src res tmp st retry h).toFragment = b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem casV_eq_ok {p : Path} {b : InlineBlock} (hp : p.lse = true) {w : Width}
    {sOrd fOrd : Order} {a e des exp obs st res : XReg} {retry fail done : Kraken.Label}
    (hb : inlineBlock p
      (.compareExchange w false sOrd fOrd a e des exp obs st res retry fail done) = .ok b) :
    ∃ h, (casV p hp w sOrd fOrd a e des exp obs st res retry fail done h).toFragment =
      b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

theorem casWeakV_eq_ok {p : Path} {b : InlineBlock} {w : Width} {sOrd fOrd : Order}
    {a e des exp obs st res : XReg} {retry fail done : Kraken.Label}
    (hb : inlineBlock p
      (.compareExchange w true sOrd fOrd a e des exp obs st res retry fail done) = .ok b) :
    ∃ h, (casWeakV p w sOrd fOrd a e des exp obs st res retry fail done h).toFragment =
      b.toFragment := by
  obtain ⟨rfl, hs⟩ := inlineBlock_eq_ok_iff.mp hb
  exact ⟨hs ▸ b.valid, by simp only [InlineBlock.toFragment, InlineBlock.prog,
    InlineBlock.clobbers, hs]; rfl⟩

end

end AArch64Asm.Atomic
