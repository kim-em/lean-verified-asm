/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Loop

/-!
# Atomics on AArch64: the 16-byte instructions, step by step

The layer between 20.15's pair builders (`Atomic/Code.lean`: `ldxp`, `stxp`, `caspIns`, `ldpP`,
`stpP`, `movP`, `cmpP`, `op16`) and 20.14's per-opcode lemmas (`AArch64Asm.Step`), for the
16-byte blocks' contracts (`Atomic/Wide.lean`), as `Atomic/CodeStep.lean` is for the narrow
ones:

* the vocabulary: `pval s q`, a register pair's 128-bit value (the high half first, as
  `pair`), and `PairOut`, what a pair write leaves of the other registers;
* the 128-bit arithmetic of `op16` from its two 64-bit halves: the carry of `adds` into `adc`
  (`pair_add`, from `adds_c`), the borrow of `subs` into `sbc` (`pair_sub`, from `subs_c`), and
  the bitwise operations halfwise (`pair_and`, `pair_or`, `pair_xor`, `pair_not`);
* one equation per pair builder (`Interp.ldxp_eq`, ..., `Interp.cmpP_eq`), in the shape
  `Step.next` and `SegStep.dnext` take, memory through `Cell .W128`: `ldp` and `stp` see its two
  8-byte halves (`cell128_split`), and `stpP_eq` is the native two-store equation, with the
  reassembled cell (`stp_cell`) separate. The store-exclusive has two, the raw directive
  (`stxp_raw`, which a budgeted proof needs to charge the labelled failure) and the demonic one
  (`stxp_eq`, both outcomes);
* `op16` as a sequence, of a plain run (`Step.op16`) and of a budgeted segment (`SegStep.op16`,
  with its intermediate states' obligation `PairMid`).

The destination halves of every pair write must differ (`lo ≠ hi`), or the second write would
overwrite the first; `InlineSpec.Valid` gives it at the block boundary.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## Vocabulary -/

/-- A register pair's 128-bit value: the high half `q.hi` above the low half `q.lo`. -/
abbrev pval (s : MachineData) (q : Pair) : BitVec 128 := pair (xval s q.hi) (xval s q.lo)

/-- `pval` of a register file. -/
abbrev pvalR (rg : Reg64s) (q : Pair) : BitVec 128 :=
  pair (rg.getXReg q.hi).toBitVec (rg.getXReg q.lo).toBitVec

theorem pair_eq_iff {v : BitVec 128} {h l : BitVec 64} : v = pair h l ↔ hi v = h ∧ lo v = l := by
  constructor
  · rintro rfl; exact ⟨hi_pair _ _, lo_pair _ _⟩
  · rintro ⟨rfl, rfl⟩; exact (pair_hi_lo v).symm

theorem toNat_pair (x y : BitVec 64) : (pair x y).toNat = x.toNat * 2 ^ 64 + y.toNat := by
  simp only [pair, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt y), Nat.shiftLeft_eq]

/-- Writing both halves of a pair: its value is the written one. -/
@[simp] theorem pvalR_set_pair (rg : Reg64s) (q : Pair) (h : q.lo ≠ q.hi) (v : BitVec 128) :
    pvalR ((rg.setXReg q.lo (lo v)).setXReg q.hi (hi v)) q = v := by
  simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ h, pair_hi_lo]

/-- `pval` of a pair neither of whose halves is written. -/
theorem pvalR_setXReg_ne (rg : Reg64s) {q : Pair} {r : XReg} (v : BitVec 64) (hl : q.lo ≠ r)
    (hh : q.hi ≠ r) : pvalR (rg.setXReg r v) q = pvalR rg q := by
  simp only [pvalR, xval_setXReg_ne _ _ hl, xval_setXReg_ne _ _ hh]

/-- **What a write of the pair `q` leaves**: the other registers and `sp`. -/
def PairOut (q : Pair) (rg rg₀ : Reg64s) : Prop :=
  (∀ r, r ≠ q.lo → r ≠ q.hi → rg.getXReg r = rg₀.getXReg r) ∧ rg.SP = rg₀.SP

theorem PairOut.refl (q : Pair) (rg : Reg64s) : PairOut q rg rg := ⟨fun _ _ _ => rfl, rfl⟩

theorem PairOut.setLo {q : Pair} {rg rg₀ : Reg64s} (h : PairOut q rg rg₀) (v : BitVec 64) :
    PairOut q (rg.setXReg q.lo v) rg₀ :=
  ⟨fun r h1 h2 => by rw [getXReg_setXReg_ne _ _ h1]; exact h.1 r h1 h2, by
    rw [SP_setXReg]; exact h.2⟩

theorem PairOut.setHi {q : Pair} {rg rg₀ : Reg64s} (h : PairOut q rg rg₀) (v : BitVec 64) :
    PairOut q (rg.setXReg q.hi v) rg₀ :=
  ⟨fun r h1 h2 => by rw [getXReg_setXReg_ne _ _ h2]; exact h.1 r h1 h2, by
    rw [SP_setXReg]; exact h.2⟩

/-- A pair write, under a clobber set naming both halves, keeps `Agree`. -/
theorem _root_.AArch64Asm.Clobbers.Agree.pairOut {c : Clobbers} {s₀ s : MachineData} {q : Pair}
    {rg : Reg64s} (h : c.Agree s₀ s) (hl : q.lo ∈ c.xregs) (hh : q.hi ∈ c.xregs)
    (ho : PairOut q rg s.regs) :
    c.Agree s₀ { s with regs := rg } := by
  obtain ⟨g, sp, f, e, u, a, t⟩ := h
  refine ⟨fun r hr => ?_, fun h => ?_, f, e, u, a, t⟩
  · have h1 : r ≠ q.lo := fun h => hr (h ▸ hl)
    have h2 : r ≠ q.hi := fun h => hr (h ▸ hh)
    show rg.getXReg r = _
    rw [ho.1 r h1 h2]; exact g r hr
  · show rg.SP = _
    rw [ho.2]; exact sp h

/-! ## 128-bit arithmetic from halves -/

/-- **`adds`/`adc`**: the low halves' sum, and the high halves' with the carry out of it. -/
theorem pair_add (ah al bh bl : BitVec 64) :
    pair (ah + bh + BitVec.ofNat 64 (decide (2 ^ 64 ≤ al.toNat + bl.toNat)).toNat) (al + bl) =
      pair ah al + pair bh bl := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_pair, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := ah.isLt; have := al.isLt; have := bh.isLt; have := bl.isLt
  by_cases h : 2 ^ 64 ≤ al.toNat + bl.toNat <;> simp [h] <;> omega

/-- **`subs`/`sbc`**: the low halves' difference, and the high halves' less the borrow out of it
(`sbc` subtracts C clear, and C after `subs` is "no borrow", `subs_c`). -/
theorem pair_sub (ah al bh bl : BitVec 64) :
    pair (ah - bh - BitVec.ofNat 64 (!decide (bl.toNat ≤ al.toNat)).toNat) (al - bl) =
      pair ah al - pair bh bl := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_pair, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := ah.isLt; have := al.isLt; have := bh.isLt; have := bl.isLt
  by_cases h : bl.toNat ≤ al.toNat <;> simp [h] <;> omega

theorem pair_and (ah al bh bl : BitVec 64) :
    pair (ah &&& bh) (al &&& bl) = pair ah al &&& pair bh bl := by
  apply BitVec.eq_of_getElem_eq; intro i h
  rw [BitVec.getElem_and]; simp only [pair]
  rw [BitVec.getElem_append, BitVec.getElem_append, BitVec.getElem_append]; split <;> simp

theorem pair_or (ah al bh bl : BitVec 64) :
    pair (ah ||| bh) (al ||| bl) = pair ah al ||| pair bh bl := by
  apply BitVec.eq_of_getElem_eq; intro i h
  rw [BitVec.getElem_or]; simp only [pair]
  rw [BitVec.getElem_append, BitVec.getElem_append, BitVec.getElem_append]; split <;> simp

theorem pair_xor (ah al bh bl : BitVec 64) :
    pair (ah ^^^ bh) (al ^^^ bl) = pair ah al ^^^ pair bh bl := by
  apply BitVec.eq_of_getElem_eq; intro i h
  rw [BitVec.getElem_xor]; simp only [pair]
  rw [BitVec.getElem_append, BitVec.getElem_append, BitVec.getElem_append]; split <;> simp

theorem pair_not (h l : BitVec 64) : pair (~~~h) (~~~l) = ~~~(pair h l) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_not]; simp only [pair]
  rw [BitVec.getElem_append, BitVec.getElem_append]; split <;> simp_all

/-! ## The pair builders' equations -/

/-- The flags `cmpP x y` leaves: those of `x.hi - y.hi` if the low halves are equal, else
`nzcv = 0`. -/
def cmpPFlags (s : MachineData) (x y : Pair) : StatusFlags :=
  if xval s x.lo = xval s y.lo then
    StatusFlags.subs (xval s x.hi - xval s y.hi) (xval s x.hi) (xval s y.hi)
  else StatusFlags.ofNat 0

/-- **`cmpP`'s zero flag**: the pairs are equal. -/
theorem cmpPFlags_z (s : MachineData) (x y : Pair) :
    (cmpPFlags s x y).z = decide (pval s x = pval s y) := by
  unfold cmpPFlags
  by_cases hl : xval s x.lo = xval s y.lo
  · simp only [hl, ite_true, subs_z, pval]
    by_cases hh : xval s x.hi = xval s y.hi
    · simp [hh]
    · simp only [hh, decide_false]
      symm; rw [decide_eq_false_iff_not]; intro e
      exact hh (by have := congrArg hi e; simpa only [hi_pair] using this)
  · simp only [hl, ite_false, pval]
    symm; rw [show (StatusFlags.ofNat 0).z = false from rfl, decide_eq_false_iff_not]; intro e
    exact hl (by have := congrArg lo e; simpa only [lo_pair] using this)

/-- The flags `op16` leaves: `adds`'s for add, `subs`'s for sub, none changed otherwise. -/
def op16Flags (op : RmwOp) (s : MachineData) (res src : Pair) : StatusFlags :=
  match op with
  | .add => StatusFlags.adds (xval s res.lo + xval s src.lo) (xval s res.lo) (xval s src.lo)
  | .sub => StatusFlags.subs (xval s res.lo - xval s src.lo) (xval s res.lo) (xval s src.lo)
  | _ => s.status

section
variable {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64} {s : MachineData}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
  {P : MachineState → Prop} {v : BitVec 128} {F : DataMem → Prop}

namespace Interp

open AArch64Asm.Interp

variable [PACFunction]

/-- `ld{a}xp lo, hi, [a]`: both halves of the object, and the pair reservation. -/
theorem ldxp_eq {acq : Bool} {x y a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) (hxy : x ≠ y) :
    (@Directive.interp L _ R (ldxp acq (reg .W64 x) y a) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨xval s a, 16, true, true⟩
        regs := (s.regs.setXReg x (lo v)).setXReg y (hi v) }).All P := by
  cases acq
  · simp only [ldxp, Bool.false_eq_true, ↓reduceIte]
    rw [Emit.ins, Interp.ldxp (w := .W64) _ _ (eval_baseOf s a)
      baseOf_sp htag (same_reg hxy) hal hm (cell_len .W128 v)]
    simp [reg]
  · simp only [ldxp, ↓reduceIte]
    rw [Emit.ins, Interp.ldaxp (w := .W64) _ _ (eval_baseOf s a)
      baseOf_sp htag (same_reg hxy) hal hm (cell_len .W128 v)]
    simp [reg]

/-- `ld{a}xp xzr, t, [a]` (the 16-byte store's): the high half only. -/
theorem ldxpZ_eq {acq : Bool} {t a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (ldxp acq (zr .W64) t a) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨xval s a, 16, true, true⟩
        regs := s.regs.setXReg t (hi v) }).All P := by
  cases acq
  · simp only [ldxp, Bool.false_eq_true, ↓reduceIte]
    rw [Emit.ins, Interp.ldxp (w := .W64) _ _ (eval_baseOf s a)
      baseOf_sp htag rfl hal hm (cell_len .W128 v)]
    simp [reg, zr]
  · simp only [ldxp, ↓reduceIte]
    rw [Emit.ins, Interp.ldaxp (w := .W64) _ _ (eval_baseOf s a)
      baseOf_sp htag rfl hal hm (cell_len .W128 v)]
    simp [reg, zr]

theorem stxp_raw_overlaps (rel : Bool) (st a : XReg) (x : Pair) :
    @Directive.interp L _ R (stxp rel st x a) s q next jmp =
      .require_exec_access q (fun _ => (baseOf a).interpStoreExclusiveOverlaps s (reg .W32 st)
        ((reg .W32 st).same (reg .W64 x.lo) || (reg .W32 st).same (reg .W64 x.hi)) 16 true
        (s.regs.getRegOrZr (reg .W64 x.hi) ++ s.regs.getRegOrZr (reg .W64 x.lo)) next) := by
  cases rel <;> rfl

/-- **The raw pair store-exclusive**: the execute check, then Kraken's
`interpStoreExclusiveOverlaps` of the pair's value, when the status register is neither half.
A budgeted proof needs this form, to see the labelled failure (`SegStep.storeExclusive`). -/
theorem stxp_raw {rel : Bool} {st a : XReg} {x : Pair} (hl : st ≠ x.lo) (hh : st ≠ x.hi) :
    @Directive.interp L _ R (stxp rel st x a) s q next jmp =
      .require_exec_access q (fun _ => (baseOf a).interpStoreExclusiveOverlaps s (reg .W32 st)
        false 16 true (pval s x) next) := by
  rw [stxp_raw_overlaps, same_reg hl, same_reg hh]
  simp [reg, pval]

/-- **The pair store-exclusive, demonically**: with the reservation, both the passing state
(the store of the pair's value, status 0) and the failing one (status 1) must continue. -/
theorem stxp_eq {rel : Bool} {st a : XReg} {x : Pair} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) 16) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (hkn : Known s (xval s a) 16) (hres : Reserved (baseOf a) 16 true s) (hl : st ≠ x.lo)
    (hh : st ≠ x.hi) (hsa : st ≠ a) :
    (@Directive.interp L _ R (stxp rel st x a) s q next jmp).All P =
      ((next (passSt s (reg .W32 st) (xval s a) 16 (pval s x))).All P ∧
        (next (failSt s (reg .W32 st))).All P) := by
  rw [stxp_raw hl hh]
  exact interpStoreExclusiveOverlaps_reserved (eval_baseOf s a) baseOf_sp htag hal hm
    (cell_len .W128 v) hkn hres rfl (isBase_reg hsa) next

/-- `casp{sfx} c, n, [a]`: on a match the store of `n`'s value; either way `c` gets the object's
value (the failed write-back's choice stores the value already there, so it is collapsed). -/
theorem caspIns_eq {o : AtomicOrder} {c n : Pair} {a : XReg} (hal : Aligned (xval s a) 16)
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (caspIns o c n a) s q next jmp).All P =
      if v = pval s c then
        (next { s with
          dmem := Mem.storeInt s.dmem (xval s a) 16 (pval s n).toInt
          regs := (s.regs.setXReg c.lo (lo v)).setXReg c.hi (hi v) }).All P
      else (next { s with regs := (s.regs.setXReg c.lo (lo v)).setXReg c.hi (hi v) }).All P := by
  rw [caspIns, Emit.ins, Interp.casp (w := .W64) _ _ _ _ _ (eval_baseOf s a) baseOf_sp hal hm
    (cell_len .W128 v)]
  simp only [reg, getRegOrZr_low_reg, setRegOrZr_low_reg, ofBytes_toBytes_128, RegWidth.pair,
    MemWidth.bits, MemWidth.bytes, RegWidth.bits, BitVec.setWidth_eq]
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [pair_eq_iff, and_comm]

/-- `ldp q.lo, q.hi, [a]`: the object's two halves, low first. -/
theorem ldpP_eq {x : Pair} {a : XReg} (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (ldpP x a) s q next jmp).All P =
      (next { s with regs := (s.regs.setXReg x.lo (lo v)).setXReg x.hi (hi v) }).All P := by
  have hm' : s.dmem =⋆ Cell .W64 (immAddr s.regs (.reg a) 0 none) (lo v) ⋆
      Cell .W64 (immAddr s.regs (.reg a) 0 none + BitVec.ofNat 64 8) (hi v) ⋆ F := by
    rw [immAddr_at0, ← cell128_split]; exact hm
  have hsp : XRegOrSp.reg a = .SP → SpAligned s := fun h => nomatch h
  rw [ldpP, Emit.ins, at0, Interp.ldp (w := .W64) _ _ none hsp hm' (cell_len .W64 _)
    (cell_len .W64 _)]
  simp only [reg, immWb, setRegOrZr_low_reg, ofBytes_toBytes_64, RegWidth.bits, BitVec.setWidth_eq]

/-- **`stp q.lo, q.hi, [a]`, natively**: two 8-byte stores, the low half at `A`. `stp_cell`
reassembles the 16-byte cell. -/
theorem stpP_eq {x : Pair} {a : XReg} (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (stpP x a) s q next jmp).All P =
      (next { s with
        dmem := Mem.storeInt (Mem.storeInt s.dmem (xval s a) 8 (xval s x.lo).toInt)
          (xval s a + BitVec.ofNat 64 8) 8 (xval s x.hi).toInt }).All P := by
  have hm' : s.dmem =⋆ Cell .W64 (immAddr s.regs (.reg a) 0 none) (lo v) ⋆
      Cell .W64 (immAddr s.regs (.reg a) 0 none + BitVec.ofNat 64 8) (hi v) ⋆ F := by
    rw [immAddr_at0, ← cell128_split]; exact hm
  have hsp : XRegOrSp.reg a = .SP → SpAligned s := fun h => nomatch h
  rw [stpP, Emit.ins, at0, Interp.stp (w := .W64) _ _ none hsp hm' (cell_len .W64 _)
    (cell_len .W64 _)]
  simp [reg, immWb]

end Interp

/-- **`stp`'s two stores make the 16-byte cell** of the pair `pair y x`, the low half `x` at
`A`. -/
theorem stp_cell {m : DataMem} {A : BitVec 64} {v : BitVec 128} {F : DataMem → Prop}
    (hm : m =⋆ Cell .W128 A v ⋆ F) (x y : BitVec 64) :
    Mem.storeInt (Mem.storeInt m A 8 x.toInt) (A + BitVec.ofNat 64 8) 8 y.toInt =⋆
      Cell .W128 A (pair y x) ⋆ F := by
  rw [cell128_split, sep_assoc] at hm
  have h1 := cell_store hm x
  rw [sep_comm_l] at h1
  have h2 := cell_store h1 y
  rw [sep_comm_l, ← sep_assoc] at h2
  rw [cell128_split, lo_pair, hi_pair]
  exact h2

namespace Interp

open AArch64Asm.Interp

variable [PACFunction]

/-- `cmpP`'s first instruction, `cmp x.lo, y.lo`. -/
abbrev cmpLo (x y : Pair) : Directive := Emit.ins (.SUBS_s (zr .W64) (reg .W64 x.lo) (sh y.lo))

/-- `cmpP`'s second instruction, `ccmp x.hi, y.hi, #0, eq`. -/
abbrev ccmpHi (x y : Pair) : Directive :=
  Emit.ins (.CCMP_reg (reg .W64 x.hi) (reg .W64 y.hi) 0 .EQ)

omit [PACFunction] in
theorem cmpP_cons (x y : Pair) : cmpP x y = [cmpLo x y, ccmpHi x y] := rfl

theorem cmpLo_eq {x y : Pair} :
    (@Directive.interp L _ R (cmpLo x y) s q next jmp).All P =
      (next { s with
        status := StatusFlags.subs (xval s x.lo - xval s y.lo) (xval s x.lo) (xval s y.lo) }).All
        P := by
  rw [cmpLo, Emit.ins, zr, Interp.cmp_reg]
  simp [reg, sh, ShiftRegExpr.interp]

theorem ccmpHi_eq {x y : Pair} :
    (@Directive.interp L _ R (ccmpHi x y) s q next jmp).All P =
      (next { s with status := if s.status.z then
        StatusFlags.subs (xval s x.hi - xval s y.hi) (xval s x.hi) (xval s y.hi)
        else StatusFlags.ofNat 0 }).All P := by
  rw [ccmpHi, Emit.ins, Interp.ccmp_reg]
  simp [reg, CondCode.interp]

omit [PACFunction] in
/-- The two instructions of `cmpP` leave `cmpPFlags`. -/
theorem cmpP_status (s : MachineData) (x y : Pair) :
    (if (StatusFlags.subs (xval s x.lo - xval s y.lo) (xval s x.lo) (xval s y.lo)).z then
        StatusFlags.subs (xval s x.hi - xval s y.hi) (xval s x.hi) (xval s y.hi)
      else StatusFlags.ofNat 0) = cmpPFlags s x y := by
  rw [subs_z, cmpPFlags]
  by_cases h : xval s x.lo = xval s y.lo <;> simp [h]

/-- `csel d, a, b, eq`. -/
abbrev cselEq (d a b : XReg) : Directive :=
  Emit.ins (.CSEL (reg .W64 d) (reg .W64 a) (reg .W64 b) .EQ)

theorem cselEq_eq {d a b : XReg} :
    (@Directive.interp L _ R (cselEq d a b) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (if s.status.z then xval s a else xval s b) }).All
        P := by
  rw [cselEq, Emit.ins, Interp.csel]
  by_cases h : s.status.z <;> simp [reg, CondCode.interp, h]

/-- `mov` at 64 bits. -/
theorem movR64_eq {d x : XReg} :
    (@Directive.interp L _ R (movR .W64 d x) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (xval s x) }).All P := by
  rw [movR_eq]; simp

/-! ### `op16`'s instructions -/

/-- The bitwise operations of `op16` on one half. -/
abbrev bitIns (op : RmwOp) (d x y : XReg) : Directive :=
  match op with
  | .or => Emit.ins (.ORR_s (reg .W64 d) (reg .W64 x) (sh y))
  | .xor => Emit.ins (.EOR_s (reg .W64 d) (reg .W64 x) (sh y))
  | _ => Emit.ins (.AND_s (reg .W64 d) (reg .W64 x) (sh y))

/-- The operation `bitIns` computes. -/
def bitOp (op : RmwOp) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .or => x ||| y
  | .xor => x ^^^ y
  | _ => x &&& y

theorem bitIns_eq {op : RmwOp} {d x y : XReg} :
    (@Directive.interp L _ R (bitIns op d x y) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (bitOp op (xval s x) (xval s y)) }).All P := by
  cases op <;> simp [bitIns, bitOp, Emit.ins, Interp.and_reg, Interp.orr_reg, Interp.eor_reg, reg,
    sh, ShiftRegExpr.interp]

theorem adds64_eq {d x y : XReg} :
    (@Directive.interp L _ R (Emit.ins (.ADDS_s (reg .W64 d) (reg .W64 x) (sh y))) s q next jmp).All
      P = (next { s with
        regs := s.regs.setXReg d (xval s x + xval s y)
        status := StatusFlags.adds (xval s x + xval s y) (xval s x) (xval s y) }).All P := by
  rw [Emit.ins, Interp.adds_reg]; simp [reg, sh, ShiftRegExpr.interp]

theorem subs64_eq {d x y : XReg} :
    (@Directive.interp L _ R (Emit.ins (.SUBS_s (reg .W64 d) (reg .W64 x) (sh y))) s q next jmp).All
      P = (next { s with
        regs := s.regs.setXReg d (xval s x - xval s y)
        status := StatusFlags.subs (xval s x - xval s y) (xval s x) (xval s y) }).All P := by
  rw [Emit.ins, Interp.subs_reg]; simp [reg, sh, ShiftRegExpr.interp]

theorem adc64_eq {d x y : XReg} :
    (@Directive.interp L _ R (Emit.ins (.ADC (reg .W64 d) (reg .W64 x) (reg .W64 y))) s q next
      jmp).All P = (next { s with
        regs := s.regs.setXReg d (xval s x + xval s y + BitVec.ofNat 64 s.status.c.toNat) }).All
        P := by
  rw [Emit.ins, Interp.adc]; simp [reg]

theorem sbc64_eq {d x y : XReg} :
    (@Directive.interp L _ R (Emit.ins (.SBC (reg .W64 d) (reg .W64 x) (reg .W64 y))) s q next
      jmp).All P = (next { s with
        regs := s.regs.setXReg d (xval s x - xval s y - BitVec.ofNat 64 (!s.status.c).toNat) }).All
        P := by
  rw [Emit.ins, Interp.sbc]; simp [reg]

theorem mvn64_eq {d x : XReg} :
    (@Directive.interp L _ R (mvnR .W64 d x) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (~~~(xval s x)) }).All P := by
  rw [mvnR_eq]; simp

end Interp

/-- `op16` as instructions: two `bitIns` for and, or and xor; nand adds two `mvn`s. -/
theorem op16_bit {op : RmwOp} (h : op = .and ∨ op = .or ∨ op = .xor) (t r x : Pair) :
    op16 op t r x = [Interp.bitIns op t.lo r.lo x.lo, Interp.bitIns op t.hi r.hi x.hi] := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem op16_nand (t r x : Pair) :
    op16 .nand t r x = [Interp.bitIns .and t.lo r.lo x.lo, Interp.bitIns .and t.hi r.hi x.hi,
      mvnR .W64 t.lo t.lo, mvnR .W64 t.hi t.hi] := rfl

/-- The values `op16` leaves in `tmp`, from the halves of `res` and `src`, are `op` on the 128-bit
values. -/
theorem bitOp_pair {op : RmwOp} (h : op = .and ∨ op = .or ∨ op = .xor) (ah al bh bl : BitVec 64) :
    pair (Interp.bitOp op ah bh) (Interp.bitOp op al bl) = op.apply (pair ah al) (pair bh bl) := by
  rcases h with rfl | rfl | rfl
  · exact pair_and ..
  · exact pair_or ..
  · exact pair_xor ..

/-- The registers `op16` needs distinct: the destination halves, and the low destination half
from the high source halves (it is written before they are read). -/
structure Op16Regs (tmp res src : Pair) : Prop where
  lo_hi : tmp.lo ≠ tmp.hi
  lo_res : tmp.lo ≠ res.hi
  lo_src : tmp.lo ≠ src.hi

/-- The value `op16` leaves in `tmp`, written halfwise. -/
theorem op16_val (op : RmwOp) (rh rl sh sl : BitVec 64) :
    (match op with
      | .add =>
        pair (rh + sh + BitVec.ofNat 64 (StatusFlags.adds (rl + sl) rl sl).c.toNat) (rl + sl)
      | .sub => pair (rh - sh - BitVec.ofNat 64 (!(StatusFlags.subs (rl - sl) rl sl).c).toNat)
          (rl - sl)
      | .nand => pair (~~~(rh &&& sh)) (~~~(rl &&& sl))
      | op => pair (Interp.bitOp op rh sh) (Interp.bitOp op rl sl)) =
      op.apply (pair rh rl) (pair sh sl) := by
  cases op
  · rw [adds_c]; exact pair_add ..
  · rw [subs_c]; exact pair_sub ..
  · exact bitOp_pair (.inl rfl) ..
  · exact bitOp_pair (.inr (.inl rfl)) ..
  · exact bitOp_pair (.inr (.inr rfl)) ..
  · simp only [RmwOp.apply, ← pair_and, pair_not]

namespace Step

open AArch64Asm.Step (Run)

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat} {post : MachineState → Prop} {s : MachineData}

/-- **`op16` as a sequence of a plain run** at `k`: `tmp` gets `op` of `res` and `src`, no other
register changes, and the flags are `op16Flags`. -/
theorem op16 {op : RmwOp} {tmp res src : Pair} (hr : Op16Regs tmp res src)
    (hk : ∀ i (h : i < (Atomic.op16 op tmp res src).length),
      p[k + i]? = some (Atomic.op16 op tmp res src)[i])
    (h : ∀ rg : Reg64s, PairOut tmp rg s.regs →
      pvalR rg tmp = op.apply (pval s res) (pval s src) →
      Run R p post ⟨{ s with regs := rg, status := op16Flags op s res src },
        p.toExecutable.addrOf (k + (Atomic.op16 op tmp res src).length)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hv := op16_val op (xval s res.hi) (xval s res.lo) (xval s src.hi) (xval s src.lo)
  have hk0 := hk 0 (by cases op <;> simp [Atomic.op16])
  have hk1 := hk 1 (by cases op <;> simp [Atomic.op16])
  cases op
  case add =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.adds64_eq) ?_
    refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.adc64_eq) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case sub =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.subs64_eq) ?_
    refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.sbc64_eq) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case nand =>
    have hk2 := hk 2 (by simp [Atomic.op16])
    have hk3 := hk 3 (by simp [Atomic.op16])
    simp only [op16_nand, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero,
      List.length_cons, List.length_nil] at hk0 hk1 hk2 hk3 h
    refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.bitIns_eq) ?_
    refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.bitIns_eq) ?_
    refine AArch64Asm.Step.next hk2 (fun _ _ _ => Interp.mvn64_eq) ?_
    refine AArch64Asm.Step.next hk3 (fun _ _ _ => Interp.mvn64_eq) ?_
    refine h _ (((((PairOut.refl _ _).setLo _).setHi _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_hi.symm, xval_setXReg_ne _ _ hr.lo_res.symm,
      xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case and =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.bitIns_eq (op := .and)) ?_
    refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.bitIns_eq (op := .and)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case or =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.bitIns_eq (op := .or)) ?_
    refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.bitIns_eq (op := .or)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case xor =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.bitIns_eq (op := .xor)) ?_
    refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.bitIns_eq (op := .xor)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv

/-! ### The pair builders in a plain run -/

theorem ldp16 {x : Pair} {a : XReg} {v : BitVec 128} {F : DataMem → Prop}
    (hk : p[k]? = some (ldpP x a)) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with regs := (s.regs.setXReg x.lo (lo v)).setXReg x.hi (hi v) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.ldpP_eq hm) h

theorem stp16 {x : Pair} {a : XReg} {v : BitVec 128} {F : DataMem → Prop}
    (hk : p[k]? = some (stpP x a)) (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with
      dmem := Mem.storeInt (Mem.storeInt s.dmem (xval s a) 8 (xval s x.lo).toInt)
        (xval s a + BitVec.ofNat 64 8) 8 (xval s x.hi).toInt },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.stpP_eq hm) h

/-- `casp`, both outcomes. -/
theorem casp16 {o : AtomicOrder} {c n : Pair} {a : XReg} {v : BitVec 128} {F : DataMem → Prop}
    (hk : p[k]? = some (caspIns o c n a)) (hal : Aligned (xval s a) 16)
    (hm : s.dmem =⋆ Cell .W128 (xval s a) v ⋆ F)
    (heq : v = pval s c → Run R p post ⟨{ s with
      dmem := Mem.storeInt s.dmem (xval s a) 16 (pval s n).toInt
      regs := (s.regs.setXReg c.lo (lo v)).setXReg c.hi (hi v) }, p.toExecutable.addrOf (k + 1)⟩)
    (hne : v ≠ pval s c → Run R p post ⟨{ s with
      regs := (s.regs.setXReg c.lo (lo v)).setXReg c.hi (hi v) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at hk (by
    rw [Interp.caspIns_eq hal hm]
    split
    · exact heq ‹_›
    · exact hne ‹_›)

/-- `movP d x`: both halves, when `d.lo` is not `x.hi` (it is written first). -/
theorem mov16 {d x : Pair} (hk0 : p[k]? = some (Atomic.movR .W64 d.lo x.lo))
    (hk1 : p[k + 1]? = some (Atomic.movR .W64 d.hi x.hi)) (hdx : d.lo ≠ x.hi)
    (h : Run R p post ⟨{ s with
      regs := (s.regs.setXReg d.lo (xval s x.lo)).setXReg d.hi (xval s x.hi) },
      p.toExecutable.addrOf (k + 2)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.movR64_eq) ?_
  refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.movR64_eq) ?_
  simpa only [xval, xval_setXReg_ne _ _ hdx.symm] using h

/-- `cmpP x y`: the flags `cmpPFlags`. -/
theorem cmp16 {x y : Pair} (hk0 : p[k]? = some (Interp.cmpLo x y))
    (hk1 : p[k + 1]? = some (Interp.ccmpHi x y))
    (h : Run R p post ⟨{ s with status := cmpPFlags s x y }, p.toExecutable.addrOf (k + 2)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine AArch64Asm.Step.next hk0 (fun _ _ _ => Interp.cmpLo_eq) ?_
  refine AArch64Asm.Step.next hk1 (fun _ _ _ => Interp.ccmpHi_eq) ?_
  rw [← Interp.cmpP_status] at h
  exact h

end Step

namespace SegStep

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program}
  [l : WellFormedLayout p] {k : Nat} {I : MachineState → Prop} {Φ : MachineState × Nat → Prop}
  {s : MachineData} {n : Nat}

/-- **`op16` under a budget**, with the program's end as the stop: as `Step.op16`, with the
invariant at each intermediate state (`hmid`: the registers other than `tmp` as at `s`, the
flags already `op16Flags`). -/
theorem op16 {op : RmwOp} {tmp res src : Pair} (hr : Op16Regs tmp res src) (hΦ : DownClosed Φ)
    (hk : ∀ i (h : i < (Atomic.op16 op tmp res src).length),
      p[k + i]? = some (Atomic.op16 op tmp res src)[i])
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (hmid : ∀ i, 0 < i → i < (Atomic.op16 op tmp res src).length → ∀ rg : Reg64s,
      PairOut tmp rg s.regs →
      I ⟨{ s with regs := rg, status := op16Flags op s res src }, p.toExecutable.addrOf (k + i)⟩)
    (h : ∀ rg : Reg64s, PairOut tmp rg s.regs →
      pvalR rg tmp = op.apply (pval s res) (pval s src) →
      Seg R p (atEnd (M := machine) p l) I Φ
        (⟨{ s with regs := rg, status := op16Flags op s res src },
          p.toExecutable.addrOf (k + (Atomic.op16 op tmp res src).length)⟩, n)) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  have hv := op16_val op (xval s res.hi) (xval s res.lo) (xval s src.hi) (xval s src.lo)
  have hk0 := hk 0 (by cases op <;> simp [Atomic.op16])
  have hk1 := hk 1 (by cases op <;> simp [Atomic.op16])
  have hm1 := hmid 1 (by omega) (by cases op <;> simp [Atomic.op16])
  cases op
  case add =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.adds64_eq) hI ?_
    refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.adc64_eq)
      (hm1 _ ((PairOut.refl _ _).setLo _)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case sub =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.subs64_eq) hI ?_
    refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.sbc64_eq)
      (hm1 _ ((PairOut.refl _ _).setLo _)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case nand =>
    have hk2 := hk 2 (by simp [Atomic.op16])
    have hk3 := hk 3 (by simp [Atomic.op16])
    have hm2 := hmid 2 (by omega) (by simp [Atomic.op16])
    have hm3 := hmid 3 (by omega) (by simp [Atomic.op16])
    simp only [op16_nand, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero,
      List.length_cons, List.length_nil] at hk0 hk1 hk2 hk3 h
    refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq) hI ?_
    refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq)
      (hm1 _ ((PairOut.refl _ _).setLo _)) ?_
    refine segNext hk2 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.mvn64_eq)
      (hm2 _ (((PairOut.refl _ _).setLo _).setHi _)) ?_
    refine segNext hk3 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.mvn64_eq)
      (hm3 _ ((((PairOut.refl _ _).setLo _).setHi _).setLo _)) ?_
    refine h _ (((((PairOut.refl _ _).setLo _).setHi _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_hi.symm, xval_setXReg_ne _ _ hr.lo_res.symm,
      xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case and =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq (op := .and)) hI ?_
    refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq (op := .and))
      (hm1 _ ((PairOut.refl _ _).setLo _)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case or =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq (op := .or)) hI ?_
    refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq (op := .or))
      (hm1 _ ((PairOut.refl _ _).setLo _)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv
  case xor =>
    simp only [Atomic.op16, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      at hk0 hk1 h
    refine segNext hk0 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq (op := .xor)) hI ?_
    refine segNext hk1 ⟨_, rfl⟩ hΦ (fun _ _ _ => Interp.bitIns_eq (op := .xor))
      (hm1 _ ((PairOut.refl _ _).setLo _)) ?_
    refine h _ (((PairOut.refl _ _).setLo _).setHi _) ?_
    simp only [pvalR, xval_setXReg_self, xval_setXReg_ne _ _ hr.lo_hi, xval,
      xval_setXReg_ne _ _ hr.lo_res.symm, xval_setXReg_ne _ _ hr.lo_src.symm]
    exact hv

omit [PACFunction] in
theorem _root_.AArch64Asm.Atomic.stxp_instr (rel : Bool) (st : XReg) (x : Pair) (a : XReg) :
    ∃ i, Atomic.stxp rel st x a = .instr i := by
  cases rel <;> exact ⟨_, rfl⟩

omit [PACFunction] in
theorem _root_.AArch64Asm.Atomic.ldxp_instr (acq : Bool) (lo : RegOrZr .W64) (hi a : XReg) :
    ∃ i, Atomic.ldxp acq lo hi a = .instr i := by
  cases acq <;> exact ⟨_, rfl⟩

/-- **The pair store-exclusive under a budget**, reserved, with the program's end as the stop:
the pass (the store of the pair's value) at the same budget, the failure one charge lower
(20.14's `storeExclusive`, over the raw equation `Interp.stxp_raw`). -/
theorem stxp16 {rel : Bool} {st a : XReg} {x : Pair} {A : BitVec 64} {v : BitVec 128}
    {F : DataMem → Prop} (hk : p[k]? = some (Atomic.stxp rel st x a)) (hl : st ≠ x.lo)
    (hh : st ≠ x.hi) (hsa : st ≠ a) (hA : xval s a = A) (htag : tagged A = false)
    (hal : Aligned A 16) (hm : s.dmem =⋆ Cell .W128 A v ⋆ F) (hkn : Known s A 16)
    (hres : Reserved (baseOf a) 16 true s) (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p (atEnd (M := machine) p l) I Φ
      (⟨passSt s (reg .W32 st) A 16 (pval s x), p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 → Seg R p (atEnd (M := machine) p l) I Φ
      (⟨failSt s (reg .W32 st), p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p (atEnd (M := machine) p l) I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  subst hA
  obtain ⟨i, hi⟩ := Atomic.stxp_instr rel st x a
  have hk' := hk
  rw [hi] at hk'
  exact SegStep.storeExclusive hk' (fun next jmp => by rw [← hi]; exact Interp.stxp_raw hl hh)
    (eval_baseOf s a) baseOf_sp htag hal hm (cell_len .W128 v) hkn hres rfl (isBase_reg hsa)
    hI (not_atEnd hk (Atomic.stxp_instr ..) s) hpass hfail

end SegStep

end

end AArch64Asm.Atomic
