/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Code
public import AArch64Asm.Atomic.Cell
public import AArch64Asm.Atomic.Retry

/-!
# Atomics on AArch64: the inline blocks' instructions, step by step

The layer between 20.15's width-indexed builders (`Atomic/Code.lean`) and 20.14's per-opcode
step lemmas (`AArch64Asm.Step`, `Atomic/Retry.lean`), shared by the straight-line contracts
(`Atomic/Spec.lean`), the retry loops (`Atomic/Loop.lean`) and the 16-byte blocks:

* the vocabulary: `Width.mem`, `xval s r` (a register's 64-bit value) and `low w x` (its low
  `w` bits);
* one equation per builder (`Interp.ldrW_eq`, ..., `Interp.bAlways_eq`), in the shape
  `Step.next` and `SegStep.next` take, proved once by a split on the width and the order bit:
  registers through `setXReg r (x.setWidth 64)`, memory through `Cell w.mem`. The
  store-exclusive has two, the raw one (`stxW_raw`, which a budgeted proof needs to charge the
  labelled failure) and the demonic one (`stxW_eq`, both outcomes); `opIns` is a sequence
  (`opIns_eq`, `low_opVal`);
* the facts about symbolic registers (`same_reg`, `isBase_reg`) and arbitrary layouts
  (`label!_eq_addrOf`, `label_target`, `addrOf_ne_end`), and label closure
  (`InlineSpec.closed`);
* each equation as a step of a plain run (`Step.ldrW`, ...) and, for the store-exclusive and
  `opIns`, of a budgeted segment (`SegStep.stxW`, `SegStep.opIns`; the others through
  `SegStep.dnext`, `djump` and `dcond`);
* the contracts' ghosts and predicates (`CellG`, `CasG`, `ObjOk`, `SlotUntagged`, `CasResult`,
  `CasResultWeak`, and the narrow postconditions), indexed by Kraken's `MemWidth`.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## Vocabulary -/

/-- The memory width of a narrow size. -/
def Width.mem : Width → MemWidth
  | .b1 => .W8 | .b2 => .W16 | .b4 => .W32 | .b8 => .W64

theorem Width.mem_bytes (w : Width) : w.mem.bytes = w.bytes := by cases w <;> rfl

theorem Width.mem_bits_le_reg (w : Width) : w.mem.bits ≤ w.reg.bits := by cases w <;> decide

theorem Width.mem_bits_le (w : Width) : w.mem.bits ≤ 64 := by cases w <;> decide

/-- A register's 64-bit value. -/
abbrev xval (s : MachineData) (r : XReg) : BitVec 64 := (s.regs.getXReg r).toBitVec

/-- The low `w` bits of a 64-bit value. -/
abbrev low (w : Width) (x : BitVec 64) : BitVec w.mem.bits := x.setWidth w.mem.bits

@[simp] theorem eval_baseOf (s : MachineData) (a : XReg) : (baseOf a).eval s = xval s a := by
  simp [BaseAddrExpr.eval, baseOf]

theorem baseOf_sp {a : XReg} {P : Prop} : (baseOf a).base = .low .SP .W64 → P := by
  intro h; cases h

@[simp] theorem tagChecked_baseOf (a : XReg) : (baseOf a).tagChecked = true := rfl

/-! ## Registers at symbolic names -/

/-- Kraken's derived `==` on registers is equality. -/
theorem xreg_beq_eq_false {a b : XReg} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

/-- Distinct registers are not the same, whatever their widths. -/
theorem same_reg {w w' : RegWidth} {a b : XReg} (h : a ≠ b) :
    (reg w a).same (reg w' b) = false :=
  xreg_beq_eq_false h

/-- A register other than `a` is not `a`'s base. -/
theorem isBase_reg {w : RegWidth} {r a : XReg} (h : r ≠ a) :
    (reg w r).isBase (baseOf a).base = false :=
  xreg_beq_eq_false h

@[simp] theorem xval_setXReg_self (rs : Reg64s) (r : XReg) (v : BitVec 64) :
    ((rs.setXReg r v).getXReg r).toBitVec = v := by
  simp [getXReg_setXReg_self]

@[simp] theorem xval_setXReg_ne (rs : Reg64s) {r r' : XReg} (v : BitVec 64) (h : r' ≠ r) :
    ((rs.setXReg r v).getXReg r').toBitVec = (rs.getXReg r').toBitVec := by
  rw [getXReg_setXReg_ne _ _ h]

/-- A value zero-extended to 64 bits has itself as its low `w` bits. -/
theorem low_setWidth (w : Width) (v : BitVec w.mem.bits) : low w (v.setWidth 64) = v :=
  setWidth_setWidth_low v w.mem_bits_le

/-- `(sh r).interp` is the register's low bits. -/
theorem sh_interp {w : RegWidth} (r : XReg) (regs : Reg64s) (q : Std.Rco Int64) :
    (sh (w := w) r).interp regs q = (regs.getXReg r).toBitVec.setWidth w.bits := by
  simp [sh, reg, ShiftRegExpr.interp]

/-! ## `opIns`'s arithmetic -/

/-- The operation `opIns`'s first instruction computes: nand's is `and` (its `mvn` follows). -/
def aluOp : RmwOp → RmwOp
  | .nand => .and
  | op => op

/-- `opIns`'s first instruction. -/
def aluIns (w : Width) (op : RmwOp) (tmp res src : XReg) : Directive :=
  match op with
  | .add => Emit.ins (.ADD_s (reg w.reg tmp) (reg w.reg res) (sh src))
  | .sub => Emit.ins (.SUB_s (reg w.reg tmp) (reg w.reg res) (sh src))
  | .and | .nand => Emit.ins (.AND_s (reg w.reg tmp) (reg w.reg res) (sh src))
  | .or => Emit.ins (.ORR_s (reg w.reg tmp) (reg w.reg res) (sh src))
  | .xor => Emit.ins (.EOR_s (reg w.reg tmp) (reg w.reg res) (sh src))

/-- **`opIns` as a sequence**: its first instruction, then nand's `mvn`. -/
theorem opIns_eq (w : Width) (op : RmwOp) (tmp res src : XReg) :
    opIns w op tmp res src =
      aluIns w op tmp res src :: (if op = .nand then [mvnR w.reg tmp tmp] else []) := by
  cases op <;> rfl

/-- The value `opIns` leaves in `tmp`, at the register width and zero-extended. -/
def opVal (w : Width) (op : RmwOp) (a b : BitVec 64) : BitVec 64 :=
  (op.apply (a.setWidth w.reg.bits) (b.setWidth w.reg.bits)).setWidth 64

/-- **The low `w` bits of `opVal`** are the operation on the operands' low bits (`setWidth`'s
homomorphisms). -/
theorem low_opVal (w : Width) (op : RmwOp) (a b : BitVec 64) :
    low w (opVal w op a b) = op.apply (low w a) (low w b) := by
  have hle := Width.mem_bits_le_reg w
  have h64 : w.reg.bits ≤ 64 := by cases w <;> decide
  simp only [low, opVal, BitVec.setWidth_setWidth_of_le _ (Nat.le_trans hle h64)]
  cases op <;> simp only [RmwOp.apply, BitVec.setWidth_add _ _ hle, BitVec.sub_eq_add_neg,
    BitVec.setWidth_neg_of_le hle, BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor,
    BitVec.setWidth_not hle, BitVec.setWidth_setWidth_of_le _ hle]

/-- nand's `mvn tmp, tmp` after the `and` gives nand's value. -/
theorem opVal_nand (w : Width) (a b : BitVec 64) :
    ((~~~(opVal w .and a b).setWidth w.reg.bits).setWidth 64) = opVal w .nand a b := by
  simp [opVal, RmwOp.apply, setWidth_setWidth_low _ (show w.reg.bits ≤ 64 by cases w <;> decide)]

/-! ## Flags and stored values -/

/-- The flags `cmpW w x y` sets: those of `x - y` at the register width, `y` zero-extended
from `w` below 4 bytes. -/
def cmpFlags : Width → MachineData → XReg → XReg → StatusFlags
  | .b1, s, x, y =>
    let a := (xval s x).setWidth 32
    let b := ((xval s y).setWidth 8).setWidth 32
    StatusFlags.subs (a - b) a b
  | .b2, s, x, y =>
    let a := (xval s x).setWidth 32
    let b := ((xval s y).setWidth 16).setWidth 32
    StatusFlags.subs (a - b) a b
  | .b4, s, x, y =>
    let a := (xval s x).setWidth 32
    let b := (xval s y).setWidth 32
    StatusFlags.subs (a - b) a b
  | .b8, s, x, y => StatusFlags.subs (xval s x - xval s y) (xval s x) (xval s y)

/-- Zero extension is injective. -/
theorem setWidth_inj_of_le {n m : Nat} {a b : BitVec n} (h : n ≤ m) :
    a.setWidth m = b.setWidth m ↔ a = b := by
  constructor
  · intro e
    have := congrArg (BitVec.setWidth n) e
    simpa [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq] using this
  · rintro rfl; rfl

/-- **The zero flag of `cmpW`**: the low `w` bits agree, when `x` is a zero-extended `w`-bit
value (below 4 bytes the compare reads `x` at 32 bits). -/
theorem cmpFlags_z {w : Width} {s : MachineData} {x y : XReg}
    (hx : xval s x = (low w (xval s x)).setWidth 64) :
    (cmpFlags w s x y).z = decide (low w (xval s x) = low w (xval s y)) := by
  cases w
  · have h32 : (xval s x).setWidth 32 = ((xval s x).setWidth 8).setWidth 32 := by
      rw [congrArg (BitVec.setWidth 32) hx]
      exact BitVec.setWidth_setWidth (by omega)
    simp only [cmpFlags, subs_z, h32, low, Width.mem, MemWidth.bits]
    simp only [setWidth_inj_of_le (show 8 ≤ 32 by omega)]
    rfl
  · have h32 : (xval s x).setWidth 32 = ((xval s x).setWidth 16).setWidth 32 := by
      rw [congrArg (BitVec.setWidth 32) hx]
      exact BitVec.setWidth_setWidth (by omega)
    simp only [cmpFlags, subs_z, h32, low, Width.mem, MemWidth.bits]
    simp only [setWidth_inj_of_le (show 16 ≤ 32 by omega)]
    rfl
  · simp only [cmpFlags, subs_z, low, Width.mem, MemWidth.bits]
    rfl
  · simp only [cmpFlags, subs_z, low, Width.mem, MemWidth.bits, BitVec.setWidth_eq]

/-- `cmpFlags_z` for two zero-extended `w`-bit values. -/
theorem cmpFlags_z_eq {w : Width} {s : MachineData} {x y : XReg} {u v : BitVec w.mem.bits}
    (hx : xval s x = u.setWidth 64) (hy : xval s y = v.setWidth 64) :
    (cmpFlags w s x y).z = decide (u = v) := by
  rw [cmpFlags_z (by rw [hx, low_setWidth])]
  simp only [hx, hy, low_setWidth]

/-- The value a store-exclusive of width `w` stores, as Kraken computes it from the register. -/
def stxVal : (w : Width) → MachineData → XReg → BitVec w.mem.bits
  | .b1, s, x => (s.regs.getRegOrZr (reg .W32 x)).take MemWidth.W8.bits
  | .b2, s, x => (s.regs.getRegOrZr (reg .W32 x)).take MemWidth.W16.bits
  | .b4, s, x => s.regs.getRegOrZr (reg .W32 x)
  | .b8, s, x => s.regs.getRegOrZr (reg .W64 x)

theorem stxVal_eq (w : Width) (s : MachineData) (x : XReg) : stxVal w s x = low w (xval s x) := by
  cases w <;> simp [stxVal, low, Width.mem, MemWidth.bits, reg, BitVec.take,
    extractLsb'_zero_eq_setWidth, BitVec.setWidth_setWidth_of_le]

/-! ## The instructions at a narrow width

One equation per 20.15 builder, in the shape `Step.next`, `Step.jump` and `SegStep.next` take:
registers through `setXReg r (x.setWidth 64)`, memory through `Cell w.mem`, values read as
`xval` and their low bits as `low`. Each is a split on the width (and the order bit) over 20.14's
per-opcode lemmas. -/

namespace Interp

open AArch64Asm.Interp

variable [PACFunction] {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64}
  {s : MachineData} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
  {P : MachineState → Prop} {w : Width} {v : BitVec w.mem.bits} {F : DataMem → Prop}

omit [PACFunction] in
theorem immAddr_at0 (regs : Reg64s) (a : XReg) :
    immAddr regs (.reg a) (0 : Int64) none = (regs.getXReg a).toBitVec := by
  simp [immAddr]

/-- After `cases w`, make the value `v` of type `BitVec n` for the literal `n`, and reduce the
width functions everywhere. -/
macro "fix_width " v:ident n:num : tactic =>
  `(tactic| (obtain ⟨$v, h⟩ : ∃ v' : BitVec $n, v' = $v := ⟨$v, rfl⟩
             subst h
             dsimp only [low, Width.mem, Width.reg, Width.bytes, MemWidth.bits,
               MemWidth.bytes] at *))

/-- Close a width case: unfold the builders' registers and normalise `take` and nested
zero-extensions. -/
macro "width_simp" : tactic => `(tactic| simp [reg, BitVec.take, extractLsb'_zero_eq_setWidth,
  BitVec.setWidth_setWidth_of_le])

theorem ldrW_eq {d a : XReg} (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (ldrW w d a) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (v.setWidth 64) }).All P := by
  have hm' : s.dmem =⋆ Cell w.mem (immAddr s.regs (.reg a) 0 none) v ⋆ F := by
    rw [immAddr_at0]; exact hm
  have hsp : XRegOrSp.reg a = .SP → SpAligned s := fun h => nomatch h
  cases w
  · fix_width v 8
    rw [ldrW, Emit.ins, at0, reg, Interp.ldrb _ none hsp hm' (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [ldrW, Emit.ins, at0, reg, Interp.ldrh _ none hsp hm' (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [ldrW, Emit.ins, at0, reg, Interp.ldr (w := .W32) _ none hsp hm' (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [ldrW, Emit.ins, at0, reg, Interp.ldr (w := .W64) _ none hsp hm' (cell_len .W64 v)]
    width_simp

theorem strW_eq {x a : XReg} (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (strW w x a) s q next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s x)).toInt }).All P := by
  have hm' : s.dmem =⋆ Cell w.mem (immAddr s.regs (.reg a) 0 none) v ⋆ F := by
    rw [immAddr_at0]; exact hm
  have hsp : XRegOrSp.reg a = .SP → SpAligned s := fun h => nomatch h
  cases w
  · fix_width v 8
    rw [strW, Emit.ins, at0, reg, Interp.strb _ none hsp hm' (cell_len .W8 v)]
    simp [BitVec.setWidth_setWidth_of_le]
  · fix_width v 16
    rw [strW, Emit.ins, at0, reg, Interp.strh _ none hsp hm' (cell_len .W16 v)]
    simp [BitVec.setWidth_setWidth_of_le]
  · fix_width v 32
    rw [strW, Emit.ins, at0, reg, Interp.str (w := .W32) _ none hsp hm' (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [strW, Emit.ins, at0, reg, Interp.str (w := .W64) _ none hsp hm' (cell_len .W64 v)]
    width_simp

theorem ldarW_eq {d a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (ldarW w d a) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (v.setWidth 64) }).All P := by
  cases w
  · fix_width v 8
    rw [ldarW, Emit.ins, reg, Interp.ldarb _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [ldarW, Emit.ins, reg, Interp.ldarh _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [ldarW, Emit.ins, reg,
      Interp.ldar (w := .W32) _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [ldarW, Emit.ins, reg,
      Interp.ldar (w := .W64) _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W64 v)]
    width_simp

theorem ldaprW_eq {d a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (ldaprW w d a) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (v.setWidth 64) }).All P := by
  cases w
  · fix_width v 8
    rw [ldaprW, Emit.ins, reg, Interp.ldaprb _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [ldaprW, Emit.ins, reg, Interp.ldaprh _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [ldaprW, Emit.ins, reg,
      Interp.ldapr (w := .W32) _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [ldaprW, Emit.ins, reg,
      Interp.ldapr (w := .W64) _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W64 v)]
    width_simp

theorem stlrW_eq {x a : XReg} (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (stlrW w x a) s q next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s x)).toInt }).All P := by
  cases w
  · fix_width v 8
    rw [stlrW, Emit.ins, reg, Interp.stlrb _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [stlrW, Emit.ins, reg, Interp.stlrh _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [stlrW, Emit.ins, reg,
      Interp.stlr (w := .W32) _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [stlrW, Emit.ins, reg,
      Interp.stlr (w := .W64) _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W64 v)]
    width_simp

theorem lseW_eq {op : AtomicOp} {o : AtomicOrder} {x d a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (lseW w op o x d a) s q next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (op.apply v (low w (xval s x))).toInt
        regs := s.regs.setXReg d (v.setWidth 64) }).All P := by
  cases w
  · fix_width v 8
    rw [lseW, Emit.ins, reg, Interp.atomicb _ _ _ _ (eval_baseOf s a) baseOf_sp hal hm
      (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [lseW, Emit.ins, reg, Interp.atomich _ _ _ _ (eval_baseOf s a) baseOf_sp hal hm
      (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [lseW, Emit.ins, reg, Interp.atomic (w := .W32) _ _ _ _ (eval_baseOf s a) baseOf_sp hal hm
      (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [lseW, Emit.ins, reg, Interp.atomic (w := .W64) _ _ _ _ (eval_baseOf s a) baseOf_sp hal hm
      (cell_len .W64 v)]
    width_simp

theorem casW_eq {o : AtomicOrder} {c n a : XReg}
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (casW w o c n a) s q next jmp).All P =
      if v = low w (xval s c) then
        (next { s with
          dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s n)).toInt
          regs := s.regs.setXReg c (v.setWidth 64) }).All P
      else (next { s with regs := s.regs.setXReg c (v.setWidth 64) }).All P := by
  cases w
  · fix_width v 8
    rw [casW, Emit.ins, reg, Interp.casb _ _ _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [casW, Emit.ins, reg, Interp.cash _ _ _ (eval_baseOf s a) baseOf_sp hal hm (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [casW, Emit.ins, reg, Interp.cas (w := .W32) _ _ _ (eval_baseOf s a) baseOf_sp hal hm
      (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [casW, Emit.ins, reg, Interp.cas (w := .W64) _ _ _ (eval_baseOf s a) baseOf_sp hal hm
      (cell_len .W64 v)]
    width_simp

theorem ldxW_eq {acq : Bool} {d a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) :
    (@Directive.interp L _ R (ldxW w acq d a) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨xval s a, w.mem.bytes, false, true⟩
        regs := s.regs.setXReg d (v.setWidth 64) }).All P := by
  cases w <;> cases acq
  · fix_width v 8
    rw [ldxW, Emit.ins, reg, Interp.ldxrb _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W8 v)]
    width_simp
  · fix_width v 8
    rw [ldxW, Emit.ins, reg, Interp.ldaxrb _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W8 v)]
    width_simp
  · fix_width v 16
    rw [ldxW, Emit.ins, reg, Interp.ldxrh _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W16 v)]
    width_simp
  · fix_width v 16
    rw [ldxW, Emit.ins, reg, Interp.ldaxrh _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W16 v)]
    width_simp
  · fix_width v 32
    rw [ldxW, Emit.ins, reg, Interp.ldxr (w := .W32) _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W32 v)]
    width_simp
  · fix_width v 32
    rw [ldxW, Emit.ins, reg, Interp.ldaxr (w := .W32) _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W32 v)]
    width_simp
  · fix_width v 64
    rw [ldxW, Emit.ins, reg, Interp.ldxr (w := .W64) _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W64 v)]
    width_simp
  · fix_width v 64
    rw [ldxW, Emit.ins, reg, Interp.ldaxr (w := .W64) _ (eval_baseOf s a) baseOf_sp htag hal hm
      (cell_len .W64 v)]
    width_simp

/-- **The raw store-exclusive**: `stxW` is the execute check, then Kraken's
`interpStoreExclusiveOverlaps` of the low `w` bits. A budgeted proof needs this form, to see
the labelled failure (`SegStep.storeExclusive`). -/
theorem stxW_raw_overlaps (w : Width) (rel : Bool) (st x a : XReg) (s : MachineData)
    (q : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L _ R (stxW w rel st x a) s q next jmp =
      .require_exec_access q (fun _ => (baseOf a).interpStoreExclusiveOverlaps s (reg .W32 st)
        ((reg .W32 st).same (reg w.reg x)) w.mem.bytes false (stxVal w s x) next) := by
  cases w <;> cases rel <;> rfl

/-- The raw store-exclusive with its status register not its data register: no overlap, the
low `w` bits stored. -/
theorem stxW_raw {rel : Bool} {st x a : XReg} (hsx : st ≠ x) :
    @Directive.interp L _ R (stxW w rel st x a) s q next jmp =
      .require_exec_access q (fun _ => (baseOf a).interpStoreExclusiveOverlaps s (reg .W32 st)
        false w.mem.bytes false (low w (xval s x)) next) := by
  rw [stxW_raw_overlaps, same_reg hsx, stxVal_eq]

/-- **The store-exclusive, demonically**: with the reservation, both the passing state (the
store of the low `w` bits, status 0) and the failing one (status 1) must continue. -/
theorem stxW_eq {rel : Bool} {st x a : XReg} (htag : tagged (xval s a) = false)
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (hkn : Known s (xval s a) w.mem.bytes) (hres : Reserved (baseOf a) w.mem.bytes false s)
    (hsx : st ≠ x) (hsa : st ≠ a) :
    (@Directive.interp L _ R (stxW w rel st x a) s q next jmp).All P =
      ((next (passSt s (reg .W32 st) (xval s a) w.mem.bytes (low w (xval s x)))).All P ∧
        (next (failSt s (reg .W32 st))).All P) := by
  rw [stxW_raw hsx]
  exact interpStoreExclusiveOverlaps_reserved (eval_baseOf s a) baseOf_sp htag hal hm
    (cell_len _ v) hkn hres rfl (isBase_reg hsa) next

/-! ### Compares, moves and arithmetic -/

omit [PACFunction] in
/-- `uxtb` (C7): the extended operand of `cmp w, w, uxtb` is the low byte, zero-extended. -/
theorem ofInt_apply_extend_uxtb (v : BitVec 64) :
    BitVec.ofInt 32 (v.apply_extend ⟨.UXTB, .E0⟩) = (v.setWidth 8).setWidth 32 := by
  simp only [BitVec.apply_extend, BitVec.unsigned, BitVec.take, extractLsb'_zero_eq_setWidth,
    MemWidth.bits]
  rw [show (((v.setWidth 8).toNat : Nat) : Int) = (((v.setWidth 8).toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat]

omit [PACFunction] in
/-- `uxth` (C7): the low halfword, zero-extended. -/
theorem ofInt_apply_extend_uxth (v : BitVec 64) :
    BitVec.ofInt 32 (v.apply_extend ⟨.UXTH, .E0⟩) = (v.setWidth 16).setWidth 32 := by
  simp only [BitVec.apply_extend, BitVec.unsigned, BitVec.take, extractLsb'_zero_eq_setWidth,
    MemWidth.bits]
  rw [show (((v.setWidth 16).toNat : Nat) : Int) = (((v.setWidth 16).toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem cmpW_eq {x y : XReg} :
    (@Directive.interp L _ R (cmpW w x y) s q next jmp).All P =
      (next { s with status := cmpFlags w s x y }).All P := by
  cases w
  · rw [cmpW, Emit.ins, zr, Interp.cmp_ext]
    simp [cmpFlags, reg, RegOrZr.base, ofInt_apply_extend_uxtb]
  · rw [cmpW, Emit.ins, zr, Interp.cmp_ext]
    simp [cmpFlags, reg, RegOrZr.base, ofInt_apply_extend_uxth]
  · rw [cmpW, Emit.ins, zr, Interp.cmp_reg]
    simp [cmpFlags, reg, sh, ShiftRegExpr.interp]
  · rw [cmpW, Emit.ins, zr, Interp.cmp_reg]
    simp [cmpFlags, reg, sh, ShiftRegExpr.interp]

theorem movR_eq {rw : RegWidth} {d x : XReg} :
    (@Directive.interp L _ R (movR rw d x) s q next jmp).All P =
      (next { s with
        regs := s.regs.setXReg d (((xval s x).setWidth rw.bits).setWidth 64) }).All P := by
  rw [movR, Emit.ins, Interp.orr_reg]
  simp [reg, zr, sh, ShiftRegExpr.interp]

theorem mvnR_eq {rw : RegWidth} {d x : XReg} :
    (@Directive.interp L _ R (mvnR rw d x) s q next jmp).All P =
      (next { s with
        regs := s.regs.setXReg d ((~~~(xval s x).setWidth rw.bits).setWidth 64) }).All P := by
  rw [mvnR, Emit.ins, Interp.orn_reg]
  simp [reg, zr, sh, ShiftRegExpr.interp]

theorem negR_eq {rw : RegWidth} {d x : XReg} :
    (@Directive.interp L _ R (negR rw d x) s q next jmp).All P =
      (next { s with
        regs := s.regs.setXReg d ((-(xval s x).setWidth rw.bits).setWidth 64) }).All P := by
  rw [negR, Emit.ins, Interp.sub_reg]
  simp [reg, zr, sh, ShiftRegExpr.interp]

/-- `mov wd, #k` keeps the low 16 bits of `k` (`movz`'s immediate field). -/
theorem movImm_eq {d : XReg} {k : Nat} :
    (@Directive.interp L _ R (movImm d k) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (BitVec.ofNat 64 (k % 65536)) }).All P := by
  have h1 : BitVec.ofInt 32 (Int64.ofNat k).toInt = BitVec.ofNat 32 k := by
    rw [show BitVec.ofInt 32 (Int64.ofNat k).toInt = (BitVec.ofNat 64 k).signExtend 32 from rfl,
      BitVec.signExtend_eq_setWidth_of_le _ (by omega), BitVec.setWidth_ofNat_of_le (by omega)]
  have h2 : (BitVec.ofNat 32 k &&& 0xFFFF#32) = BitVec.ofNat 32 (k % 65536) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (65535 : Nat) % 2 ^ 32 = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [movImm, Emit.ins, Interp.movz]
  simp only [reg, setRegOrZr_low_reg, RegWidth.bits, h1, h2, MovShift.toNat,
    BitVec.shiftLeft_zero]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, MemWidth.bits]
  omega

/-- `movImm` of a 16-bit immediate. -/
theorem movImm_eq_of_lt {d : XReg} {k : Nat} (hk : k < 2 ^ 16) :
    (@Directive.interp L _ R (movImm d k) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (BitVec.ofNat 64 k) }).All P := by
  rw [movImm_eq, Nat.mod_eq_of_lt hk]

theorem csetEq_eq {d : XReg} :
    (@Directive.interp L _ R (csetEq d) s q next jmp).All P =
      (next { s with regs := s.regs.setXReg d (BitVec.ofNat 64 s.status.z.toNat) }).All P := by
  rw [csetEq, Emit.ins, Interp.csinc]
  cases hz : s.status.z <;> simp [reg, zr, CondCode.interp, hz]

theorem aluIns_eq {op : RmwOp} {tmp res src : XReg} :
    (@Directive.interp L _ R (aluIns w op tmp res src) s q next jmp).All P =
      (next { s with
        regs := s.regs.setXReg tmp (opVal w (aluOp op) (xval s res) (xval s src)) }).All P := by
  cases op <;>
    simp [aluIns, Emit.ins, Interp.add_reg, Interp.sub_reg, Interp.and_reg, Interp.orr_reg,
      Interp.eor_reg, opVal, aluOp, RmwOp.apply, reg, sh, ShiftRegExpr.interp]

/-! ### Branches -/

theorem cbnzW_eq {st : XReg} {l : Kraken.Label} :
    (@Directive.interp L _ R (cbnzW st l) s q next jmp).All P =
      if (xval s st).setWidth 32 ≠ 0 then (jmp (@Kraken.Labels.label! L l) s).All P
      else (next s).All P := by
  rw [cbnzW, Emit.ins, Interp.cbnz]
  simp [reg]

theorem bcond_eq {c : CondCode} {l : Kraken.Label} :
    (@Directive.interp L _ R (bcond c l) s q next jmp).All P =
      if c.interp s.status then (jmp (@Kraken.Labels.label! L l) s).All P
      else (next s).All P := by
  rw [bcond, Emit.ins, Interp.b_cond]
  simp

theorem bAlways_eq {l : Kraken.Label} :
    (@Directive.interp L _ R (bAlways l) s q next jmp).All P =
      (jmp (@Kraken.Labels.label! L l) s).All P := by
  rw [bAlways, Emit.ins, Interp.b]
  simp

/-- `b.ne`, on the zero flag. -/
theorem bcondNE_eq {l : Kraken.Label} :
    (@Directive.interp L _ R (bcond .NE l) s q next jmp).All P =
      if s.status.z = false then (jmp (@Kraken.Labels.label! L l) s).All P
      else (next s).All P := by
  rw [bcond_eq]
  simp [CondCode.interp]

end Interp

/-! ## The builders are instructions

Each has positive size (`size_pos_of_instr`), so a budgeted step can be charged to it. -/

section Instr
variable {rw : RegWidth} {l : Kraken.Label}

theorem ldrW_instr (w : Width) (d a : XReg) : ∃ i, ldrW w d a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem strW_instr (w : Width) (x a : XReg) : ∃ i, strW w x a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem ldarW_instr (w : Width) (d a : XReg) : ∃ i, ldarW w d a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem ldaprW_instr (w : Width) (d a : XReg) : ∃ i, ldaprW w d a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem stlrW_instr (w : Width) (x a : XReg) : ∃ i, stlrW w x a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem ldxW_instr (w : Width) (acq : Bool) (d a : XReg) : ∃ i, ldxW w acq d a = .instr i := by
  cases w <;> cases acq <;> exact ⟨_, rfl⟩
theorem stxW_instr (w : Width) (rel : Bool) (st x a : XReg) :
    ∃ i, stxW w rel st x a = .instr i := by
  cases w <;> cases rel <;> exact ⟨_, rfl⟩
theorem lseW_instr (w : Width) (op : AtomicOp) (o : AtomicOrder) (x d a : XReg) :
    ∃ i, lseW w op o x d a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem casW_instr (w : Width) (o : AtomicOrder) (c n a : XReg) :
    ∃ i, casW w o c n a = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem cmpW_instr (w : Width) (x y : XReg) : ∃ i, cmpW w x y = .instr i := by
  cases w <;> exact ⟨_, rfl⟩
theorem aluIns_instr (w : Width) (op : RmwOp) (tmp res src : XReg) :
    ∃ i, aluIns w op tmp res src = .instr i := by
  cases op <;> exact ⟨_, rfl⟩
theorem movR_instr (d x : XReg) : ∃ i, movR rw d x = .instr i := ⟨_, rfl⟩
theorem mvnR_instr (d x : XReg) : ∃ i, mvnR rw d x = .instr i := ⟨_, rfl⟩
theorem negR_instr (d x : XReg) : ∃ i, negR rw d x = .instr i := ⟨_, rfl⟩
theorem movImm_instr (d : XReg) (k : Nat) : ∃ i, movImm d k = .instr i := ⟨_, rfl⟩
theorem csetEq_instr (d : XReg) : ∃ i, csetEq d = .instr i := ⟨_, rfl⟩
theorem cbnzW_instr (st : XReg) : ∃ i, cbnzW st l = .instr i := ⟨_, rfl⟩
theorem bcond_instr (c : CondCode) : ∃ i, bcond c l = .instr i := ⟨_, rfl⟩
theorem bAlways_instr : ∃ i, bAlways l = .instr i := ⟨_, rfl⟩

end Instr

/-- The labels before `retry`, `fail` and `done` in the compare-exchange loop (for a
`findIdx?` argument; `label!_eq_addrOf` needs none). -/
theorem casLoop_labels_take (w : Width) (weak : Bool) (sOrd : Order) (a e des exp obs st res : XReg)
    (retry fail done : Kraken.Label) :
    let p := casLoop w weak sOrd a e des exp obs st res retry fail done
    Kraken.Program.labels (p.take 1) = [] ∧ Kraken.Program.labels (p.take 9) = [retry] ∧
      Kraken.Program.labels (p.take 12) = [retry, fail] := by
  obtain ⟨i0, h0⟩ := ldrW_instr w exp e
  obtain ⟨i1, h1⟩ := ldxW_instr w (acq sOrd) obs a
  obtain ⟨i2, h2⟩ := cmpW_instr w obs exp
  obtain ⟨i3, h3⟩ := stxW_instr w (rel sOrd) st des a
  obtain ⟨i4, h4⟩ := strW_instr w obs e
  simp only [casLoop, h0, h1, h2, h3, h4]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Layout facts at an arbitrary layout -/

section Layout
variable {p : Kraken.AArch64.Program} [l : WellFormedLayout p]

/-- **A label's address** (G3, C5): the address of the directive that defines it, when the
layout's labels are distinct (`WellFormedLayout.unique_labels`). -/
theorem label!_eq_addrOf {j : Nat} {lb : Kraken.Label} (hj : p[j]? = some (.label lb)) :
    @Kraken.Labels.label! p.toExecutable.labels lb = p.toExecutable.addrOf j := by
  apply Kraken.Labels.label!_of_label?
  apply Kraken.label?_eq_some_addrOf
  have hjl : j < p.length := (List.getElem?_eq_some_iff.mp hj).1
  have hpj : p[j] = .label lb := (List.getElem?_eq_some_iff.mp hj).2
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hjl, by simp [hpj], fun i hij hi => ?_⟩
  have hpi : p[i] = .label lb := by simpa using hi
  have hnd := l.unique_labels
  rw [Kraken.Program.labels, ← List.take_append_drop j p, List.filterMap_append] at hnd
  refine (List.nodup_append.mp hnd).2.2 lb ?_ lb ?_ rfl
  · rw [List.mem_filterMap]
    exact ⟨p[i], List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [List.getElem_take]⟩,
      by simp [hpi]⟩
  · rw [List.mem_filterMap]
    exact ⟨p[j], List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩, by simp [hpj]⟩

/-- A later directive's address differs from a positive-size directive's (G2). -/
theorem addrOf_ne_of_lt {k j : Nat} {d : Directive} (hk : p[k]? = some d) (hpos : 0 < l.size k)
    (hkj : k < j) : p.toExecutable.addrOf j ≠ p.toExecutable.addrOf k := by
  intro h
  have hs : p.toExecutable.sizeBefore j = p.toExecutable.sizeBefore k :=
    Kraken.Program.sizeBefore_eq_of_addrOf_eq p h
  have hc : p.toExecutable.program[k]? = some { directive := d, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hk]
  have h1 := p.toExecutable.sizeBefore_succ hc
  have h2 := p.toExecutable.sizeBefore_mono (show k + 1 ≤ j by omega)
  simp only at h1
  omega

/-- **An instruction is not at the end** (G2): the `¬ stop` premise of a budgeted step whose
stop is the end. -/
theorem addrOf_ne_end {k : Nat} {d : Directive} (hk : p[k]? = some d) (hpos : 0 < l.size k) :
    p.toExecutable.addrOf k ≠ p.toExecutable.addrOf p.length :=
  (addrOf_ne_of_lt hk hpos (List.getElem?_eq_some_iff.mp hk).1).symm

/-- **A branch target at a label** (G3, C5), at any directive `k`. -/
theorem label_target {R : SymbolResolver} {j k : Nat} {lb : Kraken.Label}
    (hj : p[j]? = some (.label lb)) :
    @ConstExpr.evalBranchTarget p.toExecutable.labels R (.label lb) (Step.range p k) =
      p.toExecutable.addrOf j := by
  rw [evalBranchTarget_label, label!_eq_addrOf hj]

end Layout


/-! ## Plain runs (C4)

Each equation as a step of a `Step.Run` (Kraken's `step1`), in continuation form. -/

namespace Step

open AArch64Asm.Step (Run)

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat} {post : MachineState → Prop} {s : MachineData} {w : Width} {v : BitVec w.mem.bits}
  {F : DataMem → Prop}

theorem ldrW {d a : XReg} (hk : p[k]? = some (Atomic.ldrW w d a))
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with regs := s.regs.setXReg d (v.setWidth 64) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.ldrW_eq hm) h

theorem strW {x a : XReg} (hk : p[k]? = some (Atomic.strW w x a))
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with
      dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s x)).toInt },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.strW_eq hm) h

theorem ldarW {d a : XReg} (hk : p[k]? = some (Atomic.ldarW w d a))
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with regs := s.regs.setXReg d (v.setWidth 64) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.ldarW_eq hal hm) h

theorem ldaprW {d a : XReg} (hk : p[k]? = some (Atomic.ldaprW w d a))
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with regs := s.regs.setXReg d (v.setWidth 64) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.ldaprW_eq hal hm) h

theorem stlrW {x a : XReg} (hk : p[k]? = some (Atomic.stlrW w x a))
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with
      dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s x)).toInt },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.stlrW_eq hal hm) h

theorem lseW {op : AtomicOp} {o : AtomicOrder} {x d a : XReg}
    (hk : p[k]? = some (Atomic.lseW w op o x d a))
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with
      dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (op.apply v (low w (xval s x))).toInt
      regs := s.regs.setXReg d (v.setWidth 64) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.lseW_eq hal hm) h

/-- `cas`, both outcomes: the store when the object holds the compare value's low bits. -/
theorem casW {o : AtomicOrder} {c n a : XReg} (hk : p[k]? = some (Atomic.casW w o c n a))
    (hal : Aligned (xval s a) w.mem.bytes) (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (heq : v = low w (xval s c) → Run R p post ⟨{ s with
      dmem := Mem.storeInt s.dmem (xval s a) w.mem.bytes (low w (xval s n)).toInt
      regs := s.regs.setXReg c (v.setWidth 64) }, p.toExecutable.addrOf (k + 1)⟩)
    (hne : v ≠ low w (xval s c) → Run R p post ⟨{ s with
      regs := s.regs.setXReg c (v.setWidth 64) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at hk (by
    rw [Interp.casW_eq hal hm]
    split
    · exact heq ‹_›
    · exact hne ‹_›)

theorem ldxW {acq : Bool} {d a : XReg} (hk : p[k]? = some (Atomic.ldxW w acq d a))
    (htag : tagged (xval s a) = false) (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F)
    (h : Run R p post ⟨{ s with
      excl := .exclusiveAccess ⟨xval s a, w.mem.bytes, false, true⟩
      regs := s.regs.setXReg d (v.setWidth 64) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.ldxW_eq htag hal hm) h

/-- The store-exclusive, reserved: both outcomes continue. -/
theorem stxW {rel : Bool} {st x a : XReg} (hk : p[k]? = some (Atomic.stxW w rel st x a))
    (htag : tagged (xval s a) = false) (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) (hkn : Known s (xval s a) w.mem.bytes)
    (hres : Reserved (baseOf a) w.mem.bytes false s) (hsx : st ≠ x) (hsa : st ≠ a)
    (hpass : Run R p post ⟨passSt s (reg .W32 st) (xval s a) w.mem.bytes (low w (xval s x)),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s (reg .W32 st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at hk (by
    rw [Interp.stxW_eq htag hal hm hkn hres hsx hsa]
    exact ⟨hpass, hfail⟩)

theorem cmpW {x y : XReg} (hk : p[k]? = some (Atomic.cmpW w x y))
    (h : Run R p post ⟨{ s with status := cmpFlags w s x y }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.cmpW_eq) h

theorem movR {rw : RegWidth} {d x : XReg} (hk : p[k]? = some (Atomic.movR rw d x))
    (h : Run R p post ⟨{ s with
      regs := s.regs.setXReg d (((xval s x).setWidth rw.bits).setWidth 64) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.movR_eq) h

theorem mvnR {rw : RegWidth} {d x : XReg} (hk : p[k]? = some (Atomic.mvnR rw d x))
    (h : Run R p post ⟨{ s with
      regs := s.regs.setXReg d ((~~~(xval s x).setWidth rw.bits).setWidth 64) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.mvnR_eq) h

theorem negR {rw : RegWidth} {d x : XReg} (hk : p[k]? = some (Atomic.negR rw d x))
    (h : Run R p post ⟨{ s with
      regs := s.regs.setXReg d ((-(xval s x).setWidth rw.bits).setWidth 64) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.negR_eq) h

theorem movImm {d : XReg} {n : Nat} (hk : p[k]? = some (Atomic.movImm d n))
    (h : Run R p post ⟨{ s with regs := s.regs.setXReg d (BitVec.ofNat 64 (n % 65536)) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.movImm_eq) h

theorem csetEq {d : XReg} (hk : p[k]? = some (Atomic.csetEq d))
    (h : Run R p post ⟨{ s with regs := s.regs.setXReg d (BitVec.ofNat 64 s.status.z.toNat) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.next hk (fun _ _ _ => Interp.csetEq_eq) h

/-- **`opIns` as a sequence** at `k`: `tmp` gets `opVal` (nand through its `and` and `mvn`). -/
theorem opIns {op : RmwOp} {tmp res src : XReg}
    (hk : ∀ i (h : i < (Atomic.opIns w op tmp res src).length),
      p[k + i]? = some (Atomic.opIns w op tmp res src)[i])
    (h : Run R p post ⟨{ s with regs := s.regs.setXReg tmp (opVal w op (xval s res) (xval s src)) },
      p.toExecutable.addrOf (k + (Atomic.opIns w op tmp res src).length)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have h0 : p[k]? = some (aluIns w op tmp res src) := by
    simpa [opIns_eq] using hk 0 (by simp [opIns_eq])
  by_cases hn : op = .nand
  · subst hn
    have h1 : p[k + 1]? = some (Atomic.mvnR w.reg tmp tmp) := by
      simpa [opIns_eq] using hk 1 (by simp [opIns_eq])
    refine AArch64Asm.Step.next h0 (fun _ _ _ => Interp.aluIns_eq) ?_
    refine AArch64Asm.Step.next h1 (fun _ _ _ => Interp.mvnR_eq) ?_
    simpa [xval, opIns_eq, setXReg_overwrite, aluOp, opVal_nand] using h
  · refine AArch64Asm.Step.next h0 (fun _ _ _ => Interp.aluIns_eq) ?_
    have ha : aluOp op = op := by cases op <;> first | rfl | exact absurd rfl hn
    simpa [opIns_eq, hn, ha] using h

/-- `cbnz`: to `l`'s directive `j` when the low word is nonzero, else on. -/
theorem cbnzW {st : XReg} {l : Kraken.Label} {j : Nat} (hk : p[k]? = some (Atomic.cbnzW st l))
    (hj : p[j]? = some (.label l))
    (htaken : (xval s st).setWidth 32 ≠ 0 → Run R p post ⟨s, p.toExecutable.addrOf j⟩)
    (hnot : (xval s st).setWidth 32 = 0 → Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at hk (by
    rw [Interp.cbnzW_eq, label!_eq_addrOf hj]
    split <;> rename_i hc
    · exact htaken hc
    · exact hnot (by simpa using hc))

/-- `b.cond`: to `l`'s directive `j` when `c` holds, else on. -/
theorem bcond {c : CondCode} {l : Kraken.Label} {j : Nat} (hk : p[k]? = some (Atomic.bcond c l))
    (hj : p[j]? = some (.label l))
    (htaken : c.interp s.status = true → Run R p post ⟨s, p.toExecutable.addrOf j⟩)
    (hnot : c.interp s.status = false → Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at hk (by
    rw [Interp.bcond_eq, label!_eq_addrOf hj]
    split <;> rename_i hc
    · exact htaken hc
    · exact hnot (by simpa using hc))

/-- `b`: to `l`'s directive `j`. -/
theorem bAlways {l : Kraken.Label} {j : Nat} (hk : p[k]? = some (Atomic.bAlways l))
    (hj : p[j]? = some (.label l)) (h : Run R p post ⟨s, p.toExecutable.addrOf j⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at hk (by rw [Interp.bAlways_eq, label!_eq_addrOf hj]; exact h)

end Step

/-! ## Budgeted segments

20.14's `SegStep.next`, `jump` and `cond` take a directive written `.instr i`; these take any
instruction (`*_instr`), so the builders' width-indexed equations apply as they are. -/

namespace SegStep

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program}
  [l : WellFormedLayout p] {k : Nat}
  {stop I : MachineState → Prop} {Φ : MachineState × Nat → Prop} {s : MachineData} {n : Nat}
  {w : Width} {v : BitVec w.mem.bits} {F : DataMem → Prop}

theorem dnext {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i) (hΦ : DownClosed Φ)
    {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R d s (AArch64Asm.Step.range p k) next jmp).All P =
        (next s').All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (h : Seg R p stop I Φ (⟨s', p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  obtain ⟨i, rfl⟩ := hi
  exact SegStep.next hk hΦ hd hI hns h

theorem djump {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i) (hΦ : DownClosed Φ)
    {s' : MachineData} {a : Int64}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R d s (AArch64Asm.Step.range p k) next jmp).All P =
        (jmp a s').All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (h : Seg R p stop I Φ (⟨s', a⟩, n)) : Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  obtain ⟨i, rfl⟩ := hi
  exact SegStep.jump hk hΦ hd hI hns h

theorem dcond {d : Directive} (hk : p[k]? = some d) (hi : ∃ i, d = .instr i) (hΦ : DownClosed Φ)
    {c : Prop} [Decidable c] {t : Int64}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R d s (AArch64Asm.Step.range p k) next jmp).All P =
        if c then (jmp t s).All P else (next s).All P)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (htaken : c → Seg R p stop I Φ (⟨s, t⟩, n))
    (hnot : ¬ c → Seg R p stop I Φ (⟨s, p.toExecutable.addrOf (k + 1)⟩, n)) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  obtain ⟨i, rfl⟩ := hi
  exact SegStep.cond hk hΦ hd hI hns htaken hnot

/-- **The store-exclusive under a budget**, reserved: the pass at the same budget, the failure
one charge lower (20.14's `storeExclusive`, over the raw equation). -/
theorem stxW {rel : Bool} {st x a : XReg} (hk : p[k]? = some (Atomic.stxW w rel st x a))
    (htag : tagged (xval s a) = false) (hal : Aligned (xval s a) w.mem.bytes)
    (hm : s.dmem =⋆ Cell w.mem (xval s a) v ⋆ F) (hkn : Known s (xval s a) w.mem.bytes)
    (hres : Reserved (baseOf a) w.mem.bytes false s) (hsx : st ≠ x) (hsa : st ≠ a)
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hpass : Seg R p stop I Φ (⟨passSt s (reg .W32 st) (xval s a) w.mem.bytes (low w (xval s x)),
      p.toExecutable.addrOf (k + 1)⟩, n))
    (hfail : ∀ k', n = k' + 1 →
      Seg R p stop I Φ (⟨failSt s (reg .W32 st), p.toExecutable.addrOf (k + 1)⟩, k')) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  obtain ⟨i, hi⟩ := stxW_instr w rel st x a
  rw [hi] at hk
  refine SegStep.storeExclusive hk (fun next jmp => by rw [← hi]; exact Interp.stxW_raw hsx)
    (eval_baseOf s a) baseOf_sp htag hal hm (cell_len _ v) hkn hres rfl (isBase_reg hsa)
    hI hns hpass hfail

/-- **`opIns` under a budget**: nand's `and` leaves the intermediate `mid`, at which the
invariant must hold. -/
theorem opIns {op : RmwOp} {tmp res src : XReg} (hΦ : DownClosed Φ)
    (hk : ∀ i (h : i < (Atomic.opIns w op tmp res src).length),
      p[k + i]? = some (Atomic.opIns w op tmp res src)[i])
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (hmid : op = .nand →
      I ⟨{ s with regs := s.regs.setXReg tmp (opVal w .and (xval s res) (xval s src)) },
        p.toExecutable.addrOf (k + 1)⟩ ∧
      ¬ stop ⟨{ s with regs := s.regs.setXReg tmp (opVal w .and (xval s res) (xval s src)) },
        p.toExecutable.addrOf (k + 1)⟩)
    (h : Seg R p stop I Φ (⟨{ s with
      regs := s.regs.setXReg tmp (opVal w op (xval s res) (xval s src)) },
      p.toExecutable.addrOf (k + (Atomic.opIns w op tmp res src).length)⟩, n)) :
    Seg R p stop I Φ (⟨s, p.toExecutable.addrOf k⟩, n) := by
  have h0 : p[k]? = some (aluIns w op tmp res src) := by
    simpa [opIns_eq] using hk 0 (by simp [opIns_eq])
  by_cases hn : op = .nand
  · subst hn
    have h1 : p[k + 1]? = some (Atomic.mvnR w.reg tmp tmp) := by
      simpa [opIns_eq] using hk 1 (by simp [opIns_eq])
    refine dnext h0 (aluIns_instr ..) hΦ (fun _ _ _ => Interp.aluIns_eq) hI hns ?_
    refine dnext h1 (mvnR_instr ..) hΦ (fun _ _ _ => Interp.mvnR_eq) (hmid rfl).1 (hmid rfl).2 ?_
    simpa [xval, opIns_eq, setXReg_overwrite, aluOp, opVal_nand] using h
  · refine dnext h0 (aluIns_instr ..) hΦ (fun _ _ _ => Interp.aluIns_eq) hI hns ?_
    have ha : aluOp op = op := by cases op <;> first | rfl | exact absurd rfl hn
    simpa [opIns_eq, hn, ha] using h

end SegStep


/-! ## Ghosts and the contracts' predicates

Shared by the straight-line contracts (`Atomic/Spec.lean`), the retry loops (`Atomic/Loop.lean`)
and the 16-byte blocks: indexed by Kraken's `MemWidth`, so a narrow request passes `w.mem` and a
16-byte one `.W128`. Addresses and the stored or desired value are read from the entry state. -/

/-- The ghost values of a block on one object: its value `v` and the rest of memory `F`. -/
structure CellG (w : MemWidth) where
  v : BitVec w.bits
  F : DataMem → Prop

/-- The ghost values of compare-exchange: the object's value `cur`, the expected slot's value
`exp`, and the rest of memory `F`. -/
structure CasG (w : MemWidth) where
  cur : BitVec w.bits
  exp : BitVec w.bits
  F : DataMem → Prop

/-- The object can be accessed exclusively: untagged, naturally aligned, and none of its bytes
UNKNOWN. The same on every path of a request (on `lse` too), so a request's contract does not
depend on its path. -/
def ObjOk (w : MemWidth) (A : BitVec 64) (s : MachineData) : Prop :=
  tagged A = false ∧ Aligned A w.bytes ∧ Known s A w.bytes

/-- **The span is untagged**: the `n` bytes at `A` lie below `2 ^ 56`, without wrapping. Kraken
keeps cells at distinct 64-bit addresses apart, and accesses a tagged address as that whole
address, but under Top Byte Ignore a tagged address names the bytes of the untagged address
below it, which may be another cell's: so, as for libatomic's buffers (`LibSpec.BuffersOk`),
the separation a precondition states holds on the hardware only for untagged spans. For a
naturally aligned `A` it amounts to `tagged A = false`. -/
def SlotUntagged (A : BitVec 64) (n : Nat) : Prop := A.toNat + n ≤ 2 ^ 56

instance (A : BitVec 64) (n : Nat) : Decidable (SlotUntagged A n) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- **A load's or store's precondition**: the object at `A` is untagged, aligned, and holds `g.v`,
separately from `g.F`. -/
def CellG.Holds {w : MemWidth} (g : CellG w) (A : BitVec 64) (s : MachineData) : Prop :=
  tagged A = false ∧ Aligned A w.bytes ∧ (s.dmem =⋆ Cell w A g.v ⋆ g.F)

/-- **An exchange's or fetch-op's precondition**: `ObjOk`, and the object holds `g.v`. -/
def CellG.HoldsX {w : MemWidth} (g : CellG w) (A : BitVec 64) (s : MachineData) : Prop :=
  ObjOk w A s ∧ (s.dmem =⋆ Cell w A g.v ⋆ g.F)

/-- **A compare-exchange's precondition**: `ObjOk` of the object, which holds `g.cur`, and the
expected slot at `E`, its span untagged (`SlotUntagged`) though not necessarily aligned, holds
`g.exp`, separately from each other and from `g.F`. -/
def CasG.Holds {w : MemWidth} (g : CasG w) (A E : BitVec 64) (s : MachineData) : Prop :=
  ObjOk w A s ∧ SlotUntagged E w.bytes ∧ (s.dmem =⋆ Cell w A g.cur ⋆ Cell w E g.exp ⋆ g.F)

/-- **The outcome of a strong compare-exchange** on the object `cur` with the expected value
`exp` and the desired value `des`: on success (`exp = cur`) the object gets `des` and the
expected slot keeps `exp`; on a mismatch the object keeps `cur` and the expected slot gets
`cur`. `ok` is the success flag. -/
def CasResult (w : MemWidth) (A E : BitVec 64) (cur exp des : BitVec w.bits) (F : DataMem → Prop)
    (ok : Bool) (m : DataMem) : Prop :=
  if exp = cur then ok = true ∧ (m =⋆ Cell w A des ⋆ Cell w E exp ⋆ F)
  else ok = false ∧ (m =⋆ Cell w A cur ⋆ Cell w E cur ⋆ F)

/-- **The outcome of a weak compare-exchange**: `CasResult`, or a spurious failure (`exp = cur`,
`ok = false`, nothing stored in the object, the expected slot rewritten with its own value). -/
def CasResultWeak (w : MemWidth) (A E : BitVec 64) (cur exp des : BitVec w.bits)
    (F : DataMem → Prop) (ok : Bool) (m : DataMem) : Prop :=
  CasResult w A E cur exp des F ok m ∨
    (exp = cur ∧ ok = false ∧ (m =⋆ Cell w A cur ⋆ Cell w E cur ⋆ F))

theorem CasResult.weak {w : MemWidth} {A E : BitVec 64} {cur exp des : BitVec w.bits}
    {F : DataMem → Prop} {ok : Bool} {m : DataMem} (h : CasResult w A E cur exp des F ok m) :
    CasResultWeak w A E cur exp des F ok m :=
  .inl h

/-! ### The narrow postconditions

Register results are full 64-bit values: a `w`-register write zero-extends. -/

/-- A load: `dst` gets the object's value, zero-extended; memory is unchanged. -/
def LoadPost (w : Width) (g : CellG w.mem) (dst : XReg) (s s' : MachineData) : Prop :=
  xval s' dst = g.v.setWidth 64 ∧ memory s' = memory s

/-- A store: the object holds `src`'s low `w` bits. -/
def StorePost (w : Width) (g : CellG w.mem) (a src : XReg) (s s' : MachineData) : Prop :=
  s'.dmem =⋆ Cell w.mem (xval s a) (low w (xval s src)) ⋆ g.F

/-- An exchange: the object holds `src`'s low bits and `res` the old value. -/
def ExchangePost (w : Width) (g : CellG w.mem) (a src res : XReg) (s s' : MachineData) : Prop :=
  (s'.dmem =⋆ Cell w.mem (xval s a) (low w (xval s src)) ⋆ g.F) ∧ xval s' res = g.v.setWidth 64

/-- A fetch-op: the object holds `op` of the old value and `src`'s low bits, and `res` the old
value. -/
def FetchOpPost (w : Width) (op : RmwOp) (g : CellG w.mem) (a src res : XReg)
    (s s' : MachineData) : Prop :=
  (s'.dmem =⋆ Cell w.mem (xval s a) (op.apply g.v (low w (xval s src))) ⋆ g.F) ∧
    xval s' res = g.v.setWidth 64

/-- A strong compare-exchange: `CasResult`, `res` the flag (0 or 1), `obs` the observed value. -/
def CasPost (w : Width) (g : CasG w.mem) (a e des obs res : XReg) (s s' : MachineData) : Prop :=
  ∃ ok : Bool,
    CasResult w.mem (xval s a) (xval s e) g.cur g.exp (low w (xval s des)) g.F ok s'.dmem ∧
    xval s' res = BitVec.ofNat 64 ok.toNat ∧ xval s' obs = g.cur.setWidth 64

/-- A weak compare-exchange: as `CasPost`, with `CasResultWeak`. -/
def CasWeakPost (w : Width) (g : CasG w.mem) (a e des obs res : XReg) (s s' : MachineData) :
    Prop :=
  ∃ ok : Bool,
    CasResultWeak w.mem (xval s a) (xval s e) g.cur g.exp (low w (xval s des)) g.F ok s'.dmem ∧
    xval s' res = BitVec.ofNat 64 ok.toNat ∧ xval s' obs = g.cur.setWidth 64

theorem CasPost.weak {w : Width} {g : CasG w.mem} {a e des obs res : XReg} {s s' : MachineData}
    (h : CasPost w g a e des obs res s s') : CasWeakPost w g a e des obs res s s' := by
  obtain ⟨ok, h1, h2, h3⟩ := h
  exact ⟨ok, h1.weak, h2, h3⟩

/-! ## Label closure -/

section Closure
variable {x y a : XReg} {l : Kraken.Label} {o : AtomicOrder}

@[simp] theorem usedLabels_label : Directive.usedLabels (.label l) = [] := rfl
@[simp] theorem usedLabels_cbnzW : Directive.usedLabels (cbnzW x l) = [l] := rfl
@[simp] theorem usedLabels_bcond {c : CondCode} : Directive.usedLabels (bcond c l) = [l] := rfl
@[simp] theorem usedLabels_bAlways : Directive.usedLabels (bAlways l) = [l] := rfl
@[simp] theorem usedLabels_movR {rw : RegWidth} : Directive.usedLabels (movR rw x y) = [] := rfl
@[simp] theorem usedLabels_mvnR {rw : RegWidth} : Directive.usedLabels (mvnR rw x y) = [] := rfl
@[simp] theorem usedLabels_negR {rw : RegWidth} : Directive.usedLabels (negR rw x y) = [] := rfl
@[simp] theorem usedLabels_movImm {k : Nat} : Directive.usedLabels (movImm x k) = [] := rfl
@[simp] theorem usedLabels_csetEq : Directive.usedLabels (csetEq x) = [] := rfl
@[simp] theorem usedLabels_caspIns {c n : Pair} : Directive.usedLabels (caspIns o c n a) = [] := rfl
@[simp] theorem usedLabels_ldpP {q : Pair} : Directive.usedLabels (ldpP q a) = [] := rfl
@[simp] theorem usedLabels_stpP {q : Pair} : Directive.usedLabels (stpP q a) = [] := rfl
@[simp] theorem usedLabels_csel {rd rs rt : XReg} :
    Directive.usedLabels (Emit.ins (.CSEL (reg .W64 rd) (reg .W64 rs) (reg .W64 rt) .EQ)) = [] :=
  rfl
theorem usedLabels_cmpP (q r : Pair) : (cmpP q r).flatMap Directive.usedLabels = [] := rfl
theorem usedLabels_movP (q r : Pair) : (movP q r).flatMap Directive.usedLabels = [] := rfl

/-- A label of a program is one it defines. -/
theorem mem_labels {lb : Kraken.Label} {p : Kraken.AArch64.Program} :
    lb ∈ Kraken.Program.labels p ↔ Kraken.Directive.label lb ∈ p := by
  simp only [Kraken.Program.labels, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d <;> simp_all
  · intro h
    exact ⟨_, h, rfl⟩

end Closure

namespace InlineSpec

/-- **Every block is closed**: each label its code branches to is one it defines. -/
theorem closed (p : Path) (s : InlineSpec) :
    Program.usedLabels (s.prog p) ⊆ Kraken.Program.labels (s.prog p) := by
  intro x hx
  simp only [Program.usedLabels] at hx
  rw [mem_labels]
  cases s <;> simp only [prog] at hx ⊢ <;> (repeat' split at hx) <;>
    simp_all [loadProg, storeProg, swpProg, swapLoop, rmwLoop, casLoop, casLse, load16Loop,
      load16Casp, store16Loop, swap16Loop, swap16Casp, rmw16Loop, rmw16Casp, cas16Loop, cas16Casp,
      usedLabels_fenceProg, usedLabels_lseRmw, usedLabels_opIns, usedLabels_op16, usedLabels_cmpP,
      usedLabels_movP, apply_ite Directive.usedLabels]
  case compareExchange.isFalse =>
    rcases hx with rfl | h | rfl
    · simp
    · split at h <;> subst h <;> simp
    · simp
  case compareExchange16.isFalse => rcases hx with rfl | rfl <;> simp

variable [PACFunction]

/-- The baseline exchange loop is closed. -/
theorem closed_swapLoop (w : Width) (o : Order) (a src res st : XReg) (retry : Kraken.Label) :
    machine.Closed (swapLoop w o a src res st retry) :=
  closed .baseline (.exchange w o a src res st retry)

/-- The baseline fetch-op loop is closed. -/
theorem closed_rmwLoop (w : Width) (op : RmwOp) (o : Order) (a src res tmp st : XReg)
    (retry : Kraken.Label) : machine.Closed (rmwLoop w op o a src res tmp st retry) :=
  closed .baseline (.fetchOp w op o a src res tmp st retry)

/-- The baseline compare-exchange loop is closed. -/
theorem closed_casLoop (w : Width) (weak : Bool) (s : Order) (a e des exp obs st res : XReg)
    (retry fail done : Kraken.Label) :
    machine.Closed (casLoop w weak s a e des exp obs st res retry fail done) :=
  closed .baseline (.compareExchange w weak s s a e des exp obs st res retry fail done)

end InlineSpec

end AArch64Asm.Atomic
