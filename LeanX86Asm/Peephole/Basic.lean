/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import Kraken.X64.OmniSemantics

/-!
# Peephole: flag sets and the instructions the pass understands

The peephole pass (`LeanX86Asm.Peephole`) reasons about a small set of register-only
instructions, `RInstr`. For each it has

* `RInstr.toInstr`, the Kraken instruction it stands for (always `lock`-free, 64-bit address
  size);
* `RInstr.run`, its effect as a function of the state and of a `StatusFlags` value that supplies
  every flag Kraken leaves undefined;
* `RInstr.interp_all`: Kraken's semantics of `toInstr` is exactly `run`, for every choice of the
  undefined flags, whatever the layout (`Labels`), the resolver and the instruction's address;
* `RInstr.writes`, the status flags it writes, and `RInstr.run_status`: the result from a state
  with other status flags is the same, except that the flags it does not write keep their new
  values. No instruction here reads a status flag (`jcc` is treated separately).

Flags are tracked one by one, AF and PF included (`Flags`). `Agree L s t` says two states are
equal except for the status flags outside `L`: this is the observation relation of the pass,
with `L` the live flags.
-/

@[expose] public section

namespace LeanX86Asm.Peephole

/-! ## Flag sets -/

/-- A set of status flags, one bit per flag. -/
structure Flags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Flags

/-- No flag. -/
def none : Flags := ⟨false, false, false, false, false, false⟩
/-- Every flag. -/
def all : Flags := ⟨true, true, true, true, true, true⟩

instance : Union Flags where
  union a b := ⟨a.cf || b.cf, a.pf || b.pf, a.af || b.af, a.zf || b.zf, a.sf || b.sf, a.of || b.of⟩

instance : SDiff Flags where
  sdiff a b := ⟨a.cf && !b.cf, a.pf && !b.pf, a.af && !b.af, a.zf && !b.zf, a.sf && !b.sf,
    a.of && !b.of⟩

/-- `a ⊆ b`, decided. -/
def sub (a b : Flags) : Bool :=
  (!a.cf || b.cf) && (!a.pf || b.pf) && (!a.af || b.af) && (!a.zf || b.zf) && (!a.sf || b.sf) &&
    (!a.of || b.of)

/-- The flags with nothing in common with `b`. -/
def disjoint (a b : Flags) : Bool :=
  !(a.cf && b.cf) && !(a.pf && b.pf) && !(a.af && b.af) && !(a.zf && b.zf) && !(a.sf && b.sf) &&
    !(a.of && b.of)

/-- Only CF. -/
def cfOnly : Flags := { none with cf := true }
/-- Only AF. -/
def afOnly : Flags := { none with af := true }

/-- The flags a condition code reads (SDM Vol. 1, Appendix B). -/
def ofCond : CondCode → Flags
  | .o | .no => { none with of := true }
  | .c | .nc => { none with cf := true }
  | .z | .nz => { none with zf := true }
  | .be | .a => { none with cf := true, zf := true }
  | .s | .ns => { none with sf := true }
  | .p | .np => { none with pf := true }
  | .l | .ge => { none with sf := true, of := true }
  | .le | .g => { none with zf := true, sf := true, of := true }

private theorem imp_bool (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> simp

theorem sub_iff {a b : Flags} : a.sub b = true ↔ (a.cf → b.cf) ∧ (a.pf → b.pf) ∧ (a.af → b.af) ∧
    (a.zf → b.zf) ∧ (a.sf → b.sf) ∧ (a.of → b.of) := by
  simp only [sub, Bool.and_eq_true, imp_bool, and_assoc]

theorem union_sub {a b c : Flags} : (a ∪ b).sub c = true ↔ a.sub c = true ∧ b.sub c = true := by
  simp only [sub_iff]
  obtain ⟨⟩ := a; obtain ⟨⟩ := b
  simp only [Union.union, Bool.or_eq_true]
  constructor
  · intro h; refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> intro x <;> simp_all
  · rintro ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro (h | h) <;> simp_all

theorem sub_trans {a b c : Flags} (h : a.sub b = true) (h' : b.sub c = true) : a.sub c = true := by
  rw [sub_iff] at *
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  exact ⟨fun x => g1 (h1 x), fun x => g2 (h2 x), fun x => g3 (h3 x), fun x => g4 (h4 x),
    fun x => g5 (h5 x), fun x => g6 (h6 x)⟩

theorem sub_refl (a : Flags) : a.sub a = true := by
  rw [sub_iff]; exact ⟨id, id, id, id, id, id⟩

theorem sdiff_none (a : Flags) : a \ Flags.none = a := by
  obtain ⟨⟩ := a; simp [SDiff.sdiff, Flags.none]

theorem none_sub (a : Flags) : Flags.none.sub a = true := by
  simp [sub, Flags.none]

theorem sub_all (a : Flags) : a.sub Flags.all = true := by
  simp [sub, Flags.all]

theorem sdiff_all (a : Flags) : a \ Flags.all = Flags.none := by
  obtain ⟨⟩ := a; simp [SDiff.sdiff, Flags.none, Flags.all]

end Flags

/-! ## Agreement on flags and states -/

/-- `x` and `y` agree on the flags in `L`. -/
def FlagsAgree (L : Flags) (x y : StatusFlags) : Prop :=
  (L.cf → x.cf = y.cf) ∧ (L.pf → x.pf = y.pf) ∧ (L.af → x.af = y.af) ∧ (L.zf → x.zf = y.zf) ∧
    (L.sf → x.sf = y.sf) ∧ (L.of → x.of = y.of)

/-- **The observation relation.** `s` and `t` are equal except for status flags outside `L` (the
dead flags): registers, vector registers, DF, the segment bases and memory are all equal. -/
def Agree (L : Flags) (s t : MachineData) : Prop :=
  t = { s with status := t.status } ∧ FlagsAgree L s.status t.status

/-- `merge W new old`: the flags in `W` from `new`, the others from `old`. -/
def merge (W : Flags) (new old : StatusFlags) : StatusFlags :=
  ⟨if W.cf then new.cf else old.cf, if W.pf then new.pf else old.pf,
   if W.af then new.af else old.af, if W.zf then new.zf else old.zf,
   if W.sf then new.sf else old.sf, if W.of then new.of else old.of⟩

theorem FlagsAgree.refl (L : Flags) (x : StatusFlags) : FlagsAgree L x x := by
  simp [FlagsAgree]

theorem FlagsAgree.symm {L : Flags} {x y : StatusFlags} (h : FlagsAgree L x y) :
    FlagsAgree L y x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun h => (h1 h).symm, fun h => (h2 h).symm, fun h => (h3 h).symm, fun h => (h4 h).symm,
    fun h => (h5 h).symm, fun h => (h6 h).symm⟩

theorem FlagsAgree.trans {L : Flags} {x y z : StatusFlags} (h : FlagsAgree L x y)
    (h' : FlagsAgree L y z) : FlagsAgree L x z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  exact ⟨fun h => (h1 h).trans (g1 h), fun h => (h2 h).trans (g2 h), fun h => (h3 h).trans (g3 h),
    fun h => (h4 h).trans (g4 h), fun h => (h5 h).trans (g5 h), fun h => (h6 h).trans (g6 h)⟩

theorem FlagsAgree.mono {L L' : Flags} (hs : L'.sub L = true) {x y : StatusFlags}
    (h : FlagsAgree L x y) : FlagsAgree L' x y := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨c, p, a, z, s, o⟩ := L
  obtain ⟨c', p', a', z', s', o'⟩ := L'
  simp only [Flags.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨⟨hc, hp⟩, ha⟩, hz⟩, hs⟩, ho⟩ := hs
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_, fun h => h4 ?_, fun h => h5 ?_,
    fun h => h6 ?_⟩ <;> simp_all

/-- Agreement on every flag is equality. -/
theorem FlagsAgree.all_eq {x y : StatusFlags} (h : FlagsAgree Flags.all x y) : x = y := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases x; cases y
  simp_all [Flags.all]

theorem FlagsAgree.none (x y : StatusFlags) : FlagsAgree Flags.none x y := by
  simp [FlagsAgree, Flags.none]

/-- Outside `W`, a merge keeps the old flags. -/
theorem FlagsAgree.merge_old {L W : Flags} (h : L.disjoint W = true) (new old : StatusFlags) :
    FlagsAgree L (merge W new old) old := by
  obtain ⟨c, p, a, z, s, o⟩ := L
  obtain ⟨c', p', a', z', s', o'⟩ := W
  cases c <;> cases c' <;> cases p <;> cases p' <;> cases a <;> cases a' <;> cases z <;>
    cases z' <;> cases s <;> cases s' <;> cases o <;> cases o' <;>
    simp_all [Flags.disjoint, FlagsAgree, merge]

theorem Agree.refl (L : Flags) (s : MachineData) : Agree L s s :=
  ⟨rfl, FlagsAgree.refl _ _⟩

theorem Agree.symm {L : Flags} {s t : MachineData} (h : Agree L s t) : Agree L t s := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2.symm⟩
  rw [h1]

theorem Agree.trans {L : Flags} {s t u : MachineData} (h : Agree L s t) (h' : Agree L t u) :
    Agree L s u := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := h'
  refine ⟨?_, h2.trans g2⟩
  rw [g1, h1]

theorem Agree.mono {L L' : Flags} (hs : L'.sub L = true) {s t : MachineData} (h : Agree L s t) :
    Agree L' s t :=
  ⟨h.1, h.2.mono hs⟩

/-- Agreement on every flag is equality. -/
theorem Agree.all_eq {s t : MachineData} (h : Agree Flags.all s t) : s = t := by
  obtain ⟨h1, h2⟩ := h
  rw [h1, ← h2.all_eq]

theorem Agree.of_status (L : Flags) (s : MachineData) {x : StatusFlags}
    (h : FlagsAgree L s.status x) : Agree L s { s with status := x } :=
  ⟨rfl, h⟩

/-! ## The instructions the pass understands -/

/-- A source operand: a register or an integer immediate. -/
inductive Src (w : Width) where
  | reg (r : Reg w)
  | imm (n : Int64)
  deriving DecidableEq, Repr

/-- The Kraken operand. -/
def Src.toOperand {w : Width} : Src w → Operand w
  | .reg r => .reg r
  | .imm n => .imm (.int64 n)

/-- The operand's value. -/
def Src.val {w : Width} (s : MachineData) : Src w → BitVec w.bits
  | .reg r => s.regs.get r
  | .imm n => n.toBitVec.truncate w.bits

/-- The two-operand arithmetic and logic instructions. -/
inductive AluOp where
  | add | sub | and | or | xor | cmp | test
  deriving DecidableEq, Repr

/-- A register-only, layout-independent instruction (see the module documentation). -/
inductive RInstr where
  /-- `mov src, d`. -/
  | mov (w : Width) (d : Reg w) (src : Src w)
  /-- `op src, d` (for `cmp` and `test`, `d` is only read). -/
  | alu (op : AluOp) (w : Width) (d : Reg w) (src : Src w)
  /-- `inc d`. -/
  | inc (w : Width) (d : Reg w)
  /-- `dec d`. -/
  | dec (w : Width) (d : Reg w)
  /-- `lea disp(base, idx, scale), d`, with a 64-bit address size. -/
  | lea (w : Width) (d : Reg w) (base : Reg64) (idx : Option (Reg64 × Width)) (disp : Int64)
  /-- `shl $n, d`. -/
  | shl (w : Width) (d : Reg w) (n : Int64)
  /-- `nop` of any length. -/
  | nop (n : Nat)
  /-- `endbr64`. -/
  | endbr
  deriving DecidableEq, Repr

/-- The address operand of a `lea`. -/
def leaAddr (base : Reg64) (idx : Option (Reg64 × Width)) (disp : Int64) : AddrExpr :=
  { base := some (.reg base), idx := idx.map fun (r, sc) => ⟨r, sc⟩, disp := .int64 disp }

/-- The Kraken operation of an ALU instruction. -/
def AluOp.toOperation {w : Width} (d : Reg w) (src : Src w) : AluOp → Operation w
  | .add => .add (.reg d) src.toOperand
  | .sub => .sub (.reg d) src.toOperand
  | .and => .and (.reg d) src.toOperand
  | .or => .or (.reg d) src.toOperand
  | .xor => .xor (.reg d) src.toOperand
  | .cmp => .cmp (.reg d) src.toOperand
  | .test => .test (.reg d) src.toOperand

/-- The Kraken instruction. -/
def RInstr.toInstr : RInstr → Instr
  | .mov w d src => .regular .W64 w (.mov (.reg d) src.toOperand) false
  | .alu op w d src => .regular .W64 w (op.toOperation d src) false
  | .inc w d => .regular .W64 w (.inc (.reg d)) false
  | .dec w d => .regular .W64 w (.dec (.reg d)) false
  | .lea w d b i k => .regular .W64 w (.lea d (leaAddr b i k)) false
  | .shl w d n => .regular .W64 w (.shl (.reg d) (.imm8 (.int64 n))) false
  | .nop n => .regular .W64 .W64 (.nop n) false
  | .endbr => .regular .W64 .W64 .endbr64 false

/-- The shift count of `shl $n`, masked to 5 bits (6 for 64-bit operands). -/
def shiftCount (w : Width) (n : Int64) : Nat :=
  @ShiftCountExpr.interpMasked ⟨fun _ => none⟩ {} (.imm8 (.int64 n)) {} ⟨0, 0⟩ w

theorem interpMasked_imm8 [Kraken.Labels] [SymbolResolver] (n : Int64) (s : MachineData)
    (p : Std.Rco Int64) (w : Width) :
    ShiftCountExpr.interpMasked (.imm8 (.int64 n)) s p w = shiftCount w n := rfl

/-- The address a `lea` computes, at a 64-bit address size: Kraken's `AddrExpr.interp`, which
for these operands depends on neither the layout nor the instruction's address
(`leaValue_eq`). -/
def leaValue (s : MachineData) (base : Reg64) (idx : Option (Reg64 × Width)) (disp : Int64) :
    BitVec 64 :=
  @AddrExpr.interp ⟨fun _ => none⟩ {} ⟨.W64⟩ (leaAddr base idx disp) s.regs ⟨0, 0⟩

theorem leaValue_eq [Kraken.Labels] [SymbolResolver] (s : MachineData) (base : Reg64)
    (idx : Option (Reg64 × Width)) (disp : Int64) (p : Std.Rco Int64) :
    @AddrExpr.interp _ _ ⟨.W64⟩ (leaAddr base idx disp) s.regs p = leaValue s base idx disp := rfl

/-- The flags of `a + b` with result `v`. -/
def addFlags {w : Nat} (a b v : BitVec w) : StatusFlags :=
  .from_result v { cf := v.unsigned != a.unsigned + b.unsigned
                   af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned,
                   of := v.signed != a.signed + b.signed }

/-- The flags of `b - a` with result `v`. -/
def subFlags {w : Nat} (b a v : BitVec w) : StatusFlags :=
  .from_result v { cf := v.unsigned != b.unsigned - a.unsigned
                   af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned,
                   of := v.signed != b.signed - a.signed }

/-- The flags of a logic operation with result `v` (AF undefined: `af`). -/
def logicFlags {w : Nat} (v : BitVec w) (af : Bool) : StatusFlags :=
  .from_result v { cf := false, of := false, af }

/-- **The effect of an instruction.** `x` supplies the flags Kraken leaves undefined. -/
def RInstr.run : RInstr → MachineData → StatusFlags → MachineData
  | .mov _ d src, s, _ => s.setReg d (src.val s)
  | .alu .add _ d src, s, _ =>
    let a := src.val s; let b := s.regs.get d; let v := a + b
    { s with status := addFlags a b v }.setReg d v
  | .alu .sub _ d src, s, _ =>
    let a := src.val s; let b := s.regs.get d; let v := b - a
    { s with status := subFlags b a v }.setReg d v
  | .alu .cmp _ d src, s, _ =>
    let a := s.regs.get d; let b := src.val s; let v := a - b
    { s with status := subFlags a b v }
  | .alu .and _ d src, s, x =>
    let v := s.regs.get d &&& src.val s
    { s with status := logicFlags v x.af }.setReg d v
  | .alu .or _ d src, s, x =>
    let v := s.regs.get d ||| src.val s
    { s with status := logicFlags v x.af }.setReg d v
  | .alu .xor _ d src, s, x =>
    let v := s.regs.get d ^^^ src.val s
    { s with status := logicFlags v x.af }.setReg d v
  | .alu .test _ d src, s, x =>
    let v := s.regs.get d &&& src.val s
    { s with status := logicFlags v x.af }
  | .inc _ d, s, _ =>
    let a := s.regs.get d; let v := a + 1
    { s with status := .from_result v {
        cf := s.status.cf
        af := (v.take 4).unsigned != (a.take 4).unsigned + 1,
        of := v.signed != a.signed + 1 } }.setReg d v
  | .dec _ d, s, _ =>
    let a := s.regs.get d; let v := a - 1
    { s with status := .from_result v {
        cf := s.status.cf
        af := (v.take 4).unsigned != (a.take 4).unsigned - 1,
        of := v.signed != a.signed - 1 } }.setReg d v
  | .lea _ d b i k, s, _ => s.setReg d ((leaValue s b i k).zeroExtend _)
  | .shl w d n, s, x =>
    let a := s.regs.get d
    let count := shiftCount w n
    if count == 0 then s.setReg d a else
    let v := a <<< count
    let cf := if count < w.bits then (a <<< (count - 1)).msb else x.cf
    let of := if count == 1 then v.msb != a.msb else x.of
    { s with status := .from_result v { cf, af := x.af, of } }.setReg d v
  | .nop _, s, _ => s
  | .endbr, s, _ => s

/-- The status flags an instruction writes (possibly with undefined values). -/
def RInstr.writes : RInstr → Flags
  | .mov .. | .lea .. | .nop _ | .endbr => .none
  | .alu .. => .all
  | .inc .. | .dec .. => { Flags.all with cf := false }
  | .shl w _ n => if shiftCount w n == 0 then .none else .all

end LeanX86Asm.Peephole

namespace LeanX86Asm.Peephole

open Kraken (Labels)

/-! ## The instructions' semantics -/

theorem Src.interp_eq [Labels] [SymbolResolver] [AddressSize] {w : Width} (o : Src w)
    (s : MachineData) (p : Std.Rco Int64) (ret : BitVec w.bits → MachineData → _root_.Effects) :
    o.toOperand.interp s p ret = ret (o.val s) s := by
  cases o <;> rfl

theorem Src.val_status {w : Width} (o : Src w) (s : MachineData) (y : StatusFlags) :
    o.val { s with status := y } = o.val s := by
  cases o <;> rfl

/-- **Kraken's semantics of a recognised instruction is `run`**, for every choice of the flags
Kraken leaves undefined, at any layout, resolver and address. -/
theorem RInstr.interp_all [Labels] [SymbolResolver] (i : RInstr) (s : MachineData)
    (p : Std.Rco Int64) (n : MachineData → _root_.Effects) (j : Int64 → MachineData → _root_.Effects)
    (P : MachineState → Prop) :
    Kraken.Effects.All P (Instr.interp i.toInstr s p n j) ↔
      ∀ x, Kraken.Effects.All P (n (i.run s x)) := by
  cases i with
  | alu op w d src =>
    cases op <;>
    simp [-Bool.forall_bool, RInstr.toInstr, AluOp.toOperation, Instr.interp, Operation.interp,
      Src.interp_eq, RegOrMem.interp, MachineData.set, Kraken.Effects.All, RInstr.run, addFlags,
      subFlags, logicFlags] <;>
    first
    | exact ⟨fun h _ => h, fun h => h ⟨false, false, false, false, false, false⟩⟩
    | exact ⟨fun h x => h x.af, fun h af => h ⟨false, false, af, false, false, false⟩⟩
  | shl w d k =>
    simp only [RInstr.toInstr, Instr.interp, Operation.interp, RegOrMem.interp, interpMasked_imm8,
      MachineData.set, Kraken.Effects.All, RInstr.run]
    by_cases h0 : (shiftCount w k == 0) = true
    · simp only [h0, ite_true]
      exact ⟨fun h _ => h, fun h => h ⟨false, false, false, false, false, false⟩⟩
    · simp only [h0, Bool.false_eq_true, ite_false, Kraken.Effects.All]
      by_cases h1 : shiftCount w k < w.bits <;> by_cases h2 : (shiftCount w k == 1) = true <;>
        simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, Kraken.Effects.All] <;>
        first
        | exact ⟨fun h x => h x.af, fun h af => h ⟨false, false, af, false, false, false⟩⟩
        | exact ⟨fun h x => h x.af x.of, fun h af of => h ⟨false, false, af, false, false, of⟩⟩
        | exact ⟨fun h x => h x.af x.cf, fun h af cf => h ⟨cf, false, af, false, false, false⟩⟩
        | exact ⟨fun h x => h x.af x.cf x.of,
            fun h af cf of => h ⟨cf, false, af, false, false, of⟩⟩
  | lea w d b i k =>
    simp only [RInstr.toInstr, Instr.interp, Operation.interp, leaValue_eq, Kraken.Effects.All,
      RInstr.run]
    exact ⟨fun h _ => h, fun h => h ⟨false, false, false, false, false, false⟩⟩
  | _ =>
    simp [-Bool.forall_bool, RInstr.toInstr, Instr.interp, Operation.interp, Src.interp_eq,
      RegOrMem.interp, MachineData.set, Kraken.Effects.All, RInstr.run] <;>
    first
    | exact ⟨fun h _ => h, fun h => h ⟨false, false, false, false, false, false⟩⟩
    | exact ⟨fun h x => h x.af, fun h af => h ⟨false, false, af, false, false, false⟩⟩

theorem leaValue_status (s : MachineData) (y : StatusFlags) (b : Reg64)
    (i : Option (Reg64 × Width)) (k : Int64) :
    leaValue { s with status := y } b i k = leaValue s b i k := rfl

theorem merge_none (new old : StatusFlags) : merge .none new old = old := by
  cases old; rfl

theorem merge_all (new old : StatusFlags) : merge .all new old = new := by
  cases new; rfl

/-- **The flag footprint.** From a state with other status flags `y`, an instruction gives the
same result, except that the flags it does not write keep their values from `y`. -/
theorem RInstr.run_status (i : RInstr) (s : MachineData) (y x : StatusFlags) :
    i.run { s with status := y } x =
      { i.run s x with status := merge i.writes (i.run s x).status y } := by
  cases i with
  | alu op w d src =>
    cases op <;> simp [RInstr.run, RInstr.writes, Src.val_status, merge_all, MachineData.setReg]
  | shl w d k =>
    simp only [RInstr.run, RInstr.writes]
    split <;> simp [merge_all, merge_none, MachineData.setReg]
  | inc w d | dec w d =>
    simp [RInstr.run, RInstr.writes, merge, Flags.all, MachineData.setReg, StatusFlags.from_result]
  | _ => simp [RInstr.run, RInstr.writes, Src.val_status, leaValue_status, merge_none,
    MachineData.setReg]

private theorem field_merge {lo w li : Bool} {a y r : Bool} (h : (!(lo && !w) || li) = true)
    (hy : li = true → a = y) (hr : r = if w = true then r else a) :
    lo = true → r = if w = true then r else y := by
  intro hlo
  cases w <;> simp_all

/-- Merging the flags outside `W` from states that agree on `Lin` gives agreement on `Lout`,
when every flag of `Lout` outside `W` is in `Lin`. -/
theorem FlagsAgree.merge_run {Lin Lout W : Flags} (h : (Lout \ W).sub Lin = true)
    {a y r : StatusFlags} (hy : FlagsAgree Lin a y) (hr : r = merge W r a) :
    FlagsAgree Lout r (merge W r y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  simp only [Flags.sub, SDiff.sdiff, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h
  have := congrArg StatusFlags.cf hr
  have := congrArg StatusFlags.pf hr
  have := congrArg StatusFlags.af hr
  have := congrArg StatusFlags.zf hr
  have := congrArg StatusFlags.sf hr
  have := congrArg StatusFlags.of hr
  simp only [merge] at *
  exact ⟨field_merge g1 h1 ‹_›, field_merge g2 h2 ‹_›, field_merge g3 h3 ‹_›,
    field_merge g4 h4 ‹_›, field_merge g5 h5 ‹_›, field_merge g6 h6 ‹_›⟩

/-- **An instruction preserves agreement**: from states that agree on `Lin`, it gives states that
agree on `Lout`, when every flag of `Lout` it does not write is in `Lin` (the liveness
constraint). -/
theorem Agree.run {i : RInstr} {Lin Lout : Flags} (h : (Lout \ i.writes).sub Lin = true)
    {s u : MachineData} (ha : Agree Lin s u) (x : StatusFlags) :
    Agree Lout (i.run s x) (i.run u x) := by
  obtain ⟨hu, hf⟩ := ha
  have e := RInstr.run_status i s u.status x
  rw [← hu] at e
  rw [e]
  refine ⟨rfl, FlagsAgree.merge_run h hf ?_⟩
  exact congrArg MachineData.status (RInstr.run_status i s s.status x)

/-- A condition reads only its flags. -/
theorem FlagsAgree.cond {cc : CondCode} {a b : StatusFlags} (h : FlagsAgree (Flags.ofCond cc) a b) :
    cc.interp a = cc.interp b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases cc <;> simp_all [Flags.ofCond, Flags.none, CondCode.interp]

end LeanX86Asm.Peephole
